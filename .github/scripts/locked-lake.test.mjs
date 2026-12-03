// node --test .github/scripts/locked-lake.test.mjs
// THE LOCKED BUILD stays locked: every build of an outside file on this runner goes through
// .github/scripts/lake-locked.sh (the locked account, no credential of this run). The checker
// wrapper must never choose its own lake, and the workflow must hand it the locked one.
// (Operator's rehearsal, 2026-11-24: a fleet wrapper that set PEQUALNP_REAL_LAKE itself was copied
// here by mistake and would have built outside Lean as the workflow's account.)
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { execFileSync, spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
const root = new URL('../../', import.meta.url);
const wrapper = readFileSync(new URL('tools/check-lean.mjs', root), 'utf8');
const workflow = readFileSync(new URL('.github/workflows/authoritative.yml', root), 'utf8');
test('the checker wrapper never sets the lake it builds with', () => {
  assert.doesNotMatch(wrapper, /PEQUALNP_REAL_LAKE\s*=|\[\s*['"]PEQUALNP_REAL_LAKE['"]\s*\]\s*=/, 'tools/check-lean.mjs assigns PEQUALNP_REAL_LAKE');
  assert.doesNotMatch(wrapper, /\bREAL_LAKE\b/, 'tools/check-lean.mjs names a REAL_LAKE of its own');
});
test('the workflow runs the checker with the locked lake', () => {
  assert.match(workflow, /PEQUALNP_REAL_LAKE="\$W\/base\/\.github\/scripts\/lake-locked\.sh"[^\n]*\\\n(?:[^\n]*\\\n)*[^\n]*"\$node_bin\/node" "\$W\/base\/tools\/check-lean\.mjs"/, 'the check-lean.mjs call is not given lake-locked.sh as its lake');
});
// All-cores, GATED (red team, 22:00Z): every core only on our dispatch with cores=all; empty keeps today's pin
// (cores 0 and 1, three threads); a reduction keeps it whatever the input; any other value is refused first.
test('all-cores is gated: empty keeps the two-core pin, a reduction keeps it, other values refused', () => {
  const wf = readFileSync(new URL('../workflows/authoritative.yml', import.meta.url), 'utf8');
  assert.match(wf, /case "\$CORES" in ''\|all\) ;; \*\) echo "REFUSED: cores must be empty or all"; exit 1 ;; esac/);
  assert.match(wf, /if \[ "\$\{CORES:-\}" != all \]; then ncpu=2; nthr=3; fi/);
  assert.match(wf, /if \[ "\$\(cat "\$W\/in\/gap.kind"\)" = reduce \]; then ncpu=2; nthr=3; fi/);
  assert.match(wf, /taskset -c "0-\$\(\(ncpu - 1\)\)"/);
  assert.match(wf, /PNP_LEAN_THREADS="\$nthr"/);
});
const locked = readFileSync(new URL('.github/scripts/lake-locked.sh', root), 'utf8');
const ns = readFileSync(new URL('.github/scripts/locked-ns.sh', root), 'utf8');
test('the locked build always runs inside locked-ns.sh, never setpriv directly (red team, 2026-11-24)', () => {
  assert.doesNotMatch(locked, /setpriv/, 'lake-locked.sh starts the build account itself');
  assert.match(locked, /exec 4>>"\$1"; shift; exec \/usr\/bin\/unshare --net --ipc --mount --pid --fork -- \/bin\/sh "\$@"' pnp-ready \\\n\s+"\$log\/ns" "\$here\/locked-ns\.sh"/, 'the ready file is not opened before the namespace, or locked-ns.sh is not what runs in it');
  assert.doesNotMatch(ns, /exec 4>>/, 'locked-ns.sh opens the ready file inside the namespace (it keeps / from turning read-only)');
  assert.doesNotMatch(locked, /--mount-proc/, "a proc mounted on top of the inherited one leaves the covered one writable");
  assert.match(locked, /grep -qx 'namespace ready'/, 'lake-locked.sh does not read the ready file');
});
test('locked-ns.sh: every mount read-only, then the writable places, then the check, then the account', () => {
  const at = (re) => { const m = ns.search(re); assert.ok(m >= 0, `missing ${re}`); return m; };
  const ro = at(/remount,bind,ro,nosuid,nodev/), tmp = at(/mount -n -t tmpfs/), bind = at(/remount,bind,rw/);
  const judge = at(/^bad=\$\(judge\)/m), ready = at(/echo "namespace ready" >&4/), drop = at(/^exec setpriv/m);
  assert.ok(ro < tmp && tmp < bind && bind < judge && judge < ready && ready < drop, 'the order of the steps changed');
  assert.match(ns, /exec 4>&-\n/, 'the ready file stays open for the build account');
});
test('after the build: the system PATH only, and the checker on the node copied before it (second wall)', () => {
  assert.match(workflow, /export PATH=\/usr\/bin:\/bin\n\s+echo "the checker step runs with PATH=\$PATH"\n\s+node_bin="\$RUNNER_TEMP\/node"/, 'the run step does not pin PATH and the node copy');
  assert.match(workflow, /install -m 0700 "\$src" "\$RUNNER_TEMP\/node\/node"/, 'no node copy is taken before the build');
  assert.ok((workflow.match(/export PATH=\/usr\/bin:\/bin/g) || []).length >= 2, 'the verdict step does not pin PATH');
});
test('second wall: both namespace scripts pin PATH first, and every sudo after the lock step names its program by full path', () => {
  for (const [name, text] of [['lake-locked.sh', locked], ['locked-ns.sh', ns]]) {
    const pin = text.search(/^PATH=\/usr\/bin:\/bin; export PATH$/m), first = text.search(/^(set |exec |case |[a-z_]+=)/m);
    assert.ok(pin >= 0 && pin <= first, `${name} does not pin PATH before anything runs`);
  }
  assert.doesNotMatch(locked, /sudo -n (?!\/)/, 'lake-locked.sh hands sudo a bare name');
  const run = workflow.slice(workflow.indexOf('- name: Run the BASE checker'), workflow.indexOf("- name: Print the checker's last line"));
  assert.doesNotMatch(run, /sudo (?!\/usr\/bin\/)/, 'the run step hands sudo a bare name');
});
test('the launch line RUNS: locked-ns.sh gets the ready file first, then the toolchain, and writes through descriptor 4', () => {
  // The fixed program of lake-locked.sh's build launch, with the namespace tool replaced by plain env:
  // what reaches the script, in what order, and the inherited descriptor (a dropped shift once broke it).
  const prog = locked.match(/sudo -n \/bin\/sh -c '([^']*)' pnp-ready/)[1].replace(/\/usr\/bin\/unshare --net --ipc --mount --pid --fork --/, '/usr/bin/env');
  const d = mkdtempSync(join(tmpdir(), 'pnp-launch-'));
  try {
    const ready = join(d, 'ready'), stub = join(d, 'ns.sh'); writeFileSync(ready, '');
    writeFileSync(stub, 'printf "%s|" "$@"; echo "namespace ready" >&4\n');
    const out = execFileSync('/bin/sh', ['-c', prog, 'pnp-ready', ready, stub, ready, 'TC', '3', 'CFG', 'RW', 'outsider', 'lake', 'build', 'X'], { encoding: 'utf8' });
    assert.equal(out, `${ready}|TC|3|CFG|RW|outsider|lake|build|X|`, 'the script got its arguments in the wrong order');
    assert.equal(readFileSync(ready, 'utf8'), 'namespace ready\n', 'the ready line did not arrive through descriptor 4');
  } finally { rmSync(d, { recursive: true, force: true }); }
});
// Two permanent lines asked before the merge (red team, rehearsal 2): the snap images mounted at the moment of the
// probe, counted inside the namespace before the remount loop, on the mounts line; and the checker step's PATH.
test('the mounts line names the snap images at the probe; the checker step prints its PATH', () => {
  const ns = readFileSync(new URL('./locked-ns.sh', import.meta.url), 'utf8');
  assert.match(ns, /n0=\$\(wc -l < \/proc\/self\/mountinfo\)\n(#[^\n]*\n)*snaps=\$\(awk '\$5 ~ "\^\/snap\/"/, 'the snap count is not taken before the remount loop');
  assert.match(ns, /snap images at the probe: " sn/, 'the mounts line does not carry the snap count');
  const wf = readFileSync(new URL('../workflows/authoritative.yml', import.meta.url), 'utf8');
  assert.match(wf, /echo "the checker step runs with PATH=\$PATH"/);
});
// THE VERIFIER IS LOCKED TOO (SEC-2, 2026-12): it parses the compiled files the hostile build wrote, so it is not
// run by the workflow's own account (sudo, owner of the record files). It runs as a third account, pnpverify, in a
// locked namespace with no writable directory of the tree, and writes only to the pipes the checker reads.
test('lake-locked.sh: the verifier runs inside locked-ns.sh as pnpverify, with no writable dirs; no other lake command runs', () => {
  const env = locked.slice(locked.indexOf('\n  env)\n'), locked.indexOf('\n  probe)\n'));
  assert.ok(env.length > 0, 'lake-locked.sh has no env branch');
  assert.match(env, /if \[ "\$#" -ne 5 \] \|\| \[ "\$2" != "\$PNP_VERIFIER" \]/, 'env does not insist on the one verifier command');
  assert.match(env, /case "\$PNP_VERIFY_USER" in pnpverify\) ;;/, 'the verifier account is not fixed');
  assert.match(env, /exec 4>>"\$1"; shift; exec \/usr\/bin\/unshare --net --ipc --mount --pid --fork -- \/bin\/sh "\$@"' pnp-ready \\\n\s+"\$log\/ns" "\$here\/locked-ns\.sh" "\$log\/ns" "\$PNP_TC_BIN" "[^"]+" "\$PNP_GITCONFIG" "" "\$PNP_VERIFY_USER" \\\n\s+"\$PNP_TC_BIN\/lake" env "\$2" "\$3" "\$stmt\/statement\.lean" "\$5"/,
    'the verifier is not started in the locked namespace, as pnpverify, with no writable dirs and the copied statement');
  assert.match(env, /chmod 0444 "\$stmt\/statement\.lean"; chmod 0755 "\$stmt"/, 'the statement copy is writable by the verifier');
  assert.match(env, /sudo -n \/usr\/bin\/pkill -KILL -u "\$PNP_VERIFY_USER"/, 'what the verifier started may outlive it');
  assert.match(env, /> "\$log\/nsfail"; code=97/, 'a namespace that was not ready is not reported as our fault');
  assert.doesNotMatch(env, /\n\s+exec "\$PNP_TC_BIN\/lake"/, 'env still runs the plain lake as the workflow account');
  assert.doesNotMatch(locked, /^\s+exec "\$PNP_TC_BIN\/lake" "\$@"/m, 'some lake command still runs as the workflow account');
  assert.match(locked, /\n  \*\)\n\s+echo "lake-locked\.sh: lake \$\{1:-\} is not run here[^\n]*\n\s+exit 3 ;;\n/, 'other lake commands are not refused');
  // The probe makes the verifier's namespace ready too, before any outside file is placed.
  assert.match(locked, /for acct in outsider \$\{PNP_VERIFY_USER:-\}; do\n\s+rw=\$PNP_RW_DIRS; \[ "\$acct" = outsider \] \|\| rw=/);
  assert.match(locked, /"\$PNP_RW_DIRS" outsider "\$PNP_TC_BIN\/lake" "\$@"/, 'the build is not run as outsider');
});
test('locked-ns.sh: the account is outsider or pnpverify only, and is the one setpriv becomes, with no new privileges', () => {
  assert.match(ns, /tc=\$2; threads=\$3; gitcfg=\$4; rwdirs=\$5; acct=\$6; shift 6\ncase "\$acct" in\n\s+\(outsider\|pnpverify\) ;;\n\s+\(\*\) echo "not an account of the locked steps" >&2; exit 98 ;;\nesac\n/);
  assert.ok(ns.indexOf('case "$acct" in') < ns.indexOf('mount --make-rprivate /'), 'the account is checked after the namespace is changed');
  assert.match(ns, /^exec setpriv --reuid="\$acct" --regid="\$acct" --init-groups --no-new-privs \\\n\s+env -i HOME="\/home\/\$acct"/m);
  assert.match(ns, /TMPS="\/tmp \/var\/tmp \/dev\/shm \/run \/var\/crash \/home\/\$acct"/);
  assert.doesNotMatch(ns, /--reuid=outsider|HOME=\/home\/outsider/, 'the build account is still written into the script');
});
const sh = existsSync('/bin/sh');
test('the refusals RUN: lake-locked.sh refuses any lake command but build, env <verifier> and probe; locked-ns.sh any other account', { skip: !sh && 'needs /bin/sh' }, () => {
  const d = mkdtempSync(join(tmpdir(), 'pnp-verify-'));
  try {
    const stmt = join(d, 'statement.lean'); writeFileSync(stmt, 'True\n');
    const base = { PATH: process.env.PATH, PNP_TC_BIN: join(d, 'tc'), PNP_GITCONFIG: join(d, 'cfg'), PNP_RW_DIRS: join(d, 'rw'), PNP_BUILD_LOGS: d,
      PNP_VERIFY_USER: 'pnpverify', PNP_VERIFY_DIR: d, PNP_VERIFIER: join(d, 'checklemma') };
    const run = (args, env = base) => spawnSync('/bin/sh', [new URL('./lake-locked.sh', import.meta.url).pathname, ...args], { encoding: 'utf8', env });
    for (const args of [['exe', 'cache', 'get'], ['update'], ['lean', 'X.lean'], []]) {
      const r = run(args);
      assert.equal(r.status, 3, `lake ${args.join(' ')} was not refused`); assert.match(r.stderr, /is not run here/);
    }
    for (const args of [['env', join(d, 'other'), 'M', stmt, 'check'], ['env', base.PNP_VERIFIER, 'M', stmt], ['env', base.PNP_VERIFIER, 'M', join(d, 'none'), 'check'],
      ['env', 'printenv'], ['env', base.PNP_VERIFIER, 'M', stmt, 'check', 'extra']]) {
      const r = run(args);
      assert.equal(r.status, 3, `lake ${args.join(' ')} was not refused`); assert.match(r.stderr, /lake env runs only the verifier/);
    }
    const r = run(['env', base.PNP_VERIFIER, 'M', stmt, 'check'], { ...base, PNP_VERIFY_USER: 'runner' });
    assert.equal(r.status, 3); assert.match(r.stderr, /runs as pnpverify only/);
    const { PNP_VERIFY_DIR, ...noDir } = base;
    assert.notEqual(run(['env', base.PNP_VERIFIER, 'M', stmt, 'check'], noDir).status, 0, 'env ran without a directory for the statement copy');
    // locked-ns.sh stops on any other account before it changes anything (this test does not run as root).
    const n = spawnSync('/bin/sh', [new URL('./locked-ns.sh', import.meta.url).pathname, join(d, 'ready'), 'TC', '1', 'CFG', '', 'runner', '/bin/true'], { encoding: 'utf8' });
    assert.equal(n.status, 98); assert.match(n.stderr, /not an account of the locked steps/);
  } finally { rmSync(d, { recursive: true, force: true }); }
});
test('the workflow: a third account for the verifier, probed before any outside code, handed to the checker, killed by its uid', () => {
  const lock = workflow.slice(workflow.indexOf('- name: Put the file in place and lock the tree'), workflow.indexOf('- name: Run the BASE checker'));
  const run = workflow.slice(workflow.indexOf('- name: Run the BASE checker'), workflow.indexOf("- name: Print the checker's last line"));
  assert.match(lock, /sudo useradd --system --create-home --shell \/usr\/sbin\/nologin pnpverify\n\s+mkdir -m 755 "\$W\/verify"\n/);
  assert.ok(lock.indexOf('useradd --system --create-home --shell /usr/sbin/nologin pnpverify') < lock.indexOf('chmod -R a+rX,go-w "$W"'), 'the verifier account is made after the tree is locked');
  assert.match(lock, /PNP_VERIFY_USER=pnpverify \\\n[^\n]*\\\n\s+sh "\$W\/base\/\.github\/scripts\/lake-locked\.sh" probe/, 'the verifier namespace is not probed');
  assert.match(run, /PNP_VERIFY_USER=pnpverify PNP_VERIFY_DIR="\$W\/verify" PNP_VERIFIER="\$W\/base\/lean\/\.lake\/build\/bin\/checklemma" \\\n/, 'the checker is not handed the verifier account');
  assert.match(run, /sudo \/usr\/bin\/pkill -KILL -u pnpverify \|\| true/, 'the verifier account is not cleared after the check');
  assert.doesNotMatch(run, /pkill -KILL -f "\$W\/base\/lean\/\.lake\/build\/bin\/checklemma"/, 'the verifier is still expected to run as this account');
});
