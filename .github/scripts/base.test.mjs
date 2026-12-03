// node --test .github/scripts/base.test.mjs
// THE PINNED LIBRARY (SEC-6): base.sh runs here on a stand-in lean/.lake/packages. The pinned digest passes; a changed
// .olean, an added one, a link, or a manifest with no line is a FAULT; the cache tool's own modules are outside the
// digest. The lock file of the repository pins the toolchain lean/lean-toolchain names.
// THE PREBUILT BASE (PERF-3): the key moves with every file the archive is built from and with no other; pack and
// restore round-trip through a stub gh; an archive with no line, or that cannot be downloaded, is the cold path (exit
// 2); other bytes are a FAULT and nothing is extracted. zstd is a stub that passes the bytes through.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync, mkdtempSync, mkdirSync, rmSync, symlinkSync, existsSync, chmodSync, appendFileSync } from 'node:fs';
import { spawnSync, execFileSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const SCRIPT = fileURLToPath(new URL('./base.sh', import.meta.url));
const LOCK = readFileSync(new URL('../base.lock', import.meta.url), 'utf8');
const run = (args, opts = {}) => spawnSync('bash', [SCRIPT, ...args], { encoding: 'utf8', ...opts });

function setup() {
  const d = mkdtempSync(join(tmpdir(), 'pnp-base-'));
  const lean = join(d, 'lean');
  const put = (rel, text) => { const f = join(lean, rel); mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, text); };
  put('lake-manifest.json', '{"packages": []}\n');
  const lib = (pkg) => `.lake/packages/${pkg}/.lake/build/lib/lean`;
  put(`${lib('mathlib')}/Mathlib.olean`, 'm');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean`, 'a');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean.server`, 'b');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean.private`, 'c');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean.hash`, 'not hashed');
  put(`${lib('mathlib')}/Cache/IO.olean`, 'cache tool');
  put(`${lib('batteries')}/Batteries.olean`, 'bt');
  put(`${lib('batteries')}/Batteries/Tactic/OpenPrivate.olean`, 'compiled here');
  const line = () => { const r = run(['packages', lean]); assert.equal(r.status, 0, r.stdout + r.stderr); return r.stdout.trim(); };
  const verify = (lock) => { writeFileSync(join(d, 'base.lock'), lock); return run(['verify-packages', lean, join(d, 'base.lock')]); };
  return { d, lean, lib, put, line, verify, done: () => rmSync(d, { recursive: true, force: true }) };
}

test('base.sh packages: one lock line, the manifest hash and the digest', () => {
  const t = setup();
  try {
    assert.match(t.line(), /^packages [0-9a-f]{64} [0-9a-f]{64}$/);
  } finally { t.done(); }
});

test('verify-packages: the pinned library passes; a changed, an added or a linked file is a FAULT', () => {
  const t = setup();
  try {
    const lock = `# pins\n${t.line()}\n`;
    let r = t.verify(lock);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    assert.match(r.stdout, /^the compiled library: digest [0-9a-f]{64} of 5 files \(the pinned one\)$/m);
    // Outside the digest: the cache tool's own modules and Lake's hash files.
    t.put(`${t.lib('mathlib')}/Cache/IO.olean`, 'rebuilt');
    t.put(`${t.lib('batteries')}/Batteries/Tactic/OpenPrivate.olean`, 'rebuilt');
    t.put(`${t.lib('mathlib')}/Mathlib/Logic/Basic.olean.hash`, 'rewritten by a replay');
    r = t.verify(lock);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    // A changed .olean.private.
    t.put(`${t.lib('mathlib')}/Mathlib/Logic/Basic.olean.private`, 'C');
    r = t.verify(lock);
    assert.equal(r.status, 1);
    assert.match(r.stdout.trim(), /^FAULT: the compiled library is not the pinned one \(digest [0-9a-f]{64} of 5 files, .+ pins [0-9a-f]{64}\); nothing was built$/);
    t.put(`${t.lib('mathlib')}/Mathlib/Logic/Basic.olean.private`, 'c');
    assert.equal(t.verify(lock).status, 0);
    // An added module.
    t.put(`${t.lib('mathlib')}/Mathlib/Planted.olean`, 'x');
    assert.equal(t.verify(lock).status, 1);
    rmSync(join(t.lean, t.lib('mathlib'), 'Mathlib', 'Planted.olean'));
    assert.equal(t.verify(lock).status, 0);
    // A link in a build folder.
    symlinkSync('Mathlib.olean', join(t.lean, t.lib('mathlib'), 'Linked.olean'));
    r = t.verify(lock);
    assert.equal(r.status, 1);
    assert.match(r.stdout.trim(), /^FAULT: a link is in the compiled library under /);
  } finally { t.done(); }
});

test('verify-packages: a manifest with no line in the lock file is a FAULT', () => {
  const t = setup();
  try {
    const r = t.verify(`packages ${'0'.repeat(64)} ${'1'.repeat(64)}\n`);
    assert.equal(r.status, 1);
    assert.match(r.stdout.trim(), /^FAULT: .+ pins no compiled library for this lake-manifest\.json \(sha256 [0-9a-f]{64}\)/);
  } finally { t.done(); }
});

test('base.lock: the toolchain lean/lean-toolchain names is pinned, and the library of lake-manifest.json', () => {
  const tc = readFileSync(new URL('../../lean/lean-toolchain', import.meta.url), 'utf8').trim();
  const pins = LOCK.split('\n').filter((l) => l && !l.startsWith('#')).map((l) => l.split(' '));
  for (const p of pins) assert.ok(['toolchain', 'packages', 'archive'].includes(p[0]), `an unknown record: ${p.join(' ')}`);
  const t = pins.filter((p) => p[0] === 'toolchain' && p[1] === tc);
  assert.equal(t.length, 1, `no single toolchain line for ${tc}`);
  assert.match(t[0][2], /^[0-9a-f]{64}$/);
  const r = spawnSync('sha256sum', [], { input: readFileSync(new URL('../../lean/lake-manifest.json', import.meta.url)), encoding: 'utf8' });
  const m = r.stdout.split(' ')[0];
  assert.equal(pins.filter((p) => p[0] === 'packages' && p[1] === m && /^[0-9a-f]{64}$/.test(p[2])).length, 1, `no single packages line for lake-manifest.json ${m}`);
});

// A git tree with the files the key is made of, and a few it is not.
function tree() {
  const d = mkdtempSync(join(tmpdir(), 'pnp-key-'));
  const put = (rel, text) => { const f = join(d, rel); mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, text); };
  put('.github/base.lock', `# pins\ntoolchain leanprover/lean4:v4.0.0 ${'1'.repeat(64)}\npackages ${'2'.repeat(64)} ${'3'.repeat(64)}\n`);
  put('lean/lean-toolchain', 'leanprover/lean4:v4.0.0\n');
  put('lean/lake-manifest.json', '{}\n');
  put('lean/lakefile.toml', 'name = "x"\n');
  put('lean/CheckLemma.lean', 'def main : IO Unit := pure ()\n');
  put('lean/PEqualNP/Defs.lean', 'import PEqualNP.Defs.A\n');
  put('lean/PEqualNP/Defs/A.lean', 'def a := 1\n');
  put('lean/PEqualNP/Library/B.lean', 'def b := 1\n');
  put('lean/PEqualNP/Outside/L_x_1.lean', 'theorem t : True := trivial\n');
  const git = (...a) => execFileSync('git', ['-C', d, ...a], { encoding: 'utf8' });
  git('init', '-q'); git('add', '-A');
  const key = (elan = 'v4.4.0') => { const r = run(['key', d, elan]); assert.equal(r.status, 0, r.stdout + r.stderr); return r.stdout.trim(); };
  return { d, put, git, key, done: () => rmSync(d, { recursive: true, force: true }) };
}

test('base.sh key: moves with every input of the archive, and with no other file', () => {
  const t = tree();
  try {
    const k0 = t.key();
    assert.match(k0, /^[0-9a-f]{64}$/);
    assert.equal(t.key(), k0, 'not stable');
    // Not inputs: outside proofs, library modules, an archive line of the lock, a comment of the lock.
    t.put('lean/PEqualNP/Outside/L_x_1.lean', 'theorem t : True := by trivial\n');
    t.put('lean/PEqualNP/Library/B.lean', 'def b := 2\n');
    appendFileSync(join(t.d, '.github/base.lock'), `# a comment\narchive ${k0} ${'4'.repeat(64)} 123\n`);
    assert.equal(t.key(), k0, 'the key moved with a file that is not an input');
    // Inputs, one at a time.
    const moved = (what, change) => { const before = t.key(); change(); assert.notEqual(t.key(), before, `${what} does not move the key`); };
    assert.notEqual(t.key('v4.4.1'), t.key());
    moved('a definitions file', () => t.put('lean/PEqualNP/Defs/A.lean', 'def a := 2\n'));
    moved('a new definitions file', () => { t.put('lean/PEqualNP/Defs/C.lean', 'def c := 1\n'); t.git('add', 'lean/PEqualNP/Defs/C.lean'); });
    moved('the definitions root', () => t.put('lean/PEqualNP/Defs.lean', 'import PEqualNP.Defs.A\nimport PEqualNP.Defs.C\n'));
    moved('the verifier', () => t.put('lean/CheckLemma.lean', 'def main : IO Unit := pure () -- 2\n'));
    moved('the lakefile', () => t.put('lean/lakefile.toml', 'name = "y"\n'));
    moved('the manifest', () => t.put('lean/lake-manifest.json', '{"x": 1}\n'));
    moved('the toolchain', () => t.put('lean/lean-toolchain', 'leanprover/lean4:v4.0.1\n'));
    moved('a pin', () => appendFileSync(join(t.d, '.github/base.lock'), `toolchain leanprover/lean4:v4.0.1 ${'5'.repeat(64)}\n`));
  } finally { t.done(); }
});

// pack and restore with a stub gh (the release is a folder) and a pass-through zstd; the waits are cut to nothing.
function archive() {
  const d = mkdtempSync(join(tmpdir(), 'pnp-arc-'));
  const put = (rel, text, mode) => { const f = join(d, rel); mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, text); if (mode) chmodSync(f, mode); };
  put('W/elan/bin/elan', '#!/bin/sh\n', 0o755);
  put('W/elan/toolchains/leanprover--lean4---v4.0.0/bin/lean', 'lean');
  put('W/base/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean', 'm');
  put('W/base/lean/.lake/build/bin/checklemma', 'judge', 0o755);
  put('W/base/lean/.lake/build/lib/lean/PEqualNP/Defs.olean', 'defs');
  put('W/base/tools/x.sh', 'not archived');
  const script = readFileSync(SCRIPT, 'utf8');
  assert.ok(script.includes('waits="10 20 30 60"\n'));
  writeFileSync(join(d, 'base.sh'), script.replace('waits="10 20 30 60"\n', 'waits="0 0 0 0"\n'));
  put('bin/zstd', '#!/bin/sh\nexec cat\n', 0o755);
  put('bin/gh', `#!/bin/sh\necho "$*" >> "${d}/gh.log"\n[ "\${GH_FAIL:-}" = 1 ] && exit 1\n` +
    'while [ $# -gt 0 ]; do [ "$1" = --dir ] && dir=$2; shift; done\n' + `cp "${d}"/rel/base.tar.zst.* "$dir"/\n`, 0o755);
  const env = (extra = {}) => ({ ...process.env, PATH: `${join(d, 'bin')}${process.platform === 'win32' ? ';' : ':'}${process.env.PATH}`, ...extra });
  const sh = (args, extra) => spawnSync('bash', [join(d, 'base.sh'), ...args], { encoding: 'utf8', env: env(extra) });
  const K = 'a'.repeat(64);
  return { d, put, sh, K, done: () => rmSync(d, { recursive: true, force: true }) };
}

test('base.sh pack and restore: the recorded archive round-trips; no line or no download is the cold path; other bytes a FAULT', () => {
  const t = archive();
  try {
    let r = t.sh(['pack', join(t.d, 'W'), join(t.d, 'rel'), t.K]);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    const line = r.stdout.trim().split('\n').pop();
    assert.match(line, new RegExp(`^archive ${t.K} [0-9a-f]{64} [1-9][0-9]*$`));
    assert.ok(existsSync(join(t.d, 'rel', 'base.tar.zst.000')), 'no part');
    const lock = join(t.d, 'base.lock');
    // No line: the cold path, nothing downloaded.
    writeFileSync(lock, '# pins\n');
    r = t.sh(['restore', join(t.d, 'W2'), lock, t.K, 'o/r']);
    assert.equal(r.status, 2, r.stdout + r.stderr);
    assert.equal(r.stdout.trim(), `base archive: none recorded for key ${t.K}; the cold path`);
    assert.ok(!existsSync(join(t.d, 'gh.log')), 'downloaded with no line');
    // The recorded line: restored, the two folders only.
    writeFileSync(lock, `# pins\n${line}\n`);
    r = t.sh(['restore', join(t.d, 'W2'), lock, t.K, 'o/r']);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    assert.equal(readFileSync(join(t.d, 'W2/base/lean/.lake/build/bin/checklemma'), 'utf8'), 'judge');
    assert.equal(readFileSync(join(t.d, 'W2/elan/toolchains/leanprover--lean4---v4.0.0/bin/lean'), 'utf8'), 'lean');
    assert.ok(!existsSync(join(t.d, 'W2/base/tools')), 'more than the two folders was extracted');
    assert.match(readFileSync(join(t.d, 'gh.log'), 'utf8'), new RegExp(`^release download base-${t.K} --repo o/r --dir \\S+ --pattern base\\.tar\\.zst\\.\\*$`, 'm'));
    // Never over an existing place.
    r = t.sh(['restore', join(t.d, 'W2'), lock, t.K, 'o/r']);
    assert.equal(r.status, 1);
    // Other bytes: a FAULT, nothing extracted, no retry.
    rmSync(join(t.d, 'gh.log'));
    appendFileSync(join(t.d, 'rel', 'base.tar.zst.000'), 'x');
    r = t.sh(['restore', join(t.d, 'W3'), lock, t.K, 'o/r']);
    assert.equal(r.status, 1);
    assert.match(r.stdout.trim(), /^FAULT: the base archive's sha256 is not the recorded one \(got [0-9a-f]{64}\); nothing was extracted$/);
    assert.ok(!existsSync(join(t.d, 'W3', 'elan')) && !existsSync(join(t.d, 'W3', 'base')), 'something was extracted');
    assert.equal(readFileSync(join(t.d, 'gh.log'), 'utf8').trim().split('\n').length, 1, 'other bytes were downloaded again');
    // A download that keeps failing: five tries, then the cold path.
    rmSync(join(t.d, 'gh.log'));
    r = t.sh(['restore', join(t.d, 'W4'), lock, t.K, 'o/r'], { GH_FAIL: '1' });
    assert.equal(r.status, 2, r.stdout + r.stderr);
    assert.equal(r.stdout.trim().split('\n').pop(), `base archive: the release base-${t.K} could not be downloaded (5 tries); the cold path`);
    assert.equal(readFileSync(join(t.d, 'gh.log'), 'utf8').trim().split('\n').length, 5);
  } finally { t.done(); }
});

test('base.sh pack: an outside-written module in the build is never archived', () => {
  const t = archive();
  try {
    t.put('W/base/lean/.lake/build/lib/lean/PEqualNP/Outside/L_x_1.olean', 'outside');
    const r = t.sh(['pack', join(t.d, 'W'), join(t.d, 'rel'), t.K]);
    assert.equal(r.status, 1);
    assert.equal(r.stdout.trim(), 'FAULT: an outside module is in the build; it is never archived');
    assert.ok(!existsSync(join(t.d, 'rel', 'base.tar.zst.000')));
  } finally { t.done(); }
});

const wf = (n) => readFileSync(new URL(`../workflows/${n}`, import.meta.url), 'utf8');
test('base.yml: main only, opt-in on push, writes one release, no action, no secret, the same pins, base code only', () => {
  const base = wf('base.yml'); const auth = wf('authoritative.yml');
  const pin = (w, k) => { const m = w.match(new RegExp(`^\\s+${k}: (\\S+)$`, 'm')); assert.ok(m, `no ${k}`); return m[1]; };
  for (const k of ['ELAN_VERSION', 'ELAN_SHA256']) assert.equal(pin(base, k), pin(auth, k), `base.yml pins another ${k}`);
  assert.doesNotMatch(base, /^\s+(?:- )?uses:/m, 'uses an action');
  assert.doesNotMatch(base, /secrets\./, 'names a secret');
  assert.match(base, /^on:\n  workflow_dispatch:\n  push:\n    branches: \[main\]\n    paths:\n/m);
  assert.doesNotMatch(base, /^\s+(pull_request|pull_request_target|schedule|workflow_run):/m, 'another trigger');
  assert.match(base, /^permissions:\n  contents: write\n\n/m, 'more than contents: write');
  assert.match(base, /\n    if: github\.event_name == 'workflow_dispatch' \|\| vars\.PNP_BASE_ON_PUSH == 'on'\n/, 'a push builds without the opt-in');
  assert.match(base, /\[ "\$GITHUB_REF" = "refs\/heads\/\$DEFAULT_BRANCH" \] \|\| \{ echo "REFUSED: start this run from \$DEFAULT_BRANCH"; exit 1; \}/);
  assert.match(base, /sparse-checkout set --no-cone '\/\*' '!\/lean\/PEqualNP\/Outside\/\*'/, 'the outside proofs are checked out');
  assert.match(base, /sh "\$W\/base\/\.github\/scripts\/install-elan\.sh" "\$ELAN_VERSION" "\$ELAN_SHA256" "\$ELAN_HOME" "\$\(cat "\$W\/base\/lean\/lean-toolchain"\)" "\$W\/base\/\.github\/base\.lock"/);
  assert.match(base, /"\$tc\/lake" exe cache get\n\s+bash "\$W\/base\/\.github\/scripts\/base\.sh" verify-packages \. "\$W\/base\/\.github\/base\.lock"/);
  assert.match(base, /\.\.\/tools\/bin\/lake build checklemma \+Mathlib \+PEqualNP\.Defs\n/);
  assert.match(base, /FAULT: the base build built an outside-written module/);
  assert.match(base, /bash "\$W\/base\/\.github\/scripts\/base\.sh" pack "\$W" "\$out" "\$KEY"/);
  assert.match(base, /gh release create "base-\$KEY" --repo "\$GITHUB_REPOSITORY" --target "\$GITHUB_SHA"/);
  assert.match(base, /FAULT: the release base-\$KEY already exists; it is never replaced/);
  // The workflow's W is the check workflows' W: Lake's traces are restored where they were made.
  assert.equal(pin(base, 'W'), pin(auth, 'W'));
  assert.equal(pin(base, 'W'), pin(wf('library-build.yml'), 'W'));
});

test('authoritative.yml and library-build.yml: the recorded archive or the cold path, and the library checked either way', () => {
  for (const name of ['authoritative.yml', 'library-build.yml']) {
    const w = wf(name);
    const keyAt = w.indexOf('bash "$W/base/.github/scripts/base.sh" key "$W/base" "$ELAN_VERSION"');
    const restoreAt = w.indexOf('bash "$W/base/.github/scripts/base.sh" restore "$W" "$W/base/.github/base.lock" "$k" "$GITHUB_REPOSITORY"; rc=$?');
    const installAt = w.indexOf('sh "$W/base/.github/scripts/install-elan.sh"');
    assert.ok(keyAt > 0 && keyAt < restoreAt && restoreAt < installAt, `${name}: the key, the restore, then the cold install`);
    assert.match(w, /case "\$rc" in\n\s+0\) echo "BASE_RESTORED=yes" >> "\$GITHUB_ENV"[\s\S]+?\n\s+2\) echo "BASE_RESTORED=no" >> "\$GITHUB_ENV"\n\s+sh "\$W\/base\/\.github\/scripts\/install-elan\.sh"[^\n]+\n\s+;;\n\s+\*\) exit 1 ;;\n\s+esac/, `${name}: exit 2 is the cold path, anything else but 0 stops`);
    assert.match(w, /\[ "\$BASE_RESTORED" = yes \] \|\| "\$TC_BIN\/lake" exe cache get\n[\s\S]{0,400}?bash "\$W\/base\/\.github\/scripts\/base\.sh" verify-packages \. "\$W\/base\/\.github\/base\.lock"\n/, `${name}: the library is not checked after the cache or the archive`);
    assert.ok(w.indexOf('verify-packages') < w.indexOf('../tools/bin/lake build "$@"'), `${name}: the library is checked before the base build`);
  }
});
