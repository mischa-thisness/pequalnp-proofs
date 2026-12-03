// node --test .github/scripts/over-budget.test.mjs
// OVER BUDGET ON THE LARGEST RUNNER (SEC-10). The checker step of authoritative.yml turns a time or memory ending
// into code 6 (REFUSED, never re-run) only on pnp-8core, only for a check that was still working, never for a
// reduction or a hang, and not when the repository variable CHECK_OVER_BUDGET is "fault". This test cuts the
// ending logic out of the workflow (from ended_own() to the line before the pkill of the locked accounts) and runs
// it with bash on stubbed marker and sampler files. Elsewhere only the text is matched.
// On native Windows it is skipped unless PNP_TEST_BASH names a bash (for example Git Bash's bash.exe).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync, mkdtempSync, mkdirSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

const workflow = readFileSync(new URL('../workflows/authoritative.yml', import.meta.url), 'utf8');
const BASH = process.env.PNP_TEST_BASH || (process.platform === 'win32' ? '' : 'bash');

function endingBlock() {
  const start = workflow.indexOf('          ended_own() {\n');
  const end = workflow.indexOf('          # Nothing the compile started may outlive it');
  assert.ok(start > 0 && end > start, 'the ending logic of the checker step was not found');
  return workflow.slice(start, end).split('\n')
    .filter((l) => !/^\s*kill "\$limiter"/.test(l))
    .map((l) => l.replace(/^ {10}/, '')).join('\n');
}

// mark: the marker lines; still: the still-sample count; err: checker.err; out: checker.out's last line.
function run({ code, mark = '', still = '0', err = '', out = '', pool = 'pnp-8core', overBudget = '', kind = 'check' }) {
  const dir = mkdtempSync(join(tmpdir(), 'pnp-over-')).replace(/\\/g, '/');
  try {
    mkdirSync(join(dir, 'rt', 'sampler'), { recursive: true }); mkdirSync(join(dir, 'in'));
    writeFileSync(join(dir, 'rt', 'sampler', 'markers'), mark);
    writeFileSync(join(dir, 'rt', 'sampler', 'still'), `${still}\n`);
    writeFileSync(join(dir, 'rt', 'checker.err'), err);
    writeFileSync(join(dir, 'rt', 'checker.out'), out);
    writeFileSync(join(dir, 'in', 'gap.kind'), `${kind}\n`);
    const script = `set +e -u\nW='${dir}'; RUNNER_TEMP='${dir}/rt'; MARK='${dir}/rt/sampler/markers'; limit=2700; code=${code}\n`
      + `POOL='${pool}'; OVER_BUDGET='${overBudget}'\n${endingBlock()}\necho "CODE=$code"\n`;
    const r = spawnSync(BASH, ['-c', script], { encoding: 'utf8' });
    const m = /CODE=(\d+)/.exec(r.stdout);
    assert.ok(m, `the ending logic did not run: ${r.stdout}${r.stderr}`);
    return { code: Number(m[1]), err: readFileSync(join(dir, 'rt', 'checker.err'), 'utf8') };
  } finally { rmSync(dir, { recursive: true, force: true }); }
}

const TIME = 'time limit reached: 2700 s; ending the whole checker scope now\n';
const MACHINE = 'memory watch: the MACHINE is running short: available 400 MB\n';
const HANG = 'no progress: the scope used under 2 s of CPU in 8 minutes\n';

test('the pool the check step reads is the label runs-on resolved to', () => {
  const runsOn = /^\s+runs-on: (\$\{\{.*\}\})$/m.exec(workflow);
  assert.ok(runsOn, 'runs-on of the check job not found');
  assert.ok(workflow.includes(`      POOL: ${runsOn[1]}\n`), 'POOL is not the runs-on expression');
  assert.match(workflow, /^ {6}OVER_BUDGET: \$\{\{ vars\.CHECK_OVER_BUDGET \}\}$/m);
});

test('code 6 is a REFUSED verdict with exit 1, before the FAULT default', () => {
  const i6 = workflow.indexOf('if [ "$CODE" = 6 ]; then');
  const iFault = workflow.indexOf('          verdict=FAULT\n');
  assert.ok(i6 > 0 && i6 < iFault, 'code 6 is not handled before verdict=FAULT');
  assert.match(workflow.slice(i6, iFault), /echo "VERDICT: REFUSED \(over budget: [^"]*\)" \| tee -a "\$GITHUB_STEP_SUMMARY"\n\s+exit 1\n/);
});

test('the ending logic: refused only on the largest runner, while working', { skip: !BASH && 'no bash here (set PNP_TEST_BASH)' }, () => {
  // Time limit with progress on pnp-8core: refused.
  const t = run({ code: 124, mark: TIME, still: '2' });
  assert.equal(t.code, 6); assert.match(t.err, /^over budget: the check ran out of time on the largest runner \(pnp-8core\)/m);
  // Time limit after a stall (8 or more still samples): the FAULT as before.
  assert.equal(run({ code: 124, mark: TIME, still: '9' }).code, 124);
  // The machine running short on pnp-8core: refused.
  assert.equal(run({ code: 0, mark: MACHINE }).code, 6);
  // The checker's own memory ending (137 with its CHECKER MEMORY line): refused; 137 without the line: a FAULT.
  assert.equal(run({ code: 137, err: 'CHECKER MEMORY: the build was killed for memory\n' }).code, 6);
  assert.equal(run({ code: 137, err: 'something else\n' }).code, 137);
  // A hang stays a FAULT.
  assert.equal(run({ code: 0, mark: HANG }).code, 137);
  // On any other pool every ending stays what it was.
  for (const pool of ['pnp-4core', 'pnp-2core', 'ubuntu-24.04']) {
    assert.equal(run({ code: 124, mark: TIME, still: '2', pool }).code, 124, pool);
    assert.equal(run({ code: 0, mark: MACHINE, pool }).code, 137, pool);
    assert.equal(run({ code: 137, err: 'CHECKER MEMORY: x\n', pool }).code, 137, pool);
  }
  // Switched off by the repository variable.
  assert.equal(run({ code: 124, mark: TIME, still: '2', overBudget: 'fault' }).code, 124);
  // A reduction keeps its own rule (code 5 with progress).
  assert.equal(run({ code: 124, mark: TIME, still: '2', kind: 'reduce' }).code, 5);
  // A checker that ended on its own keeps its verdict.
  assert.equal(run({ code: 1, mark: TIME, still: '2', out: 'REJECTED does-not-compile\n' }).code, 1);
});
