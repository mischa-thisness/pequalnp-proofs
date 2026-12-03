// node --test .github/scripts/hosted-runner.test.mjs
// SEC-14: the jobs that take a pnp-* runner label and then run privileged and hostile steps (authoritative.yml's
// check job, library-build.yml's build job, fleet-audit.yml's audit job) refuse, as their very first step, any runner
// that is not GitHub-hosted.
// The step is also run with bash for both values of RUNNER_ENVIRONMENT (skipped on native Windows unless
// PNP_TEST_BASH names a bash).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';

const BASH = process.env.PNP_TEST_BASH || (process.platform === 'win32' ? '' : 'bash');
const NAME = '      - name: Refuse a runner that is not GitHub-hosted\n';

// The text of the first step of the job whose runs-on mentions a pnp-* label.
function firstStep(file) {
  const wf = readFileSync(new URL(`../workflows/${file}`, import.meta.url), 'utf8');
  const runsOn = wf.search(/^ {4}runs-on: .*pnp-8core/m);
  assert.ok(runsOn > 0, `${file}: no job takes a pnp-* label`);
  const steps = wf.indexOf('\n    steps:\n', runsOn);
  assert.ok(steps > 0, `${file}: the job has no steps`);
  const firstName = wf.indexOf('\n      - name: ', steps) + 1;
  const next = wf.indexOf('\n      - name: ', firstName + 1);
  return wf.slice(firstName, next);
}

for (const file of ['authoritative.yml', 'library-build.yml', 'fleet-audit.yml']) {
  test(`${file}: the first step of the pnp-* job refuses a runner that is not GitHub-hosted`, () => {
    const step = firstStep(file);
    assert.ok(step.startsWith(NAME), `${file}: the first step is not the hosted-runner check:\n${step.slice(0, 200)}`);
    assert.match(step, /\[ "\$\{RUNNER_ENVIRONMENT:-\}" = github-hosted \] \|\| \{ echo "FAULT: not a GitHub-hosted runner[^"]*"; exit 1; \}/);
    assert.doesNotMatch(step, /\bif:/, `${file}: the check must not be conditional`);
  });

  test(`${file}: the check passes on a hosted runner and stops a self-hosted one`, { skip: !BASH && 'no bash here (set PNP_TEST_BASH)' }, () => {
    const body = firstStep(file).split('\n').filter((l) => /^ {10}\S/.test(l)).map((l) => l.slice(10)).join('\n');
    const runWith = (env) => spawnSync(BASH, ['-c', body], { encoding: 'utf8', env: { ...process.env, RUNNER_ENVIRONMENT: env } });
    assert.equal(runWith('github-hosted').status, 0);
    const self = runWith('self-hosted');
    assert.equal(self.status, 1);
    assert.match(self.stdout, /^FAULT: not a GitHub-hosted runner \(RUNNER_ENVIRONMENT=self-hosted\)/);
    assert.equal(runWith('').status, 1);
  });
}
