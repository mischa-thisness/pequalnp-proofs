// node --test tools/audit-fleet.test.mjs : the module lists of tools/audit-fleet.sh (FEAT-14), read from the tree with no
// Lean. The audit itself, which needs the verifier and compiled modules, is judged on the checker's fixtures in
// tools/check-lean.test.mjs.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = fileURLToPath(new URL('..', import.meta.url));
const SCRIPT = join(ROOT, 'tools', 'audit-fleet.sh');
const run = (...args) => spawnSync('sh', [SCRIPT, ...args], { cwd: ROOT, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
const list = (what) => {
  const r = run(what);
  assert.equal(r.status, 0, r.stderr);
  return r.stdout.split('\n').filter(Boolean);
};
// Asked of sh, which runs the script: python3 may be a shell shim that node cannot start itself.
const noPython = spawnSync('sh', ['-c', 'command -v python3'], { encoding: 'utf8' }).status !== 0 && 'no python3 on PATH';

test('statements: every L<n> module directly in a program folder, never the definitions root or an outside proof', { skip: noPython }, () => {
  const s = list('statements');
  assert.ok(s.length > 0, 'no statement module found');
  assert.deepEqual(s, [...s].sort(), 'not sorted');
  for (const m of s) {
    assert.match(m, /^PEqualNP\.[A-Za-z0-9_]+\.L[0-9]+[A-Za-z0-9_]*$/, m);
    assert.doesNotMatch(m, /^PEqualNP\.(Defs|Outside)\./, m);
    assert.ok(existsSync(join(ROOT, 'lean', ...m.split('.')) + '.lean'), `${m} has no file`);
  }
  // Helpers below a program folder are built, not audited: they declare no theorem named after themselves.
  assert.ok(!s.some((m) => m.split('.').length !== 3), 'a nested module is listed as a statement module');
});

test('modules and outside-dependent split our own modules in two, and neither lists an outside proof', { skip: noPython }, () => {
  const mods = list('modules');
  const dep = list('outside-dependent');
  assert.ok(mods.includes('PEqualNP.Defs'), 'the definitions root is not in the build set');
  const both = mods.filter((m) => dep.includes(m));
  assert.deepEqual(both, [], 'a module is in both lists');
  for (const m of [...mods, ...dep]) assert.doesNotMatch(m, /^PEqualNP\.Outside\./, m);
  for (const m of list('statements')) assert.ok(mods.includes(m) || dep.includes(m), `${m} is in neither list`);
});

test('a wrong call and a name that is not a module are faults (exit 3), with nothing audited', { skip: noPython }, () => {
  let r = run();
  assert.equal(r.status, 3); assert.match(r.stderr, /tools\/audit-fleet\.sh statements/);
  r = run('audit', 'PEqualNP.Library.L018; rm -rf x');
  assert.equal(r.status, 3); assert.match(r.stderr, /not a module name/); assert.doesNotMatch(r.stdout, /^AUDIT /m);
  r = run('audit', '-o');
  assert.equal(r.status, 3); assert.match(r.stderr, /-o needs a file/);
});
