// node --test tools/check-lean.test.mjs : the checker's own suite. Each fixture of lean/CheckerSuite/ is judged by
// tools/check-lean.mjs, end to end (build, verifier, MANIFEST), and the exit status and the REJECTED class must be the
// ones in FIXTURES below. A change to lean/CheckLemma.lean or tools/check-lean.mjs that accepts more, or refuses
// differently, fails here.
//
// The fixture runs need what the checker needs: Linux or macOS, the pinned toolchain (elan, or PEQUALNP_REAL_LAKE) and
// the prebuilt Mathlib in lean/.lake (`lake exe cache get` in lean/). Without them they are skipped, by name, with the
// reason; PNP_CHECKER_SUITE=1 (the tests workflow's checker job) turns a missing prerequisite into a failure. The first
// fixture run also builds the definitions root, which takes minutes. The tests that need no Lean run everywhere.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = fileURLToPath(new URL('..', import.meta.url));
const LEAN = join(ROOT, 'lean');
const CHECKER = join(ROOT, 'tools', 'check-lean.mjs');
const SUITE = join(LEAN, 'CheckerSuite');
const MATHLIB_OLEAN = join(LEAN, '.lake', 'packages', 'mathlib', '.lake', 'build', 'lib', 'lean', 'Mathlib.olean');

const S = '∀ n : Nat, n + 0 = n';   // the recorded statement of every reduction fixture
// [module under CheckerSuite, kind, recorded statement, expected: 'ACCEPTED' or the REJECTED class]
const FIXTURES = [
  ['Check', 'check', '2 + 2 = 4', 'ACCEPTED'],
  ['Refute', 'refute', '2 + 2 = 5', 'ACCEPTED'],
  ['WithHelper', 'check', '2 + 2 = 4', 'ACCEPTED'],
  ['SameTheorem', 'check', '∀ a b c : Nat, a / b / c = a / c / b', 'ACCEPTED'],
  ['EqLemma', 'check', '∀ m n : Nat, Nat.lcm m n = m * n / Nat.gcd m n', 'ACCEPTED'],
  ['Reduce', 'reduce', S, 'ACCEPTED'],
  ['ReduceAnonymous', 'reduce', S, 'ACCEPTED'],
  ['ReduceMatch', 'reduce', S, 'ACCEPTED'],
  ['ReduceHypothesisAbsurd', 'reduce', '∀ n : Nat, n < 0 → n = 5', 'ACCEPTED'],
  ['DoesNotCompile', 'check', '2 + 2 = 4', 'does-not-compile'],
  ['Sorry', 'check', '2 + 2 = 4', 'sorry'],
  ['Axiom', 'check', '2 + 2 = 5', 'axiom'],
  ['NativeDecide', 'check', '2 + 2 = 4', 'axiom'],
  ['WrongStatement', 'check', '2 + 2 = 5', 'statement'],
  ['WrongName', 'check', '2 + 2 = 4', 'no-theorem'],
  ['Redeclares', 'check', '2 + 2 = 4', 'redeclares'],
  ['RedeclaresTheorem', 'check', '2 + 2 = 4', 'redeclares'],
  ['Universe', 'check', '∀ (α : Type) (a : α), a = a', 'statement'],
  ['StatementTactic', 'check', '(by exact 2 + 2 = 4)', 'statement'],
  ['StatementElab', 'check', 'by_elab pure (Lean.mkConst ``True)', 'statement'],
  ['ReduceOne', 'reduce', S, 'reduce-shape'],
  ['ReduceFive', 'reduce', S, 'reduce-shape'],
  ['ReduceDependent', 'reduce', S, 'reduce-shape'],
  ['ReduceSelf', 'reduce', S, 'reduce-child'],
  ['ReduceString', 'reduce', S, 'reduce-child'],
  ['ReduceMeta', 'reduce', S, 'reduce-child'],
  ['ReduceFalse', 'reduce', S, 'reduce-waste'],
  ['ReduceContradiction', 'reduce', S, 'reduce-waste'],
  ['ReduceAbsurd', 'reduce', S, 'reduce-waste'],
  ['ReduceExtra', 'reduce', S, 'reduce-extra'],
  ['ReduceFakeMatcher', 'reduce', S, 'reduce-extra'],
];
// Modules of the suite that are imported by fixtures and never judged themselves.
const HELPERS = ['Helper'];
// Modules the root lean/CheckerSuite.lean leaves out, so `lake build CheckerSuite` succeeds.
const BROKEN = ['DoesNotCompile'];
// What each accepted fixture rests on, beyond itself; and the children each accepted reduction must print.
const RESTS_ON = { WithHelper: ['CheckerSuite.Helper'] };
const CHILDREN = {
  Reduce: ['∀ (x1 : ℕ), (0 : ℕ) + x1 = x1', '∀ (x1 x2 : ℕ), x1 + x2 = x2 + x1'],
  ReduceAnonymous: ['(∀ (x1 : ℕ), (0 : ℕ) + x1 = x1) ∧ ∀ (x1 : ℕ), x1 * (1 : ℕ) = x1', '∀ (x1 x2 : ℕ), x1 + x2 = x2 + x1'],
  ReduceMatch: ['∀ (x1 : ℕ), (0 : ℕ) + x1 = x1', '∀ (x1 x2 : ℕ), x1 + x2 = x2 + x1'],
  ReduceHypothesisAbsurd: ['∀ (x1 : ℕ), (0 : ℕ) ≤ x1', '∀ (x1 x2 : ℕ), x1 ≤ x2 → ¬x2 < x1'],
};

const work = mkdtempSync(join(tmpdir(), 'check-lean-test-'));
process.on('exit', () => rmSync(work, { recursive: true, force: true }));
let n = 0;
const statementFile = (text) => { const p = join(work, `statement-${n++}.txt`); writeFileSync(p, text); return p; };
// The checker as a caller starts it, from this clone; its build queue keeps its slots in a folder of this run.
const env = () => {
  const { PEQUALNP_REPO_ROOT, PEQUALNP_IN_QUEUE, ...rest } = process.env;
  return { ...rest, PEQUALNP_HOME: join(work, 'queue') };
};
const check = (args, timeout = 60_000) =>
  spawnSync(process.execPath, [CHECKER, ...args], { cwd: ROOT, encoding: 'utf8', env: env(), timeout, maxBuffer: 64 * 1024 * 1024 });
const lines = (r) => r.stdout.trim().split('\n');
const sha256 = (p) => createHash('sha256').update(readFileSync(p)).digest('hex');

// ---- Without Lean -------------------------------------------------------------------------------------------------

test('every fixture file has a row, every row has a file, and the root imports every fixture that compiles', () => {
  const files = readdirSync(SUITE).filter((f) => f.endsWith('.lean')).map((f) => f.slice(0, -'.lean'.length)).sort();
  const rows = FIXTURES.map(([m]) => m);
  assert.equal(new Set(rows).size, rows.length, 'a fixture is listed twice');
  assert.deepEqual(files, [...rows, ...HELPERS].sort());
  const imported = [...readFileSync(join(LEAN, 'CheckerSuite.lean'), 'utf8').matchAll(/^import CheckerSuite\.(\w+)$/gm)].map((m) => m[1]).sort();
  assert.deepEqual(imported, files.filter((f) => !BROKEN.includes(f)));
  for (const [m, kind, , want] of FIXTURES) {
    const src = readFileSync(join(SUITE, `${m}.lean`), 'utf8');
    // The header says what the row says, so a reader of the fixture knows its verdict.
    assert.match(src, new RegExp(`kind ${kind}:\\s+${want === 'ACCEPTED' ? 'ACCEPTED' : `REJECTED \\(${want}\\)`}`), `${m}: header`);
  }
});

test('on Windows the checker refuses with a fault before anything is judged', { skip: process.platform !== 'win32' && 'not Windows' }, () => {
  const r = check([join(SUITE, 'Check.lean'), statementFile('2 + 2 = 4')]);
  assert.equal(r.status, 3);
  assert.match(r.stderr, /^CHECKER FAULT: the checker runs on Linux or macOS/);
  assert.equal(r.stdout, '');
});

const posix = process.platform === 'win32' && 'the checker runs on Linux or macOS only';
test('a wrong call is a fault (exit 3), never a verdict', { skip: posix }, () => {
  const stmt = statementFile('2 + 2 = 4');
  for (const [args, why] of [
    [[], /usage: node tools\/check-lean\.mjs/],
    [[join(SUITE, 'Check.lean'), stmt, 'prove'], /kind must be check, refute or reduce, got "prove"/],
    // The verifier's audit kind judges no statement: it is never a kind of a verdict.
    [[join(SUITE, 'Check.lean'), stmt, 'audit'], /kind must be check, refute or reduce, got "audit"/],
    [[join(SUITE, 'Missing.lean'), stmt], /the lemma file .* does not exist/],
    [[join(SUITE, 'Check.lean'), join(work, 'missing.txt')], /the statement file .* does not exist/],
  ]) {
    const r = check(args);
    assert.equal(r.status, 3, `${args}: ${r.stderr}`);
    assert.match(r.stderr, why);
    assert.doesNotMatch(r.stdout, /ACCEPTED|REJECTED/);
  }
});

test('a file outside the project libraries is REJECTED (not-a-project-module) before anything is built', { skip: posix }, () => {
  const r = check([join(LEAN, 'CheckLemma.lean'), statementFile('2 + 2 = 4')]);
  assert.equal(r.status, 1, r.stderr);
  assert.match(lines(r).at(-1), /^REJECTED \(not-a-project-module\): /);
  assert.doesNotMatch(r.stderr, /checker stage: building/);
});

// ---- The fixtures, judged end to end ------------------------------------------------------------------------------

const missing = (() => {
  if (process.platform === 'win32') return 'the checker runs on Linux or macOS only';
  if (!existsSync(MATHLIB_OLEAN)) return 'no prebuilt Mathlib in lean/.lake (run `lake exe cache get` in lean/)';
  const v = spawnSync(join(ROOT, 'tools', 'bin', 'lake'), ['--version'], { cwd: LEAN, encoding: 'utf8', timeout: 120_000 });
  if (v.error || v.status !== 0) return 'no lake for the pinned toolchain (install elan, or set PEQUALNP_REAL_LAKE)';
  return null;
})();
if (missing && process.env.PNP_CHECKER_SUITE === '1') {
  test('PNP_CHECKER_SUITE=1: the fixtures can be judged on this machine', () => assert.fail(missing));
}

for (const [m, kind, statement, want] of FIXTURES) {
  const mod = `CheckerSuite.${m}`;
  const file = join(SUITE, `${m}.lean`);
  // The first run builds the verifier and the definitions root; later ones find them built.
  test(`${mod} (${kind}): ${want === 'ACCEPTED' ? 'ACCEPTED' : `REJECTED (${want})`}`, { skip: missing ?? false, timeout: 45 * 60_000 }, () => {
    const r = check([file, statementFile(statement), kind], 40 * 60_000);
    const out = lines(r);
    const last = out.at(-1);
    const why = `exit ${r.status}\n--- stdout\n${r.stdout.slice(-4000)}\n--- stderr\n${r.stderr.slice(-4000)}`;
    if (want !== 'ACCEPTED') {
      assert.equal(r.status, 1, why);
      assert.match(last, new RegExp(`^REJECTED \\(${want}\\): `), why);
      assert.ok(!out.some((l) => l.startsWith('MANIFEST ') || l.startsWith('ACCEPTED')), why);
      return;
    }
    assert.equal(r.status, 0, why);
    assert.ok(last.startsWith(`ACCEPTED (${kind}): ${mod}; `), why);
    const manifestLine = out.at(-2);
    assert.ok(manifestLine.startsWith('MANIFEST '), why);
    const manifest = JSON.parse(manifestLine.slice('MANIFEST '.length));
    const rests = manifest.rests_on.map((e) => e.module).sort();
    assert.deepEqual(rests, [mod, ...(RESTS_ON[m] ?? [])].sort());
    assert.equal(manifest.rests_on.find((e) => e.module === mod).sha256, sha256(file), 'the MANIFEST hash is the source hash');
    assert.ok(manifest.defs.some((e) => e.module === 'PEqualNP.Defs'), 'the definitions root is hashed');
    for (const e of [...manifest.rests_on, ...manifest.defs]) assert.match(e.sha256, /^[0-9a-f]{64}$/);
    assert.ok(!out.some((l) => l.startsWith('MODULES ') || l.startsWith('DEFS ')), 'the verifier\'s lists are not passed on');
    const children = out.filter((l) => l.startsWith('CHILD ')).map((l) => l.replace(/^CHILD \d+ /, ''));
    if (kind === 'reduce') {
      assert.ok(out.includes(`CHILDREN ${CHILDREN[m].length}`), why);
      assert.deepEqual(children, CHILDREN[m]);
    } else {
      assert.deepEqual(children, []);
    }
  });
}

// ---- The fleet audit (FEAT-14): the verifier's audit kind, through tools/audit-fleet.sh ---------------------------

// [module under CheckerSuite, 'pass' with its axioms, or the REJECTED class]. No statement is read: WrongStatement
// passes (its theorem is sound, only not of the statement its row records). Three a verifier run (AUDIT_BATCH), so a
// run's list file is read and the next run starts where it ended.
const AUDITS = [
  ['Check', 'pass', '[]'],
  ['WithHelper', 'pass', '[]'],
  ['WrongStatement', 'pass', '[]'],
  ['Sorry', 'sorry'],
  ['Axiom', 'axiom'],
  ['NativeDecide', 'axiom'],
  ['WrongName', 'no-theorem'],
  ['Redeclares', 'redeclares'],
];
const AUDIT = join(ROOT, 'tools', 'audit-fleet.sh');
const LAKE_SHIM = join(ROOT, 'tools', 'bin', 'lake');
const audit = (args) => spawnSync('sh', [AUDIT, 'audit', ...args], {
  cwd: ROOT, encoding: 'utf8', env: { ...env(), AUDIT_LAKE: LAKE_SHIM, AUDIT_BATCH: '3' }, timeout: 40 * 60_000, maxBuffer: 64 * 1024 * 1024 });

test('the fleet audit: steps 1-3 of the verifier on each module, never ACCEPTED, a REJECTED class for each refusal', { skip: missing ?? false, timeout: 45 * 60_000 }, () => {
  const mods = AUDITS.map(([m]) => `CheckerSuite.${m}`);
  const b = spawnSync(LAKE_SHIM, ['build', 'checklemma', ...mods], { cwd: LEAN, encoding: 'utf8', env: env(), timeout: 40 * 60_000, maxBuffer: 64 * 1024 * 1024 });
  assert.equal(b.status, 0, `${b.stdout.slice(-4000)}\n${b.stderr.slice(-4000)}`);
  const json = join(work, 'audit.json');
  const r = audit(['-o', json, ...mods]);
  const why = `exit ${r.status}\n--- stdout\n${r.stdout.slice(-4000)}\n--- stderr\n${r.stderr.slice(-4000)}`;
  assert.equal(r.status, 1, why);   // a module was REJECTED, none was a fault
  assert.doesNotMatch(r.stdout, /ACCEPTED/, why);
  const out = lines(r).filter((l) => l.startsWith('AUDIT '));
  assert.equal(out.length, AUDITS.length, why);
  const rows = JSON.parse(readFileSync(json, 'utf8'));
  assert.match(rows.checker_version, /^check-lean \d+$/);
  AUDITS.forEach(([m, want, axioms], i) => {
    const mod = `CheckerSuite.${m}`;
    const row = rows.modules[i];
    assert.equal(row.module, mod);
    if (want === 'pass') {
      assert.equal(out[i], `AUDIT pass ${mod} axioms ${axioms}`, why);
      assert.equal(row.result, 'pass'); assert.deepEqual(row.axioms, []);
    } else {
      assert.ok(out[i].startsWith(`AUDIT rejected ${mod} ${want} `), `${mod}: ${out[i]}`);
      assert.equal(row.result, 'rejected'); assert.equal(row.class, want);
    }
  });
});

test('the fleet audit: a module that was never built is a fault (exit 3), never a pass', { skip: missing ?? false, timeout: 10 * 60_000 }, () => {
  const r = audit(['CheckerSuite.DoesNotCompile']);
  assert.equal(r.status, 3, r.stdout + r.stderr);
  assert.match(r.stdout, /^AUDIT fault CheckerSuite\.DoesNotCompile .*does not exist/m);
});
