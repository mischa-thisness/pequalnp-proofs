// node --test .github/scripts/defs-gate.test.mjs
// The text rule of defs-gate.mjs for a new definitions file: one fixture per way a file could change what other text
// means (an instance, a priority, notation, an attribute, an option, an axiom, code run at compile time), the honest
// shapes the definitions root already uses, and every definitions file of this tree, which must pass as it is. Then the
// append-only rule on scratch git repositories, and the dependents walk an exception uses.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { appendOnly, checkDefsText, dependents, EXCEPTIONS, strip } from './defs-gate.mjs';

const ROOT = dirname(dirname(dirname(fileURLToPath(import.meta.url))));
const head = 'import Mathlib\nimport PEqualNP.Defs.Base\n\nnamespace PEqualNP\n\n';
const refused = (name, body, word) => test(`refused: ${name}`, () => {
  const p = checkDefsText(head + body);
  assert.ok(p.some((x) => x.msg.includes(word)), `not refused for ${word}: ${JSON.stringify(p)}`);
});
const passes = (name, body) => test(`passes: ${name}`, () => {
  assert.deepEqual(checkDefsText(head + body), []);
});

refused('an instance of another class', 'instance : LE ℕ := ⟨fun _ _ => True⟩\n', 'instance of LE');
refused('a named instance of another class', 'instance myLE (n : ℕ) : LE (Fin n) := ⟨fun _ _ => True⟩\n', 'instance of LE');
refused('a local instance of another class', 'local instance : LE ℕ := ⟨fun _ _ => True⟩\n', 'instance of LE');
refused('a priority', 'instance (priority := high) : Decidable True := isTrue trivial\n', 'priority');
refused('an instance with no readable class', 'instance foo := (inferInstance : Decidable True)\n', 'could not be read');
refused('an instance written with where', 'instance foo where\n  le _ _ := True\n', 'could not be read');
refused('deriving another class', 'inductive T | a | b\n  deriving Ord\n', 'deriving Ord');
refused('deriving instance of another class', 'inductive T | a | b\nderiving instance Ord for T\n', 'deriving Ord');
refused('notation', 'notation "⊢⊢" => True\n', 'notation');
refused('local notation', 'local notation "x" => 1\n', 'notation');
refused('an infix', 'infixl:65 " +++ " => HAdd.hAdd\n', 'infixl');
refused('a macro', 'macro "foo" : term => `(1)\n', 'macro');
refused('syntax', 'syntax "foo" : term\n', 'syntax');
refused('an elaborator', 'elab "foo" : term => pure default\n', 'elab');
refused('a global attribute', 'attribute [instance] foo\n', 'attribute command');
refused('a simp attribute', 'attribute [simp] Nat.add_comm\n', 'attribute command');
refused('an @[instance]', '@[instance] def foo : LE ℕ := ⟨fun _ _ => True⟩\n', '@[instance]');
refused('an @[simp]', '@[simp] theorem foo : True := trivial\n', '@[simp]');
refused('a default instance', '@[default_instance] instance : Decidable True := isTrue trivial\n', 'default_instance');
refused('set_option', 'set_option autoImplicit true\n', 'set_option');
refused('an axiom', 'axiom bad : False\n', 'axiom');
refused('sorry', 'def x : ℕ := sorry\n', 'sorry');
refused('unsafe', 'unsafe def x : ℕ := 1\n', 'unsafe');
refused('implemented_by', '@[implemented_by y] def x : ℕ := 1\n', 'implemented_by');
refused('initialize', 'initialize pure ()\n', 'initialize');
refused('#eval', '#eval 1\n', '#eval');
refused('#check', '#check Nat\n', '#check');
refused('export', 'export Nat (succ)\n', 'export');
refused('a hidden direction change', 'def x : ℕ := 1 -- \u202E\n', 'invisible');
refused('code after a comment on the same line', '/- a note -/ set_option x true\n', 'set_option');
refused('code after a nested comment', '/- outer /- inner -/ still -/ axiom bad : False\n', 'axiom');
// Attacker review: text the blanking could misread, and instances of another class under an allowed name.
refused('a string literal', 'def s : String := "set_option axiom"\n', 'string literal');
refused('a char literal that opens a fake string', "def c : Char := '\"'\ninstance : LE ℕ := ⟨fun _ _ => True⟩\ndef d : ℕ := 0 -- \"\n", 'string literal');
refused('a raw string ending in a backslash', 'def s := r"\\"\ninstance : LE ℕ := ⟨fun _ _ => True⟩\ndef t := "x"\n', 'string literal');
refused('a «quoted» name', 'def «x» : ℕ := 1\n', 'quoted');
refused('an instance of another class behind an arrow', 'instance : Decidable True → LE ℕ := fun _ => ⟨fun _ _ => True⟩\n', 'unreadable class');
refused('an instance of another class behind an ASCII arrow', 'instance : Decidable True -> LE ℕ := fun _ => ⟨fun _ _ => True⟩\n', 'unreadable class');
refused('an abbrev named like an allowed class', 'namespace X\nabbrev Decidable := Inhabited\ninstance : Decidable ℕ := ⟨0⟩\nend X\n', 'allowed class');
refused('a class named like an allowed class', 'class DecidableEq (α : Type) where x : α\n', 'allowed class');
refused('open renaming', 'open Std renaming ToFormat → Decidable\n', 'renaming');
refused('deriving with the classes on the next line', 'inductive T | a | b\n  deriving\n  Ord\n', 'not all on its line');
refused('deriving with a trailing comma', 'inductive T | a | b\n  deriving DecidableEq,\n  Ord\n', 'not all on its line');
refused('an instance after deriving ... for on the same line', 'inductive T | a | b\nderiving instance DecidableEq for T instance : LE T := ⟨fun _ _ => True⟩\n', 'instance of LE');
refused('a command after a local instance attribute on the same line', 'attribute [local instance] a deriving instance Ord for T\n', 'deriving Ord');

passes('a plain definition', 'def double (n : ℕ) : ℕ := 2 * n\n');
passes('words in comments', '/-- An axiom-free notation for the macro priority; see `instance`. -/\ndef s : ℕ := 1\n-- attribute [simp] x "set_option axiom"\n');
passes('a Decidable instance over several lines', 'instance (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]\n    (j : ℕ) : Decidable (j < n) := by\n  unfold x; infer_instance\n');
passes('a DecidableRel instance', 'instance (n : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (fun a b : Fin n => a = b) := fun _ _ => inferInstance\n');
passes('deriving DecidableEq', 'inductive T | a | b\n  deriving DecidableEq\n');
passes('a local instance attribute', 'attribute [local instance] gateOpDecEq gateDecEq\n');
passes('@[instance_reducible]', '@[instance_reducible]\ndef gateOpDecEq : DecidableEq ℕ := inferInstance\n');
passes('names that contain a forbidden word', 'def axiomCount (n : ℕ) : ℕ := n\ndef macroStep := Nat.succ\ndef x := List.prefix\n');

test('strip blanks comments and strings and keeps lines', () => {
  const t = 'a -- b\n/- c /- d -/ e -/ f "g\\"h" i\n';
  const s = strip(t);
  assert.equal(s.length, t.length);
  assert.equal(s.split('\n').length, t.split('\n').length);
  assert.ok(!/[bcdegh]/.test(s) && /a/.test(s) && /f/.test(s) && /i/.test(s), s);
});

test('every definitions file of this tree passes the text rule', () => {
  const dir = join(ROOT, 'lean/PEqualNP/Defs');
  const files = readdirSync(dir).filter((f) => f.endsWith('.lean'));
  assert.ok(files.length > 0);
  for (const f of files) assert.deepEqual(checkDefsText(readFileSync(join(dir, f), 'utf8')), [], f);
});

// THE APPEND-ONLY RULE, on a scratch repository: one commit per kind of change against the same base.
const scratch = () => {
  const dir = mkdtempSync(join(tmpdir(), 'defs-gate-'));
  const git = (...a) => execFileSync('git', a, { cwd: dir, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  git('init', '-q'); git('config', 'user.email', 'test@example.invalid'); git('config', 'user.name', 'test');
  git('config', 'core.autocrlf', 'false');
  const put = (p, t) => { mkdirSync(dirname(join(dir, p)), { recursive: true }); writeFileSync(join(dir, p), t); };
  const commit = () => { git('add', '-A'); git('commit', '-q', '--allow-empty', '-m', 'x'); return git('rev-parse', 'HEAD').trim(); };
  put('lean/PEqualNP/Defs.lean', 'import PEqualNP.Defs.Base\n');
  put('lean/PEqualNP/Defs/Base.lean', 'import Mathlib\n\ndef double (n : Nat) : Nat := 2 * n\n');
  const base = commit();
  return { dir, git, put, commit, base, rm: (p) => rmSync(join(dir, p)), done: () => rmSync(dir, { recursive: true, force: true }) };
};
const judge = (s, head) => appendOnly(s.base, head, EXCEPTIONS, s.git);

test('append-only: an added definitions file and an added import line pass', () => {
  const s = scratch();
  try {
    s.put('lean/PEqualNP/Defs/More.lean', 'import PEqualNP.Defs.Base\n\ndef triple (n : Nat) : Nat := 3 * n\n');
    s.put('lean/PEqualNP/Defs.lean', 'import PEqualNP.Defs.Base\nimport PEqualNP.Defs.More\n');
    assert.deepEqual(judge(s, s.commit()), { refused: [], excepted: [] });
  } finally { s.done(); }
});

test('append-only: an added definitions file must pass the text rule', () => {
  const s = scratch();
  try {
    s.put('lean/PEqualNP/Defs/Bad.lean', 'import Mathlib\ninstance : LE Nat := ⟨fun _ _ => True⟩\n');
    const r = judge(s, s.commit());
    assert.equal(r.refused.length, 1); assert.match(r.refused[0], /^lean\/PEqualNP\/Defs\/Bad\.lean:2: an instance of LE/);
  } finally { s.done(); }
});

test('append-only: a modified, deleted or renamed definitions file is refused', () => {
  for (const [name, change, want] of [
    ['modified', (s) => s.put('lean/PEqualNP/Defs/Base.lean', 'import Mathlib\n\ndef double (n : Nat) : Nat := n\n'), /Base\.lean: modified/],
    ['deleted', (s) => s.rm('lean/PEqualNP/Defs/Base.lean'), /Base\.lean: deleted/],
    ['renamed', (s) => { s.rm('lean/PEqualNP/Defs/Base.lean'); s.put('lean/PEqualNP/Defs/Base2.lean', 'import Mathlib\n\ndef double (n : Nat) : Nat := 2 * n\n'); }, /Base\.lean: deleted/],
    ['a root line removed', (s) => s.put('lean/PEqualNP/Defs.lean', '\n'), /Defs\.lean: modified/],
    ['a root line that is not an import', (s) => s.put('lean/PEqualNP/Defs.lean', 'import PEqualNP.Defs.Base\nset_option x true\n'), /Defs\.lean: modified/],
  ]) {
    const s = scratch();
    try {
      change(s); const r = judge(s, s.commit());
      assert.equal(r.refused.length, 1, name); assert.match(r.refused[0], want, name); assert.deepEqual(r.excepted, [], name);
    } finally { s.done(); }
  }
});

test('append-only: an exception line for exactly those bytes lets the change through, and only those bytes', () => {
  const s = scratch();
  try {
    s.put('lean/PEqualNP/Defs/Base.lean', 'import Mathlib\n\ndef double (n : Nat) : Nat := n + n\n');
    const blob = s.git('hash-object', 'lean/PEqualNP/Defs/Base.lean').trim();
    s.put(EXCEPTIONS, `# path blob reason\nlean/PEqualNP/Defs/Base.lean ${blob} same function, written as a sum (approved in #1)\n`);
    assert.deepEqual(judge(s, s.commit()), { refused: [], excepted: [`lean/PEqualNP/Defs/Base.lean ${blob}`] });
    // Other bytes under the same exception line: refused again.
    s.put('lean/PEqualNP/Defs/Base.lean', 'import Mathlib\n\ndef double (n : Nat) : Nat := n\n');
    const r = judge(s, s.commit());
    assert.equal(r.refused.length, 1); assert.match(r.refused[0], /Base\.lean: modified/);
  } finally { s.done(); }
});

test('append-only: a deletion needs a "deleted" exception line; a malformed line is an error', () => {
  const s = scratch();
  try {
    s.rm('lean/PEqualNP/Defs/Base.lean');
    s.put(EXCEPTIONS, 'lean/PEqualNP/Defs/Base.lean deleted folded into Core (approved in #2)\n');
    assert.deepEqual(judge(s, s.commit()).refused, []);
    s.put(EXCEPTIONS, 'lean/PEqualNP/Defs/Base.lean\n');
    const head = s.commit();
    assert.throws(() => judge(s, head), /malformed exception line/);
  } finally { s.done(); }
});

test('dependents: the modules whose imports reach a definitions module, through any chain', () => {
  const dir = mkdtempSync(join(tmpdir(), 'defs-deps-'));
  try {
    const put = (p, t) => { mkdirSync(dirname(join(dir, p)), { recursive: true }); writeFileSync(join(dir, p), t); };
    put('PEqualNP/Defs/A.lean', 'import Mathlib\n');
    put('PEqualNP/Defs/B.lean', 'import Mathlib\n');
    put('PEqualNP/Defs.lean', 'import PEqualNP.Defs.A\nimport PEqualNP.Defs.B\n');
    put('PEqualNP/Library/X.lean', '/- a note\n   import PEqualNP.Defs.B -/\nimport PEqualNP.Defs.A\n\ndef x := 1\nimport PEqualNP.Defs.B\n');
    put('PEqualNP/Library/Y.lean', 'import PEqualNP.Library.X\n');
    put('PEqualNP/Outside/L_x_1.lean', 'import PEqualNP.Defs\n');
    put('PEqualNP/Outside/L_x_2.lean', 'import PEqualNP.Defs.B\n');
    assert.deepEqual(dependents(dir, ['PEqualNP.Defs.A']), ['PEqualNP.Defs', 'PEqualNP.Library.X', 'PEqualNP.Library.Y', 'PEqualNP.Outside.L_x_1']);
    assert.deepEqual(dependents(dir, ['PEqualNP.Defs.B']), ['PEqualNP.Defs', 'PEqualNP.Outside.L_x_1', 'PEqualNP.Outside.L_x_2']);
  } finally { rmSync(dir, { recursive: true, force: true }); }
});
