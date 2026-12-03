// node --test .github/scripts/defs-gate.test.mjs
// The text rule of defs-gate.mjs for a new definitions file: one fixture per way a file could change what other text
// means (an instance, a priority, notation, an attribute, an option, an axiom, code run at compile time), the honest
// shapes the definitions root already uses, and every definitions file of this tree, which must pass as it is.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { checkDefsText, strip } from './defs-gate.mjs';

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

passes('a plain definition', 'def double (n : ℕ) : ℕ := 2 * n\n');
passes('words in comments and strings', '/-- An axiom-free notation for the macro priority; see `instance`. -/\ndef s : String := "set_option axiom"\n-- attribute [simp] x\n');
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
