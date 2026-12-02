/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 4`, kind check:
REJECTED (redeclares): the file does not import Mathlib and defines `Set`, a name Mathlib declares.
Only a second copy of a theorem with the same type is allowed (see `CheckerSuite.SameTheorem`). -/
universe u

def Set (α : Type u) : Type u := α → Prop

theorem CheckerSuite.Redeclares : 2 + 2 = 4 := rfl
