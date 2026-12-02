/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 4`, kind check:
REJECTED (redeclares): `Nat.lor_comm` is a Mathlib theorem; this file declares a theorem of that name
with a different type, which is not the allowed duplicate. -/
theorem Nat.lor_comm (n m : Nat) : n ||| m = n ||| m := rfl

theorem CheckerSuite.RedeclaresTheorem : 2 + 2 = 4 := rfl
