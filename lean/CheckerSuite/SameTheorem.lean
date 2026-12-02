/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ a b c : Nat, a / b / c = a / c / b`,
kind check: ACCEPTED. The file does not import Mathlib and declares its own copy of Mathlib's
`Nat.div_right_comm`, with the same universe parameters and the same type: the one redeclaration
the verifier allows (`sameTheorem` in lean/CheckLemma.lean). The copy is left out of the replay and
the name stays Mathlib's. -/
theorem Nat.div_right_comm (a b c : Nat) : a / b / c = a / c / b := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem CheckerSuite.SameTheorem : ∀ a b c : Nat, a / b / c = a / c / b := Nat.div_right_comm
