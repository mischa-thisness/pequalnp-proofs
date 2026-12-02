/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-shape): one child, and a reduction has 2 to 4. -/
theorem CheckerSuite.ReduceOne : (∀ n : Nat, 0 + n = n) → ∀ n : Nat, n + 0 = n :=
  fun _ _ => rfl
