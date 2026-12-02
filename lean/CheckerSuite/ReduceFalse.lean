/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-waste): the first child is decidably false, so it can never be closed. -/
theorem CheckerSuite.ReduceFalse :
    (1 = 2) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun _ _ _ => rfl
