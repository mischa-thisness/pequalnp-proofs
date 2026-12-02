/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-shape): five children, and a reduction has 2 to 4. -/
theorem CheckerSuite.ReduceFive :
    (∀ n : Nat, 0 + n = n) → (∀ a b : Nat, a + b = b + a) → (∀ a b : Nat, a * b = b * a) →
    (∀ n : Nat, n * 1 = n) → (∀ n : Nat, 1 * n = n) → ∀ n : Nat, n + 0 = n :=
  fun _ _ _ _ _ _ => rfl
