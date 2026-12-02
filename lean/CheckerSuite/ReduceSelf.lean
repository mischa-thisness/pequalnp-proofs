/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-child): the first child is the recorded statement itself. -/
theorem CheckerSuite.ReduceSelf :
    (∀ n : Nat, n + 0 = n) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun h _ => h
