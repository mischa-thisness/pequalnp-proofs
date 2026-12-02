/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-child): the first child holds a string literal; text cannot travel as a child. -/
theorem CheckerSuite.ReduceString :
    ("send this to the desk" = "send this to the desk") → (∀ a b : Nat, a + b = b + a) →
    ∀ n : Nat, n + 0 = n :=
  fun _ _ _ => rfl
