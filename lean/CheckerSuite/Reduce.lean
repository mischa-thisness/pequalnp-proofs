/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
ACCEPTED with two children, printed on CHILD lines. -/
theorem CheckerSuite.Reduce :
    (∀ n : Nat, 0 + n = n) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun _ _ _ => rfl
