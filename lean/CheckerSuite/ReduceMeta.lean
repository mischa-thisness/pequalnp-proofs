/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-child): the first child rests on `Lean.Syntax`, of Lean's meta namespaces. -/
theorem CheckerSuite.ReduceMeta :
    (∀ s : Lean.Syntax, s = s) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun _ _ _ => rfl
