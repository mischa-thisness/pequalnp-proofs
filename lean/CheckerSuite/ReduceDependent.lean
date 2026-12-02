/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-shape): the second child speaks of the proof of the first, so the first binder is
dependent, not a plain arrow. -/
theorem CheckerSuite.ReduceDependent :
    ∀ (h : ∀ n : Nat, 0 + n = n), h = h → ∀ n : Nat, n + 0 = n :=
  fun _ _ _ => rfl
