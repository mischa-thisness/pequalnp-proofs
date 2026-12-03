/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
ACCEPTED. `fun ⟨h, _⟩ => ...` makes Lean write a matcher, `CheckerSuite.ReduceAnonymous.match_1`, into this
module through no act of the author; the checker leaves it out of the reduce-extra screen (`generatedFor` in
lean/CheckLemma.lean), as it does every matcher Lean writes for the theorem. -/
theorem CheckerSuite.ReduceAnonymous :
    (∀ n : Nat, 0 + n = n) ∧ (∀ n : Nat, n * 1 = n) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun ⟨_, _⟩ _ _ => rfl
