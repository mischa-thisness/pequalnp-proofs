/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n < 0 → n = 5`, kind reduce:
ACCEPTED with two children. The proof ends in `absurd`, but its contradiction is with the statement's
own hypothesis `n < 0`, not among the children: that is mathematical work (SEC-4 must not refuse it). -/
theorem CheckerSuite.ReduceHypothesisAbsurd :
    (∀ n : Nat, 0 ≤ n) → (∀ a b : Nat, a ≤ b → ¬ b < a) → ∀ n : Nat, n < 0 → n = 5 :=
  fun h1 h2 n hn => absurd hn (h2 0 n (h1 n))
