/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-waste): the second child is the negation of the first, so the two can never both be
closed and the statement follows by `absurd` alone (SEC-4; the shape of six merged reductions). -/
theorem CheckerSuite.ReduceContradiction :
    (∃ n : Nat, ∀ m : Nat, n ≤ m) → (¬ ∃ n : Nat, ∀ m : Nat, n ≤ m) → ∀ n : Nat, n + 0 = n :=
  fun h hn => absurd h hn
