/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-waste): neither child is written as the other's negation, but they contradict each
other and the proof reaches the statement only through `False.elim` on them (SEC-4). -/
theorem CheckerSuite.ReduceAbsurd :
    (∃ n : Nat, ∀ m : Nat, n ≤ m) → (∀ n : Nat, ∃ m : Nat, m < n) → ∀ n : Nat, n + 0 = n :=
  fun h h2 => False.elim (Exists.elim h fun n hn => Exists.elim (h2 n) fun m hm => absurd (hn m) (Nat.not_le.mpr hm))
