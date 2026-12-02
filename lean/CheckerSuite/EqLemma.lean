/- Checker fixture (tools/check-lean.test.mjs). Statement
`∀ m n : Nat, Nat.lcm m n = m * n / Nat.gcd m n`, kind check: ACCEPTED. `rw [Nat.lcm]` makes Lean
write the equation lemma `Nat.lcm.eq_1` into this module, through no act of the author; Mathlib
holds its own copy, written in a module this file does not import. The two are the same theorem, so
the copy is left out (`sameTheorem` in lean/CheckLemma.lean). (`unfold` does not write the copy.) -/
theorem CheckerSuite.EqLemma : ∀ m n : Nat, Nat.lcm m n = m * n / Nat.gcd m n := by
  intro m n
  rw [Nat.lcm]
