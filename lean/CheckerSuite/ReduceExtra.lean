/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-extra): a reduction file holds its one theorem and nothing else. -/
def CheckerSuite.ReduceExtra.helper : Nat := 1

theorem CheckerSuite.ReduceExtra :
    (∀ n : Nat, 0 + n = n) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun _ _ _ => rfl
