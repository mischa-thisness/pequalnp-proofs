/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
REJECTED (reduce-extra): a definition its author names like a matcher is not one Lean wrote; only the matchers the
module's own data records as such are left out of the screen. -/
def CheckerSuite.ReduceFakeMatcher.match_1 : Nat := 1

theorem CheckerSuite.ReduceFakeMatcher :
    (∀ n : Nat, 0 + n = n) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun _ _ _ => rfl
