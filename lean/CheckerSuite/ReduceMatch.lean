/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ n : Nat, n + 0 = n`, kind reduce:
ACCEPTED. The `match` makes Lean write a matcher, `CheckerSuite.ReduceMatch.match_1`, into this module; the checker
leaves it out of the reduce-extra screen (`generatedFor` in lean/CheckLemma.lean). -/
theorem CheckerSuite.ReduceMatch :
    (∀ n : Nat, 0 + n = n) → (∀ a b : Nat, a + b = b + a) → ∀ n : Nat, n + 0 = n :=
  fun _ _ n =>
    match n with
    | 0 => rfl
    | _ + 1 => rfl
