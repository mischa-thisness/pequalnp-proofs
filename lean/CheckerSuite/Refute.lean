/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 5`, kind refute: ACCEPTED
(the theorem proves the negation of the recorded statement). -/
theorem CheckerSuite.Refute : ¬ (2 + 2 = 5) := by decide
