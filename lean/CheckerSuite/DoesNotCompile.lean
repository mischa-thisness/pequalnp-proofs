/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 4`, kind check:
REJECTED (does-not-compile). Deliberately broken, so it is not imported by lean/CheckerSuite.lean. -/
theorem CheckerSuite.DoesNotCompile : 2 + 2 = 4 := 7
