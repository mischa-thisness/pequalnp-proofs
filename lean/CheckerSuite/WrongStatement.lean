/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 5`, kind check:
REJECTED (statement): the theorem is a proof of something else. -/
theorem CheckerSuite.WrongStatement : 2 + 2 = 4 := rfl
