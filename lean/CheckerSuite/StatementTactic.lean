/- Checker fixture (tools/check-lean.test.mjs). Statement `(by exact 2 + 2 = 4)`, kind check:
REJECTED (statement): the recorded statement holds a tactic block, which would run code while it is
elaborated; the verifier refuses it before elaborating anything (SEC-1). -/
theorem CheckerSuite.StatementTactic : 2 + 2 = 4 := rfl
