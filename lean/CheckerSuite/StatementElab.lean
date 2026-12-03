/- Checker fixture (tools/check-lean.test.mjs). Statement `by_elab pure (Lean.mkConst ``True)`, kind check:
REJECTED (statement): `by_elab` runs its code in the verifier while the statement is elaborated; the
verifier refuses it before elaborating anything (SEC-1). -/
theorem CheckerSuite.StatementElab : True := trivial
