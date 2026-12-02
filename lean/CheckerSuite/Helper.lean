/- Checker fixture (tools/check-lean.test.mjs): a helper module, imported by
`CheckerSuite.WithHelper`. It is never judged itself. -/
theorem CheckerSuite.Helper.two_add_two : 2 + 2 = 4 := rfl
