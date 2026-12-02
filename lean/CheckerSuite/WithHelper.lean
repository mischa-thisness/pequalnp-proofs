/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 4`, kind check: ACCEPTED, and
the MANIFEST lists the helper module among what the theorem rests on. -/
import CheckerSuite.Helper

theorem CheckerSuite.WithHelper : 2 + 2 = 4 := CheckerSuite.Helper.two_add_two
