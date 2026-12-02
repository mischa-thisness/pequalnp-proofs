/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 4`, kind check:
REJECTED (axiom): `native_decide` trusts the compiler through `Lean.ofReduceBool`. -/
theorem CheckerSuite.NativeDecide : 2 + 2 = 4 := by native_decide
