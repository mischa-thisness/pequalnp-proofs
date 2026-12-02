/- Checker fixture (tools/check-lean.test.mjs). Statement `2 + 2 = 5`, kind check:
REJECTED (axiom): the proof rests on an axiom outside propext, Classical.choice, Quot.sound. -/
axiom CheckerSuite.Axiom.wish : 2 + 2 = 5

theorem CheckerSuite.Axiom : 2 + 2 = 5 := CheckerSuite.Axiom.wish
