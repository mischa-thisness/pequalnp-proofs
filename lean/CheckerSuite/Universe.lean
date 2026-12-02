/- Checker fixture (tools/check-lean.test.mjs). Statement `∀ (α : Type) (a : α), a = a`, kind check:
REJECTED (statement): the theorem has a universe parameter the recorded statement does not have. -/
universe u

theorem CheckerSuite.Universe : ∀ (α : Type u) (a : α), a = a := fun _ _ => rfl
