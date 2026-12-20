def both (a b : Bool) := a && b

theorem rule (a b : Bool) :
    both a b = true ↔ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide
