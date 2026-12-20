def both (a b : Bool) := a && b

theorem rule (a b : Bool) :
    (a = true ∧ b = true) → both a b = true := by
  cases a <;> cases b <;> decide
