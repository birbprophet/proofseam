def Fixture.scale (n : Nat) : Nat := 4 * n

theorem Fixture.scale_exact (n : Nat) : Fixture.scale n = 4 * n := rfl

theorem Fixture.scale_mono (m n : Nat) (h : m ≤ n) :
    Fixture.scale m ≤ Fixture.scale n := by
  unfold Fixture.scale
  omega
