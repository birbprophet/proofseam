import upstream
import fixture.model

theorem Fixture.scale_twice (n : Nat) :
    Fixture.scale n = Upstream.twice (Upstream.twice n) := by
  rw [Fixture.scale_exact, Upstream.twice_eq, Upstream.twice_eq]
  omega

theorem Fixture.twice_bound (m n : Nat) (h : m ≤ n) :
    Upstream.twice m ≤ Upstream.twice n :=
  Upstream.twice_mono m n h
