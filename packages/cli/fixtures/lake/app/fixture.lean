import upstream
import fixture.model
import fixture.patterns

theorem Fixture.scale_twice (n : Nat) :
    Fixture.scale n = Upstream.twice (Upstream.twice n) := by
  rw [Fixture.scale_exact, Upstream.twice_eq, Upstream.twice_eq]
  omega

theorem Fixture.twice_bound (m n : Nat) (h : m ≤ n) :
    Upstream.twice m ≤ Upstream.twice n :=
  Upstream.twice_mono m n h

theorem Fixture.rank_twice (ticket : Nat) (urgent : Bool) :
    Upstream.twice (Fixture.rank (.queued ticket urgent)) = 2 * ticket + 2 := by
  rw [Upstream.twice_eq, Fixture.rank_queued]
  omega
