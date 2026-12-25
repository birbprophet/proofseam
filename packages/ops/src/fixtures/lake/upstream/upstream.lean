import upstream.base

theorem Upstream.twice_mono (m n : Nat) (h : m ≤ n) :
    Upstream.twice m ≤ Upstream.twice n := by
  rw [Upstream.twice_eq, Upstream.twice_eq]
  omega
