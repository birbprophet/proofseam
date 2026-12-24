def Upstream.twice (n : Nat) : Nat := n + n

theorem Upstream.twice_eq (n : Nat) : Upstream.twice n = 2 * n := by
  unfold Upstream.twice
  omega
