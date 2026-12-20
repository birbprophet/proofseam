namespace Proofseam.Arith
def maxUint (bits : Nat) : Nat := 2 ^ bits - 1
def maxU16 : Nat := maxUint 16
def maxU32 : Nat := maxUint 32
def maxU64 : Nat := maxUint 64
def maxU128 : Nat := maxUint 128
def minInt (bits : Nat) : Int := -((2 ^ (bits - 1) : Nat) : Int)
def maxInt (bits : Nat) : Int := ((2 ^ (bits - 1) - 1 : Nat) : Int)
def checkedAdd (bound a b : Nat) : Option Nat := if a + b ≤ bound then some (a + b) else none
def checkedSub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def checkedMul (bound a b : Nat) : Option Nat := if a * b ≤ bound then some (a * b) else none
def checkedDiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)
def saturatingAdd (bound a b : Nat) : Nat := min (a + b) bound
def saturatingSub (a b : Nat) : Nat := a - b
def saturatingMul (bound a b : Nat) : Nat := min (a * b) bound
def checkedAddInt (lo hi a b : Int) : Option Int := if lo ≤ a + b ∧ a + b ≤ hi then some (a + b) else none
def saturatingAddInt (lo hi a b : Int) : Int := if a + b < lo then lo else if hi < a + b then hi else a + b
theorem checkedAdd_spec {bound a b r : Nat} : checkedAdd bound a b = some r ↔ a + b ≤ bound ∧ r = a + b := by
  unfold checkedAdd; split <;> first | simp [eq_comm, *] | (simp; omega)
theorem checkedSub_spec {a b r : Nat} : checkedSub a b = some r ↔ b ≤ a ∧ r + b = a := by
  unfold checkedSub; split <;> simp <;> omega
theorem checkedMul_spec {bound a b r : Nat} : checkedMul bound a b = some r ↔ a * b ≤ bound ∧ r = a * b := by
  unfold checkedMul; split <;> first | simp [eq_comm, *] | (simp; omega)
theorem checkedDiv_spec {a b q : Nat} : checkedDiv a b = some q ↔ b ≠ 0 ∧ q = a / b := by
  unfold checkedDiv; split <;> simp_all [eq_comm]
theorem saturatingAdd_le_bound (bound a b : Nat) : saturatingAdd bound a b ≤ bound := by unfold saturatingAdd; omega
theorem saturatingAdd_eq_checkedAdd {bound a b r : Nat} (h : checkedAdd bound a b = some r) : saturatingAdd bound a b = r := by
  have ⟨hle, hr⟩ := checkedAdd_spec.mp h; unfold saturatingAdd; omega
theorem saturatingMul_le_bound (bound a b : Nat) : saturatingMul bound a b ≤ bound := Nat.min_le_right (a * b) bound
theorem checkedAddInt_spec {lo hi a b r : Int} : checkedAddInt lo hi a b = some r ↔ lo ≤ a + b ∧ a + b ≤ hi ∧ r = a + b := by
  unfold checkedAddInt; split <;> first | (simp [eq_comm, *]; done) | (simp; omega)
theorem saturatingAddInt_bounds {lo hi : Int} (h : lo ≤ hi) (a b : Int) : lo ≤ saturatingAddInt lo hi a b ∧ saturatingAddInt lo hi a b ≤ hi := by
  unfold saturatingAddInt; split <;> first | omega | (split <;> omega)
end Proofseam.Arith
