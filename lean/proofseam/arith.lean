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
def wrappingAdd (bound a b : Nat) : Nat := (a + b) % (bound + 1)
def wrappingSub (bound a b : Nat) : Nat := (a + (bound + 1) - (b % (bound + 1))) % (bound + 1)
def wrappingMul (bound a b : Nat) : Nat := (a * b) % (bound + 1)
def natDist (a b : Nat) : Nat := (a - b) + (b - a)
def withinTolerance (bound a b : Nat) : Prop := natDist a b ≤ bound
def withinToleranceInt (bound : Nat) (a b : Int) : Prop := Int.natAbs (a - b) ≤ bound
def ceilDiv (n d : Nat) : Nat := if d = 0 then 0 else (n + d - 1) / d
def checkedCeilDiv (bound n d : Nat) : Option Nat := if d = 0 then none else let q := (n + d - 1) / d; if q ≤ bound then some q else none
def bpsScale : Nat := 10000
def bpsMulFloor (amount bps : Nat) : Nat := (amount * bps) / bpsScale
def bpsMulCeil (amount bps : Nat) : Nat := ceilDiv (amount * bps) bpsScale
def bpsMulRound (amount bps : Nat) : Nat := (amount * bps + bpsScale / 2) / bpsScale
def checkedBpsMulFloor (bound amount bps : Nat) : Option Nat := let q := bpsMulFloor amount bps; if q ≤ bound then some q else none
def checkedBpsMulCeil (bound amount bps : Nat) : Option Nat := let q := bpsMulCeil amount bps; if q ≤ bound then some q else none
def checkedBpsMulRound (bound amount bps : Nat) : Option Nat := let q := bpsMulRound amount bps; if q ≤ bound then some q else none
theorem wrappingAdd_le_bound (bound a b : Nat) : wrappingAdd bound a b ≤ bound := by
  unfold wrappingAdd
  have h : (a + b) % (bound + 1) < bound + 1 := Nat.mod_lt (a + b) (Nat.succ_pos bound)
  omega
theorem wrappingSub_le_bound (bound a b : Nat) : wrappingSub bound a b ≤ bound := by
  unfold wrappingSub
  have h : (a + (bound + 1) - b % (bound + 1)) % (bound + 1) < bound + 1 := Nat.mod_lt _ (Nat.succ_pos bound)
  omega
theorem wrappingMul_le_bound (bound a b : Nat) : wrappingMul bound a b ≤ bound := by
  unfold wrappingMul
  have h : (a * b) % (bound + 1) < bound + 1 := Nat.mod_lt (a * b) (Nat.succ_pos bound)
  omega
theorem withinTolerance_refl (bound a : Nat) : withinTolerance bound a a := by
  unfold withinTolerance natDist
  rw [Nat.sub_self]
  exact Nat.zero_le bound
theorem withinTolerance_symm {bound a b : Nat} (h : withinTolerance bound a b) : withinTolerance bound b a := by
  unfold withinTolerance natDist at *; omega
theorem withinTolerance_zero_iff {a b : Nat} : withinTolerance 0 a b ↔ a = b := by
  unfold withinTolerance natDist; omega
theorem withinTolerance_trans {b1 b2 a x c : Nat} (h1 : withinTolerance b1 a x) (h2 : withinTolerance b2 x c) : withinTolerance (b1 + b2) a c := by
  unfold withinTolerance natDist at *; omega
theorem withinToleranceInt_refl (bound : Nat) (a : Int) : withinToleranceInt bound a a := by
  unfold withinToleranceInt; omega
theorem withinToleranceInt_symm {bound : Nat} {a b : Int} (h : withinToleranceInt bound a b) : withinToleranceInt bound b a := by
  unfold withinToleranceInt at *; omega
theorem withinToleranceInt_zero_iff {a b : Int} : withinToleranceInt 0 a b ↔ a = b := by
  unfold withinToleranceInt; omega
theorem ceilDiv_within_one_of_floor (n d : Nat) (hd : d ≠ 0) : withinTolerance 1 (n / d) (ceilDiv n d) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have h1 : n / d ≤ (n + d - 1) / d := Nat.div_le_div_right (by omega)
  have h2 : (n + d - 1) / d ≤ (n + d) / d := Nat.div_le_div_right (by omega)
  have h3 : (n + d) / d = n / d + 1 := Nat.add_div_right n hd_pos
  unfold withinTolerance natDist ceilDiv
  simp [hd]
  omega
theorem bpsMulFloor_within_one_of_ceil (amount bps : Nat) : withinTolerance 1 (bpsMulFloor amount bps) (bpsMulCeil amount bps) :=
  ceilDiv_within_one_of_floor (amount * bps) bpsScale (by decide)
theorem bpsMulFloor_within_one_of_round (amount bps : Nat) : withinTolerance 1 (bpsMulFloor amount bps) (bpsMulRound amount bps) := by
  have h1 : (amount * bps) / bpsScale ≤ (amount * bps + bpsScale / 2) / bpsScale := Nat.div_le_div_right (by omega)
  have h2 : (amount * bps + bpsScale / 2) / bpsScale ≤ (amount * bps + bpsScale) / bpsScale := Nat.div_le_div_right (by unfold bpsScale; omega)
  have h3 : (amount * bps + bpsScale) / bpsScale = (amount * bps) / bpsScale + 1 := Nat.add_div_right (amount * bps) (by decide)
  unfold withinTolerance natDist bpsMulFloor bpsMulRound
  omega
theorem bpsMulRound_within_one_of_ceil (amount bps : Nat) : withinTolerance 1 (bpsMulRound amount bps) (bpsMulCeil amount bps) := by
  have h1 : (amount * bps + bpsScale / 2) / bpsScale ≤ (amount * bps + bpsScale - 1) / bpsScale := Nat.div_le_div_right (by unfold bpsScale; omega)
  have h2 : (amount * bps) / bpsScale ≤ (amount * bps + bpsScale / 2) / bpsScale := Nat.div_le_div_right (by omega)
  have h3 : (amount * bps + bpsScale - 1) / bpsScale ≤ (amount * bps + bpsScale) / bpsScale := Nat.div_le_div_right (by unfold bpsScale; omega)
  have h4 : (amount * bps + bpsScale) / bpsScale = (amount * bps) / bpsScale + 1 := Nat.add_div_right (amount * bps) (by decide)
  unfold withinTolerance natDist bpsMulRound bpsMulCeil ceilDiv
  simp [bpsScale] at h1 h2 h3 h4 ⊢
  omega
theorem saturatingAdd_diverges_from_nat {bound a b : Nat} (h : bound < a + b) : saturatingAdd bound a b ≠ a + b := by
  unfold saturatingAdd; omega
theorem saturatingMul_diverges_from_nat {bound a b : Nat} (h : bound < a * b) : saturatingMul bound a b ≠ a * b := by
  unfold saturatingMul; omega
end Proofseam.Arith
