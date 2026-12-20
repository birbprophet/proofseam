import proofseam.sdf

namespace Proofseam.Sdf

private theorem isqrt_int_sandwich (n : Nat) :
    (isqrt n : Int) * (isqrt n : Int) ≤ (n : Int) ∧
    (n : Int) < ((isqrt n : Int) + 1) * ((isqrt n : Int) + 1) := by
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using
    And.intro (Int.ofNat_le.mpr (isqrt_sq_le n)) (Int.ofNat_lt.mpr (lt_succ_isqrt_sq n))

theorem sdSphere_le_zero_iff (p : Vec3) (r : Nat) :
    sdSphere p r ≤ 0 ↔ normSq p < (r + 1) * (r + 1) :=
  sdSphere_inside_iff p r

theorem sdSphereSq_le_zero_iff (p : Vec3) (r : Nat) :
    sdSphereSq p r ≤ 0 ↔ normSq p ≤ r * r :=
  sdSphereSq_inside_iff p r

theorem sdSphere_lt_zero_iff (p : Vec3) (r : Nat) :
    sdSphere p r < 0 ↔ sdSphereSq p r < 0 := by
  have h : r ≤ isqrt (normSq p) ↔ r * r ≤ normSq p :=
    ⟨fun hr => Nat.le_trans (Nat.mul_le_mul hr hr) (isqrt_sq_le _), le_isqrt_of_sq_le⟩
  unfold sdSphere sdSphereSq
  omega

theorem sdSphere_gt_zero_iff (p : Vec3) (r : Nat) :
    sdSphere p r > 0 ↔ (r + 1) * (r + 1) ≤ normSq p := by
  have h := sdSphere_le_zero_iff p r
  omega

theorem sdSphere_classification_divergence_iff (p : Vec3) (r : Nat) :
    (sdSphere p r ≤ 0 ∧ 0 < sdSphereSq p r) ↔
    (r * r < normSq p ∧ normSq p < (r + 1) * (r + 1)) := by
  rw [sdSphere_le_zero_iff, ← Int.not_le, sdSphereSq_le_zero_iff, Nat.not_le, and_comm]

private theorem isqrt_two : isqrt 2 = 1 := by
  have hlo : 1 ≤ isqrt 2 := le_isqrt_of_sq_le (by decide)
  have hhi : isqrt 2 < 2 :=
    Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt (isqrt_sq_le 2) (by decide))
  omega

theorem sdSphere_110_r1_divergence :
    sdSphere ⟨1, 1, 0⟩ 1 = 0 ∧ sdSphereSq ⟨1, 1, 0⟩ 1 = 1 := by
  change (isqrt 2 : Int) - 1 = 0 ∧ _
  rw [isqrt_two]
  decide

theorem sdSphere_euclid_sandwich (p : Vec3) (r : Nat) :
    let d := sdSphere p r
    (d + r) * (d + r) ≤ (normSq p : Int) ∧
    (normSq p : Int) < (d + r + 1) * (d + r + 1) := by
  simp only [sdSphere, Int.sub_add_cancel]
  exact isqrt_int_sandwich (normSq p)

theorem sdSphere_exact_on_perfect_square (p : Vec3) (r m : Nat) (hm : normSq p = m * m) :
    sdSphere p r = (m : Int) - (r : Int) ∧ (sdSphere p r ≤ 0 ↔ sdSphereSq p r ≤ 0) := by
  have hroot : isqrt (normSq p) = m := by
    rw [hm]
    exact Nat.le_antisymm (Nat.mul_self_le_mul_self_iff.mp (isqrt_sq_le _))
      (le_isqrt_of_sq_le (Nat.le_refl _))
  rw [sdSphereSq_le_zero_iff, sdSphere, hroot, hm, Nat.mul_self_le_mul_self_iff]
  omega

def boxOutsideNormSq (p b : Vec3) : Nat :=
  let ox := (max (absInt p.x - b.x) 0).toNat
  let oy := (max (absInt p.y - b.y) 0).toNat
  let oz := (max (absInt p.z - b.z) 0).toNat
  ox * ox + oy * oy + oz * oz

theorem sdBox_outside_sandwich (p b : Vec3) (h : 0 < boxOutsideNormSq p b) :
    sdBox p b * sdBox p b ≤ (boxOutsideNormSq p b : Int) ∧
    (boxOutsideNormSq p b : Int) < (sdBox p b + 1) * (sdBox p b + 1) := by
  have inside : min (max (absInt p.x - b.x) (max (absInt p.y - b.y) (absInt p.z - b.z))) 0 = 0 := by
    apply Int.min_eq_right
    apply Decidable.byContradiction
    intro hneg
    have hx : (max (absInt p.x - b.x) 0).toNat = 0 := by omega
    have hy : (max (absInt p.y - b.y) 0).toNat = 0 := by omega
    have hz : (max (absInt p.z - b.z) 0).toNat = 0 := by omega
    simp [boxOutsideNormSq, hx, hy, hz] at h
  simp only [sdBox, inside, Int.add_zero]
  exact isqrt_int_sandwich (boxOutsideNormSq p b)

theorem sdBox_corner_divergence :
    sdBox ⟨2, 2, 0⟩ ⟨1, 1, 1⟩ = 1 ∧ boxOutsideNormSq ⟨2, 2, 0⟩ ⟨1, 1, 1⟩ = 2 := by
  change (isqrt 2 : Int) + 0 = 1 ∧ _
  rw [isqrt_two]
  decide

def Vec3.scale (k : Int) (v : Vec3) : Vec3 := ⟨k * v.x, k * v.y, k * v.z⟩

theorem sdPlane_scale (p n : Vec3) (d k : Int) :
    sdPlane p (Vec3.scale k n) (k * d) = k * sdPlane p n d := by
  simp only [sdPlane, Vec3.scale, Int.mul_add, Int.mul_left_comm]

theorem sdPlane_nonunit_divergence :
    sdPlane ⟨1, 0, 0⟩ ⟨2, 0, 0⟩ 0 = 2 ∧ sdPlane ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ 0 = 1 := by decide

theorem sdPlane_zero_normal (p : Vec3) (d : Int) : sdPlane p ⟨0, 0, 0⟩ d = d := by
  simp [sdPlane]

theorem sdPlane_unit_axis_exact (p : Vec3) (d : Int) :
    (normSq ⟨1, 0, 0⟩ = 1 ∧ sdPlane p ⟨1, 0, 0⟩ d = p.x + d) ∧
    (normSq ⟨-1, 0, 0⟩ = 1 ∧ sdPlane p ⟨-1, 0, 0⟩ d = -p.x + d) ∧
    (normSq ⟨0, 1, 0⟩ = 1 ∧ sdPlane p ⟨0, 1, 0⟩ d = p.y + d) ∧
    (normSq ⟨0, -1, 0⟩ = 1 ∧ sdPlane p ⟨0, -1, 0⟩ d = -p.y + d) ∧
    (normSq ⟨0, 0, 1⟩ = 1 ∧ sdPlane p ⟨0, 0, 1⟩ d = p.z + d) ∧
    (normSq ⟨0, 0, -1⟩ = 1 ∧ sdPlane p ⟨0, 0, -1⟩ d = -p.z + d) := by
  simp [normSq, sdPlane]

private theorem scaled_ediv_bounds (n d : Int) (hd : 0 < d) :
    n - (d - 1) ≤ d * (n / d) ∧ d * (n / d) ≤ n := by
  have hdiv := Int.emod_add_mul_ediv n d
  have hlo := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hhi := Int.emod_lt_of_pos n hd
  omega

theorem opSmoothUnionApprox_scaled_error_bounds (a b k : Int) (hk : 0 < k) :
    let h := max (k - absInt (a - b)) 0
    h * h - (4 * k - 1) ≤ 4 * k * (opUnion a b - opSmoothUnionApprox a b k) ∧
    4 * k * (opUnion a b - opSmoothUnionApprox a b k) ≤ h * h := by
  intro h
  rw [opSmoothUnionApprox, ite_eq_right (Int.not_le_of_gt hk), Int.sub_sub_self]
  exact scaled_ediv_bounds (h * h) (4 * k) (by omega)

theorem opSmoothUnionApprox_exact_when_dvd (a b k : Int) (hk : 0 < k)
    (hd : (4 * k) ∣ (max (k - absInt (a - b)) 0 * max (k - absInt (a - b)) 0)) :
    4 * k * (opUnion a b - opSmoothUnionApprox a b k) =
      max (k - absInt (a - b)) 0 * max (k - absInt (a - b)) 0 := by
  rw [opSmoothUnionApprox, ite_eq_right (Int.not_le_of_gt hk), Int.sub_sub_self]
  exact Int.mul_ediv_cancel_of_dvd hd

theorem opSmoothUnionApprox_rounding_divergence :
    opSmoothUnionApprox 0 0 1 = 0 ∧ opUnion 0 0 = 0 := by decide

theorem checkedSdSphere_u64_square_overflow :
    checkedSdSphere ⟨4294967296, 0, 0⟩ 1 = none := by decide

theorem checkedSdSphere_u64_sum_overflow :
    checkedSdSphere ⟨4294967295, 92682, 0⟩ 1 = none := by decide

theorem checkedSdPlane_i64_mul_overflow :
    checkedSdPlane ⟨-9223372036854775808, 0, 0⟩ ⟨-1, 0, 0⟩ 0 = none := by decide

theorem checkedSdPlane_i64_add_overflow :
    checkedSdPlane ⟨9223372036854775807, 0, 0⟩ ⟨1, 0, 0⟩ 1 = none := by decide

theorem checkedOpSubtract_i64_neg_overflow :
    checkedOpSubtract 0 (-9223372036854775808) = none := by decide

end Proofseam.Sdf
