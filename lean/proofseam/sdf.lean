namespace Proofseam.Sdf

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Vec3.neg (p : Vec3) : Vec3 := ⟨-p.x, -p.y, -p.z⟩
def Vec3.add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def absInt (x : Int) : Int := if x < 0 then -x else x
def translate (p offset : Vec3) : Vec3 := ⟨p.x - offset.x, p.y - offset.y, p.z - offset.z⟩
def isqrt (n : Nat) : Nat := Nat.sqrt n
def normSq (p : Vec3) : Nat :=
  p.x.natAbs * p.x.natAbs + p.y.natAbs * p.y.natAbs + p.z.natAbs * p.z.natAbs
def sdSphereSq (p : Vec3) (radius : Nat) : Int :=
  (normSq p : Int) - ((radius * radius : Nat) : Int)
def sdSphere (p : Vec3) (radius : Nat) : Int :=
  (isqrt (normSq p) : Int) - (radius : Int)
def sdBox (p b : Vec3) : Int :=
  let qx := absInt p.x - b.x
  let qy := absInt p.y - b.y
  let qz := absInt p.z - b.z
  let ox := (max qx 0).toNat
  let oy := (max qy 0).toNat
  let oz := (max qz 0).toNat
  (isqrt (ox * ox + oy * oy + oz * oz) : Int) + min (max qx (max qy qz)) 0
def sdPlane (p normal : Vec3) (offset : Int) : Int :=
  p.x * normal.x + p.y * normal.y + p.z * normal.z + offset
def opUnion (a b : Int) : Int := min a b
def opIntersect (a b : Int) : Int := max a b
def opSubtract (a b : Int) : Int := opIntersect a (-b)
def opSmoothUnionApprox (a b k : Int) : Int :=
  if k ≤ 0 then opUnion a b
  else opUnion a b - (max (k - absInt (a - b)) 0 * max (k - absInt (a - b)) 0) / (4 * k)

theorem absInt_neg (x : Int) : absInt (-x) = absInt x := by unfold absInt; omega
theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by unfold absInt; omega
theorem absInt_sub_comm (a b : Int) : absInt (a - b) = absInt (b - a) := by unfold absInt; omega
theorem normSq_neg (p : Vec3) : normSq (Vec3.neg p) = normSq p := by unfold normSq Vec3.neg; simp
theorem sdSphereSq_symm (p : Vec3) (r : Nat) : sdSphereSq (Vec3.neg p) r = sdSphereSq p r := by
  unfold sdSphereSq; rw [normSq_neg]
theorem sdSphere_symm (p : Vec3) (r : Nat) : sdSphere (Vec3.neg p) r = sdSphere p r := by
  unfold sdSphere; rw [normSq_neg]
theorem sdBox_symm (p b : Vec3) : sdBox (Vec3.neg p) b = sdBox p b := by
  unfold sdBox Vec3.neg; simp [absInt_neg]

theorem opUnion_comm (a b : Int) : opUnion a b = opUnion b a := by unfold opUnion; omega
theorem opUnion_assoc (a b c : Int) : opUnion (opUnion a b) c = opUnion a (opUnion b c) := by
  exact Int.min_assoc a b c
theorem opUnion_le_left (a b : Int) : opUnion a b ≤ a := by unfold opUnion; omega
theorem opUnion_le_right (a b : Int) : opUnion a b ≤ b := by unfold opUnion; omega
theorem opUnion_le_iff (a b c : Int) : opUnion a b ≤ c ↔ a ≤ c ∨ b ≤ c := by unfold opUnion; omega
theorem opIntersect_comm (a b : Int) : opIntersect a b = opIntersect b a := by
  unfold opIntersect; omega
theorem opIntersect_ge_left (a b : Int) : a ≤ opIntersect a b := by unfold opIntersect; omega
theorem opIntersect_ge_right (a b : Int) : b ≤ opIntersect a b := by unfold opIntersect; omega
theorem opIntersect_le_iff (a b c : Int) : opIntersect a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold opIntersect; omega
theorem opSubtract_ge_left (a b : Int) : a ≤ opSubtract a b := by
  unfold opSubtract opIntersect; omega
theorem opSubtract_ge_neg_right (a b : Int) : -b ≤ opSubtract a b := by
  unfold opSubtract opIntersect; omega

theorem opSmoothUnionApprox_comm (a b k : Int) :
    opSmoothUnionApprox a b k = opSmoothUnionApprox b a k := by
  unfold opSmoothUnionApprox; rw [opUnion_comm a b, absInt_sub_comm a b]

theorem opSmoothUnionApprox_le_union (a b k : Int) :
    opSmoothUnionApprox a b k ≤ opUnion a b := by
  unfold opSmoothUnionApprox
  split
  · omega
  · have hnn : 0 ≤ max (k - absInt (a - b)) 0 := by omega
    have hq : 0 ≤ (max (k - absInt (a - b)) 0 * max (k - absInt (a - b)) 0) / (4 * k) :=
      Int.ediv_nonneg (Int.mul_nonneg hnn hnn) (by omega)
    omega

theorem opSmoothUnionApprox_ge_bound (a b k : Int) (hk : 0 ≤ k) :
    opUnion a b - k / 4 ≤ opSmoothUnionApprox a b k := by
  unfold opSmoothUnionApprox
  split
  · omega
  · have hkpos : 0 < k := by omega
    have habs : 0 ≤ absInt (a - b) := absInt_nonneg (a - b)
    have hle : max (k - absInt (a - b)) 0 ≤ k := by omega
    have hnn : 0 ≤ max (k - absInt (a - b)) 0 := by omega
    have hsq : max (k - absInt (a - b)) 0 * max (k - absInt (a - b)) 0 ≤ k * k :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right hle hnn) (Int.mul_le_mul_of_nonneg_left hle hk)
    have hlt1 : k * k < 4 * (k / 4 + 1) * k := Int.mul_lt_mul_of_pos_right (by omega) hkpos
    have hlt2 : 4 * (k / 4 + 1) * k = (k / 4 + 1) * (4 * k) := by
      rw [Int.mul_comm 4 (k / 4 + 1), Int.mul_assoc, Int.mul_comm 4 k]
    have hq : (max (k - absInt (a - b)) 0 * max (k - absInt (a - b)) 0) / (4 * k) < k / 4 + 1 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega

theorem translate_zero (p : Vec3) : translate p ⟨0, 0, 0⟩ = p := by cases p; simp [translate]
theorem translate_add_cancel (p t : Vec3) : translate (Vec3.add p t) t = p := by
  cases p; cases t; simp [translate, Vec3.add]
theorem sdPlane_translate (p n t : Vec3) (d : Int) :
    sdPlane (translate p t) n d = sdPlane p n d - (t.x * n.x + t.y * n.y + t.z * n.z) := by
  unfold sdPlane translate; simp only [Int.sub_mul]; omega

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n := Nat.sqrt_le n
theorem lt_succ_isqrt_sq (n : Nat) : n < (isqrt n + 1) * (isqrt n + 1) := Nat.lt_succ_sqrt n
theorem le_isqrt_of_sq_le {m n : Nat} (h : m * m ≤ n) : m ≤ isqrt n := by
  unfold isqrt
  refine Decidable.byContradiction fun hgt => ?_
  have hsq : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  omega
theorem isqrt_mono {a b : Nat} (h : a ≤ b) : isqrt a ≤ isqrt b :=
  le_isqrt_of_sq_le (Nat.le_trans (Nat.sqrt_le a) h)

theorem sdSphereSq_inside_iff (p : Vec3) (r : Nat) :
    sdSphereSq p r ≤ 0 ↔ normSq p ≤ r * r := by unfold sdSphereSq; omega

theorem sdSphere_inside_iff (p : Vec3) (r : Nat) :
    sdSphere p r ≤ 0 ↔ normSq p < (r + 1) * (r + 1) := by
  unfold sdSphere isqrt
  constructor
  · intro h
    have hle : Nat.sqrt (normSq p) ≤ r := by omega
    have hlt : normSq p < (Nat.sqrt (normSq p) + 1) * (Nat.sqrt (normSq p) + 1) :=
      Nat.lt_succ_sqrt (normSq p)
    have hmono : (Nat.sqrt (normSq p) + 1) * (Nat.sqrt (normSq p) + 1) ≤ (r + 1) * (r + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hle 1) (Nat.add_le_add_right hle 1)
    omega
  · intro h
    by_cases hle : Nat.sqrt (normSq p) ≤ r
    · omega
    · have hsq : (r + 1) * (r + 1) ≤ Nat.sqrt (normSq p) * Nat.sqrt (normSq p) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hle2 := Nat.sqrt_le (normSq p)
      omega

theorem sdBox_inside_iff (p b : Vec3) :
    sdBox p b ≤ 0 ↔ absInt p.x ≤ b.x ∧ absInt p.y ≤ b.y ∧ absInt p.z ≤ b.z := by
  unfold sdBox isqrt; dsimp only
  constructor
  · intro h
    refine Decidable.byContradiction fun hnot => ?_
    have hpos :
        0 < (max (absInt p.x - b.x) 0).toNat * (max (absInt p.x - b.x) 0).toNat +
            (max (absInt p.y - b.y) 0).toNat * (max (absInt p.y - b.y) 0).toNat +
            (max (absInt p.z - b.z) 0).toNat * (max (absInt p.z - b.z) 0).toNat := by
      have hor : absInt p.x > b.x ∨ absInt p.y > b.y ∨ absInt p.z > b.z := by omega
      rcases hor with hx | hy | hz
      · have h1 : 1 ≤ (max (absInt p.x - b.x) 0).toNat := by omega
        have h2 : 1 ≤ (max (absInt p.x - b.x) 0).toNat * (max (absInt p.x - b.x) 0).toNat :=
          Nat.mul_le_mul h1 h1
        omega
      · have h1 : 1 ≤ (max (absInt p.y - b.y) 0).toNat := by omega
        have h2 : 1 ≤ (max (absInt p.y - b.y) 0).toNat * (max (absInt p.y - b.y) 0).toNat :=
          Nat.mul_le_mul h1 h1
        omega
      · have h1 : 1 ≤ (max (absInt p.z - b.z) 0).toNat := by omega
        have h2 : 1 ≤ (max (absInt p.z - b.z) 0).toNat * (max (absInt p.z - b.z) 0).toNat :=
          Nat.mul_le_mul h1 h1
        omega
    have hsqrt :
        1 ≤ Nat.sqrt
          ((max (absInt p.x - b.x) 0).toNat * (max (absInt p.x - b.x) 0).toNat +
           (max (absInt p.y - b.y) 0).toNat * (max (absInt p.y - b.y) 0).toNat +
           (max (absInt p.z - b.z) 0).toNat * (max (absInt p.z - b.z) 0).toNat) :=
      le_isqrt_of_sq_le (by omega)
    have hin : min (max (absInt p.x - b.x) (max (absInt p.y - b.y) (absInt p.z - b.z))) 0 = 0 := by
      omega
    omega
  · intro ⟨hx, hy, hz⟩
    have hox : (max (absInt p.x - b.x) 0).toNat = 0 := by omega
    have hoy : (max (absInt p.y - b.y) 0).toNat = 0 := by omega
    have hoz : (max (absInt p.z - b.z) 0).toNat = 0 := by omega
    have hsq0 : Nat.sqrt 0 = 0 := rfl
    rw [hox, hoy, hoz]; simp only [Nat.mul_zero, Nat.add_zero, hsq0]; omega

theorem opUnion_lipschitz (a1 a2 b1 b2 : Int) :
    absInt (opUnion a1 b1 - opUnion a2 b2) ≤ max (absInt (a1 - a2)) (absInt (b1 - b2)) := by
  unfold opUnion absInt; omega
theorem opIntersect_lipschitz (a1 a2 b1 b2 : Int) :
    absInt (opIntersect a1 b1 - opIntersect a2 b2) ≤ max (absInt (a1 - a2)) (absInt (b1 - b2)) := by
  unfold opIntersect absInt; omega

def checkedI64 (x : Int) : Option Int :=
  if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then some x else none
def checkedU64 (n : Nat) : Option Nat := if n ≤ 18446744073709551615 then some n else none
def checkedAbs (x : Int) : Option Int := checkedI64 (absInt x)
def checkedNeg (p : Vec3) : Option Vec3 := do
  pure ⟨← checkedI64 (-p.x), ← checkedI64 (-p.y), ← checkedI64 (-p.z)⟩
def checkedTranslate (p o : Vec3) : Option Vec3 := do
  pure ⟨← checkedI64 (p.x - o.x), ← checkedI64 (p.y - o.y), ← checkedI64 (p.z - o.z)⟩
def checkedNormSq (p : Vec3) : Option Nat := do
  let x2 ← checkedU64 (p.x.natAbs * p.x.natAbs)
  let y2 ← checkedU64 (p.y.natAbs * p.y.natAbs)
  let z2 ← checkedU64 (p.z.natAbs * p.z.natAbs)
  checkedU64 ((← checkedU64 (x2 + y2)) + z2)
def checkedSdSphereSq (p : Vec3) (r : Nat) : Option Int := do
  checkedI64 (((← checkedNormSq p) : Int) - ((← checkedU64 (r * r)) : Int))
def checkedSdSphere (p : Vec3) (r : Nat) : Option Int := do
  checkedI64 ((isqrt (← checkedNormSq p) : Int) - (r : Int))
def checkedSdBox (p b : Vec3) : Option Int := do
  let qx ← checkedI64 ((← checkedAbs p.x) - b.x)
  let qy ← checkedI64 ((← checkedAbs p.y) - b.y)
  let qz ← checkedI64 ((← checkedAbs p.z) - b.z)
  let ox := (max qx 0).toNat; let oy := (max qy 0).toNat; let oz := (max qz 0).toNat
  let oxy ← checkedU64 ((← checkedU64 (ox * ox)) + (← checkedU64 (oy * oy)))
  let out ← checkedI64 (isqrt (← checkedU64 (oxy + (← checkedU64 (oz * oz)))) : Int)
  checkedI64 (out + min (max qx (max qy qz)) 0)
def checkedSdPlane (p n : Vec3) (d : Int) : Option Int := do
  let xy ← checkedI64 ((← checkedI64 (p.x * n.x)) + (← checkedI64 (p.y * n.y)))
  checkedI64 ((← checkedI64 (xy + (← checkedI64 (p.z * n.z)))) + d)
def checkedOpSubtract (a b : Int) : Option Int := do pure (opIntersect a (← checkedI64 (-b)))
def checkedOpSmoothUnionApprox (a b k : Int) : Option Int := checkedI64 (opSmoothUnionApprox a b k)

theorem checkedI64_eq {x v : Int} (h : checkedI64 x = some v) : v = x := by
  unfold checkedI64 at h; split at h <;> simp_all
theorem checkedU64_eq {n v : Nat} (h : checkedU64 n = some v) : v = n := by
  unfold checkedU64 at h; split at h <;> simp_all
theorem checkedAbs_eq {x v : Int} (h : checkedAbs x = some v) : v = absInt x := checkedI64_eq h
theorem checkedOpSubtract_eq {a b v : Int} (h : checkedOpSubtract a b = some v) :
    v = opSubtract a b := by
  unfold checkedOpSubtract at h
  cases hnb : checkedI64 (-b) with
  | none => simp [hnb] at h
  | some nb => have hEq := checkedI64_eq hnb; simp [hnb, hEq] at h; unfold opSubtract; exact h.symm
theorem checkedOpSmoothUnionApprox_eq {a b k v : Int}
    (h : checkedOpSmoothUnionApprox a b k = some v) : v = opSmoothUnionApprox a b k := checkedI64_eq h

private theorem bind_checked {α β : Type} {x : Option α} {a : α} {f : α → Option β} {v : β}
    (sound : ∀ {u}, x = some u → u = a) (h : x.bind f = some v) : f a = some v := by
  obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp h
  rwa [← sound hu]

theorem checkedNeg_eq {p v : Vec3} (h : checkedNeg p = some v) : v = Vec3.neg p := by
  unfold checkedNeg at h
  iterate 3 replace h := bind_checked checkedI64_eq h
  exact (Option.some.inj h).symm

theorem checkedTranslate_eq {p o v : Vec3} (h : checkedTranslate p o = some v) :
    v = translate p o := by
  unfold checkedTranslate at h
  iterate 3 replace h := bind_checked checkedI64_eq h
  exact (Option.some.inj h).symm

theorem checkedNormSq_eq {p : Vec3} {v : Nat} (h : checkedNormSq p = some v) : v = normSq p := by
  unfold checkedNormSq at h
  iterate 4 replace h := bind_checked checkedU64_eq h
  exact checkedU64_eq h

theorem checkedSdSphereSq_eq {p : Vec3} {r : Nat} {v : Int}
    (h : checkedSdSphereSq p r = some v) : v = sdSphereSq p r := by
  unfold checkedSdSphereSq at h
  replace h := bind_checked checkedNormSq_eq h
  replace h := bind_checked checkedU64_eq h
  exact checkedI64_eq h

theorem checkedSdSphere_eq {p : Vec3} {r : Nat} {v : Int}
    (h : checkedSdSphere p r = some v) : v = sdSphere p r := by
  unfold checkedSdSphere at h
  replace h := bind_checked checkedNormSq_eq h
  exact checkedI64_eq h

theorem checkedSdBox_eq {p b : Vec3} {v : Int} (h : checkedSdBox p b = some v) :
    v = sdBox p b := by
  unfold checkedSdBox at h
  iterate 3
    replace h := bind_checked checkedAbs_eq h
    replace h := bind_checked checkedI64_eq h
  iterate 5 replace h := bind_checked checkedU64_eq h
  replace h := bind_checked checkedI64_eq h
  exact checkedI64_eq h

theorem checkedSdPlane_eq {p n : Vec3} {d v : Int}
    (h : checkedSdPlane p n d = some v) : v = sdPlane p n d := by
  unfold checkedSdPlane at h
  iterate 5 replace h := bind_checked checkedI64_eq h
  exact checkedI64_eq h

private def dot (p q : Vec3) : Int := p.x * q.x + p.y * q.y + p.z * q.z

private theorem normSq_cast (p : Vec3) : (normSq p : Int) = dot p p := by
  simp only [normSq, Int.natCast_add, Int.natAbs_mul_self, dot]

private theorem dot_sq_le (p q : Vec3) :
    dot p q * dot p q ≤ (normSq p : Int) * (normSq q : Int) := by
  rw [normSq_cast, normSq_cast]
  unfold dot
  have hxy := Int.sq_nonneg (p.x * q.y - p.y * q.x)
  have hyz := Int.sq_nonneg (p.y * q.z - p.z * q.y)
  have hzx := Int.sq_nonneg (p.z * q.x - p.x * q.z)
  grind

private theorem normSq_add_lt (p q : Vec3) {a b : Int}
    (ha : 0 < a) (hb : 0 < b) (hp : (normSq p : Int) < a * a)
    (hq : (normSq q : Int) < b * b) :
    (normSq (Vec3.add p q) : Int) < (a + b) * (a + b) := by
  have hd : dot p q < a * b := by
    apply Decidable.byContradiction
    intro h
    have h₁ := Int.mul_self_le_mul_self (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ b))
      (show a * b ≤ dot p q by omega)
    have h₂ := dot_sq_le p q
    have h₃ := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hp) (Int.natCast_nonneg (normSq q))
    have h₄ := Int.mul_lt_mul_of_pos_left hq (Int.mul_pos ha ha)
    have he : a * b * (a * b) = a * a * (b * b) := by grind
    omega
  have he : (normSq (Vec3.add p q) : Int) = (normSq p : Int) + normSq q + 2 * dot p q := by
    simp only [normSq_cast, dot, Vec3.add]
    grind
  have hs : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by grind
  omega

private theorem normSq_lt_next (p : Vec3) :
    (normSq p : Int) < ((isqrt (normSq p) : Int) + 1) * ((isqrt (normSq p) : Int) + 1) := by
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using
    Int.ofNat_lt.mpr (lt_succ_isqrt_sq (normSq p))

private theorem isqrt_triangle (p q : Vec3) :
    isqrt (normSq p) ≤ isqrt (normSq q) + isqrt (normSq (translate p q)) + 1 := by
  have h := normSq_add_lt q (translate p q) (by omega) (by omega)
    (normSq_lt_next q) (normSq_lt_next (translate p q))
  have he : Vec3.add q (translate p q) = p := by
    cases p
    simp [Vec3.add, translate]
    omega
  rw [he] at h
  apply Decidable.byContradiction
  intro hn
  have hs := Int.ofNat_le.mpr (isqrt_sq_le (normSq p))
  rw [Int.natCast_mul] at hs
  exact Int.not_le_of_gt h (Int.le_trans (Int.mul_self_le_mul_self (by omega) (by omega)) hs)

theorem sdSphere_discrete_lipschitz (p q : Vec3) (r : Nat) :
    absInt (sdSphere p r - sdSphere q r) ≤ (isqrt (normSq (translate p q)) : Int) + 1 := by
  have hp := isqrt_triangle p q
  have hq := isqrt_triangle q p
  have he : translate q p = Vec3.neg (translate p q) := by
    simp [translate, Vec3.neg, Int.neg_sub]
  rw [he, normSq_neg] at hq
  unfold absInt sdSphere
  omega

theorem opSmoothUnionApprox_far (a b k : Int) (hk : 0 < k) (hfar : k ≤ absInt (a - b)) :
    opSmoothUnionApprox a b k = opUnion a b := by
  have hz : max (k - absInt (a - b)) 0 = 0 := by omega
  simp [opSmoothUnionApprox, Int.not_le.mpr hk, hz]

theorem opSmoothUnionApprox_lower_bound (a b k : Int) (hk : 0 < k) :
    opUnion a b - k / 4 ≤ opSmoothUnionApprox a b k :=
  opSmoothUnionApprox_ge_bound a b k (Int.le_of_lt hk)

end Proofseam.Sdf
