import proofseam.rigid6dof
import proofseam.sdfbounds

namespace Proofseam.Rigid6DofBounds

open Rigid6Dof

def stepN (n : Nat) (dt : Int) (b : Body6Dof) : Body6Dof :=
  match n with
  | 0 => b
  | k + 1 => stepRigidBody6Dof (stepN k dt b) dt

def checkedStepN (n : Nat) (dt : Int) (b : Body6Dof) : Option Body6Dof :=
  match n with
  | 0 => some b
  | k + 1 => (checkedStepN k dt b).bind fun a => checkedStepRigidBody6Dof a dt

theorem stepN_preserves_vel_angVel_mass (n : Nat) (dt : Int) (b : Body6Dof) :
    let a := stepN n dt b
    a.vel = b.vel ∧ a.angVel = b.angVel ∧ a.invMass = b.invMass ∧
      a.invInertia = b.invInertia := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ _ ih => exact ih

theorem stepN_preserves_kineticEnergy (n : Nat) (dt : Int) (b : Body6Dof)
    (mass : Int) (inertia : Vec3) :
    kineticEnergyWeighted mass inertia (stepN n dt b) = kineticEnergyWeighted mass inertia b := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem stepN_pos_closed_form (n : Nat) (dt : Int) (b : Body6Dof) :
    (stepN n dt b).pos =
      ⟨b.pos.x + n * (b.vel.x * dt).tdiv SCALE,
       b.pos.y + n * (b.vel.y * dt).tdiv SCALE,
       b.pos.z + n * (b.vel.z * dt).tdiv SCALE⟩ := by
  induction n with
  | zero => simp [stepN]
  | succ k ih =>
    simp only [stepN, stepRigidBody6Dof, scaledAdd, Vec3.add, Vec3.splat, ih,
      (stepN_preserves_vel_angVel_mass k dt b).1, Int.natCast_succ, Int.add_mul,
      Int.one_mul, Int.add_assoc]

def horizon (n : Nat) (dt : Int) (b : Body6Dof) : Prop :=
  b.fits ∧ fitsI64 dt ∧
  fitsI64 (b.pos.x + n * (b.vel.x * dt).tdiv SCALE) ∧
  fitsI64 (b.pos.y + n * (b.vel.y * dt).tdiv SCALE) ∧
  fitsI64 (b.pos.z + n * (b.vel.z * dt).tdiv SCALE)

private theorem betweenFits {k n : Nat} {p d : Int} (hk : k ≤ n)
    (hp : fitsI64 p) (hn : fitsI64 (p + n * d)) : fitsI64 (p + k * d) := by
  have h := Int.ofNat_le.mpr hk
  unfold fitsI64 at *
  rcases Int.le_total 0 d with hd | hd
  · have := Int.mul_le_mul_of_nonneg_right h hd
    have := Int.mul_nonneg (Int.natCast_nonneg k) hd
    omega
  · have := Int.mul_le_mul_of_nonpos_right h hd
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hd
    omega

theorem stepN_fitsI64_horizon {n : Nat} {dt : Int} {b : Body6Dof}
    (h : horizon n dt b) (k : Nat) (hk : k ≤ n) : (stepN k dt b).pos.fits := by
  rw [stepN_pos_closed_form]
  obtain ⟨hb, _, hx, hy, hz⟩ := h
  exact ⟨betweenFits hk hb.1.1 hx, betweenFits hk hb.1.2.1 hy, betweenFits hk hb.1.2.2 hz⟩

private theorem productFits {a b : Int} (ha : fitsI64 a) (hb : fitsI64 b) :
    fitsI128 (a * b) := by
  have h := Nat.mul_le_mul (show a.natAbs ≤ 9223372036854775808 by unfold fitsI64 at ha; omega)
    (show b.natAbs ≤ 9223372036854775808 by unfold fitsI64 at hb; omega)
  rw [← Int.natAbs_mul] at h
  unfold fitsI128
  omega

private theorem checkedNext (a : Body6Dof) (dt : Int) (ha : a.fits) (ht : fitsI64 dt)
    (hp : (stepRigidBody6Dof a dt).pos.fits) :
    checkedStepRigidBody6Dof a dt = some (stepRigidBody6Dof a dt) := by
  obtain ⟨hx, hy, hz⟩ := ha.2.1
  simp only [stepRigidBody6Dof, scaledAdd, Vec3.add, Vec3.splat, Vec3.fits] at hp
  simp [guard, checkedStepRigidBody6Dof, ha, ht, checkedScaledAdd, checkedAxis, checkedI128,
    checkedI64, Vec3.splat, productFits hx ht, productFits hy ht, productFits hz ht,
    hp.1, hp.2.1, hp.2.2, stepRigidBody6Dof, scaledAdd, Vec3.add]

theorem checkedStepN_total {n : Nat} {dt : Int} {b : Body6Dof} (h : horizon n dt b) :
    checkedStepN n dt b = some (stepN n dt b) := by
  suffices ∀ k ≤ n, checkedStepN k dt b = some (stepN k dt b) from this n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkn := Nat.le_of_succ_le hk
    rw [checkedStepN, ih hkn, Option.bind_some, stepN]
    apply checkedNext _ _ _ h.2.1 (stepN_fitsI64_horizon h _ hk)
    obtain ⟨hv, hw, hm, hi⟩ := stepN_preserves_vel_angVel_mass k dt b
    refine ⟨stepN_fitsI64_horizon h k hkn, ?_⟩
    rw [hv, hw, hm, hi]
    exact h.1.2

theorem clampFrictionImpulse_bound (jt mu jn : Int) (h : 0 ≤ mu ∧ 0 ≤ jn) :
    ((clampFrictionImpulse jt mu jn).natAbs : Int) ≤ (mu * jn).tdiv SCALE ∧
    (clampFrictionImpulse jt mu jn).natAbs ≤ jt.natAbs := by
  have := Int.tdiv_nonneg (Int.mul_nonneg h.1 h.2) (show 0 ≤ SCALE by decide)
  rw [clampFrictionImpulse, ite_eq_left h]
  dsimp only
  omega

def postVelocity (v m e : Int) : Int := v + (m * normalImpulse v m e).tdiv SCALE

theorem normalImpulse_bounds (v m e : Int) (hv : v < 0) (hm : 0 < m)
    (he : 0 ≤ e) (hp : e ≤ SCALE) :
    let j := normalImpulse v m e
    let num := (SCALE + e) * (-v)
    0 ≤ j ∧ num - m < m * j ∧ m * j ≤ num ∧
    postVelocity v m e = (e * (-v) - num % m) / SCALE ∧
    (postVelocity v m e).natAbs ≤ v.natAbs ∧
    postVelocity v m e * postVelocity v m e ≤ v * v := by
  have hn := Int.mul_nonneg (show 0 ≤ SCALE + e by unfold SCALE; omega)
    (show 0 ≤ -v by omega)
  have hj : normalImpulse v m e = (SCALE + e) * (-v) / m := by
    rw [normalImpulse, ite_eq_left ⟨hv, hm, he, hp⟩, Int.tdiv_eq_ediv_of_nonneg hn]
  have hz := Int.ediv_nonneg hn (Int.le_of_lt hm)
  have hr := Int.mul_ediv_add_emod ((SCALE + e) * (-v)) m
  have hlo := Int.emod_nonneg ((SCALE + e) * (-v)) (Int.ne_of_gt hm)
  have hhi := Int.emod_lt_of_pos ((SCALE + e) * (-v)) hm
  refine ⟨hj ▸ hz, ?_, ?_, ?_, normalBounce_passive_speed_nonincreasing v m e
    (Int.le_of_lt hv) hm he hp⟩
  · rw [hj]; omega
  · rw [hj]; omega
  · rw [postVelocity, hj, Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg (Int.le_of_lt hm) hz)]
    rw [Int.add_mul] at hr ⊢
    unfold SCALE at *
    omega

theorem normalImpulse_rounding (v m e : Int) (hv : v < 0) (hm : 0 < m)
    (he : 0 ≤ e) (hp : e ≤ SCALE) :
    let rem := ((SCALE + e) * (-v)) % m
    let ideal := (e * (-v)).tdiv SCALE
    postVelocity v m e ≤ ideal ∧
    (postVelocity v m e = ideal ↔ rem ≤ (e * (-v)) % SCALE) ∧
    (ideal - 1 ≤ postVelocity v m e ↔ rem ≤ (e * (-v)) % SCALE + SCALE) := by
  dsimp only
  rw [(normalImpulse_bounds v m e hv hm he hp).2.2.2.1,
    Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg he (show 0 ≤ -v by omega))]
  have := Int.emod_nonneg ((SCALE + e) * (-v)) (Int.ne_of_gt hm)
  unfold SCALE at *
  omega

theorem normalImpulses_energy (v : Int) (contacts : List (Int × Int)) :
    let out := contacts.foldl (fun u c => postVelocity u c.1 c.2) v
    out * out ≤ v * v := by
  induction contacts generalizing v with
  | nil => exact Int.le_refl _
  | cons c cs ih =>
    apply Int.le_trans (ih (postVelocity v c.1 c.2))
    by_cases h : v < 0 ∧ 0 < c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ SCALE
    · exact (normalBounce_passive_speed_nonincreasing v c.1 c.2
        (Int.le_of_lt h.1) h.2.1 h.2.2.1 h.2.2.2).2
    · simp [postVelocity, normalImpulse, h]

theorem elastic_rounding (v m : Int) (hv : v < 0) (hm : 0 < m) :
    postVelocity v m SCALE = -v + (-((2000 * (-v)) % m)) / SCALE ∧
    ((2000 * (-v)) % m ≤ SCALE →
      -v - 1 ≤ postVelocity v m SCALE ∧ postVelocity v m SCALE ≤ -v) := by
  have h := (normalImpulse_bounds v m SCALE hv hm (by decide) (Int.le_refl _)).2.2.2.1
  have := Int.emod_nonneg (2000 * (-v)) (Int.ne_of_gt hm)
  unfold SCALE at *
  rw [show (1000 : Int) + 1000 = 2000 by decide] at h
  omega

theorem elastic_rounding_witness :
    normalImpulse (-1) 3 SCALE = 666 ∧ postVelocity (-1) 3 SCALE = 0 := by
  decide

open Sdf (sdSphere isqrt normSq)

def rayPoint (p dir : Sdf.Vec3) (t : Nat) : Sdf.Vec3 :=
  ⟨p.x + t * dir.x, p.y + t * dir.y, p.z + t * dir.z⟩

def unitAxis (dir : Sdf.Vec3) : Prop :=
  dir = ⟨1, 0, 0⟩ ∨ dir = ⟨-1, 0, 0⟩ ∨ dir = ⟨0, 1, 0⟩ ∨
  dir = ⟨0, -1, 0⟩ ∨ dir = ⟨0, 0, 1⟩ ∨ dir = ⟨0, 0, -1⟩

private theorem rootShift (a b c s : Nat) (h : b ≤ a + s) :
    isqrt (b * b + c) ≤ isqrt (a * a + c) + s := by
  let u := isqrt (a * a + c) + 1
  have hu : a * a + c < u * u := Sdf.lt_succ_isqrt_sq _
  have ha : a ≤ u := Nat.le_of_lt (Nat.mul_self_lt_mul_self_iff.mp
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hu))
  have hsq : b * b + c < (u + s) * (u + s) := by
    have h₁ := Nat.mul_le_mul_right s ha
    have h₂ := Nat.mul_le_mul_left s ha
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul h h) c)
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have := Nat.mul_self_lt_mul_self_iff.mp
    (Nat.lt_of_le_of_lt (Sdf.isqrt_sq_le _) hsq)
  unfold u at this
  omega

private theorem rootDiff (a b : Int) (c s : Nat) (h : (b - a).natAbs ≤ s) :
    ((isqrt (b.natAbs * b.natAbs + c) : Int) -
      isqrt (a.natAbs * a.natAbs + c)).natAbs ≤ s := by
  have := rootShift a.natAbs b.natAbs c s (by omega)
  have := rootShift b.natAbs a.natAbs c s (by omega)
  omega

theorem sdSphere_one_lipschitz_axis (p dir : Sdf.Vec3) (r s : Nat) (hd : unitAxis dir) :
    (sdSphere (rayPoint p dir s) r - sdSphere p r).natAbs ≤ s := by
  have cancel (x y z : Int) : x - z - (y - z) = x - y := by omega
  simp only [sdSphere, cancel]
  unfold normSq
  rcases hd with h | h | h | h | h | h <;> subst dir <;>
    simp [rayPoint, Int.mul_neg]
  · simp only [Nat.add_assoc]
    apply rootDiff
    omega
  · simp only [Nat.add_assoc]
    apply rootDiff
    omega
  · rw [Nat.add_comm (p.x.natAbs * p.x.natAbs),
      Nat.add_comm (p.x.natAbs * p.x.natAbs) (p.y.natAbs * p.y.natAbs)]
    simp only [Nat.add_assoc]
    apply rootDiff
    omega
  · rw [Nat.add_comm (p.x.natAbs * p.x.natAbs),
      Nat.add_comm (p.x.natAbs * p.x.natAbs) (p.y.natAbs * p.y.natAbs)]
    simp only [Nat.add_assoc]
    apply rootDiff
    omega
  · rw [Nat.add_comm (_ + _), Nat.add_comm (_ + _) (p.z.natAbs * p.z.natAbs)]
    apply rootDiff
    omega
  · rw [Nat.add_comm (_ + _), Nat.add_comm (_ + _) (p.z.natAbs * p.z.natAbs)]
    apply rootDiff
    omega

theorem sdSphere_conservative_step (p dir : Sdf.Vec3) (r t : Nat) (hd : unitAxis dir) :
    let d := sdSphere (rayPoint p dir t) r
    0 < d → ∀ s : Nat, s ≤ max 1 (d - 1).toNat →
      0 ≤ sdSphere (rayPoint p dir (t + s)) r ∧
      (1 < d → 0 < sdSphere (rayPoint p dir (t + s)) r) := by
  intro d h s hs
  have hpt : rayPoint p dir (t + s) = rayPoint (rayPoint p dir t) dir s := by
    simp [rayPoint, Int.add_mul, Int.add_assoc]
  rw [hpt]
  have := sdSphere_one_lipschitz_axis (rayPoint p dir t) dir r s hd
  unfold d at *
  omega

def rayStep (origin dir : Sdf.Vec3) (t : Nat) (dist : Sdf.Vec3 → Int) : Nat :=
  let d := dist (rayPoint origin dir t)
  if 0 < d then t + max 1 d.toNat else t

def rayMarch (origin dir : Sdf.Vec3) (t : Nat) (dist : Sdf.Vec3 → Int) (steps : Nat) : Nat :=
  match steps with
  | 0 => t
  | k + 1 => rayStep origin dir (rayMarch origin dir t dist k) dist

theorem rayMarch_monotone_and_terminates (origin dir : Sdf.Vec3) (t : Nat)
    (dist : Sdf.Vec3 → Int) (t_max : Nat) :
    let march := rayMarch origin dir t dist
    (∀ k, march k ≤ march (k + 1) ∧
      (0 < dist (rayPoint origin dir (march k)) → march k < march (k + 1))) ∧
    (t_max ≤ march (t_max - t) ∨ dist (rayPoint origin dir (march (t_max - t))) ≤ 0) := by
  intro march
  have next (k : Nat) : march (k + 1) = rayStep origin dir (march k) dist := rfl
  constructor
  · intro k
    rw [next]
    unfold rayStep
    dsimp only
    split <;> omega
  · suffices ∀ k, t + k ≤ march k ∨ dist (rayPoint origin dir (march k)) ≤ 0 by
      have := this (t_max - t)
      omega
    intro k
    induction k with
    | zero => exact Or.inl (Nat.le_refl _)
    | succ k ih =>
      rw [next]
      unfold rayStep
      dsimp only
      split <;> omega

end Proofseam.Rigid6DofBounds
