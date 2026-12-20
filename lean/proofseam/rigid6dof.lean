namespace Proofseam.Rigid6Dof

def SCALE : Int := 1000

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Vec3.zero : Vec3 := ⟨0, 0, 0⟩
def Vec3.splat (s : Int) : Vec3 := ⟨s, s, s⟩
def Vec3.add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def Vec3.sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def Vec3.neg (a : Vec3) : Vec3 := ⟨-a.x, -a.y, -a.z⟩
def Vec3.scale (a : Vec3) (s : Int) : Vec3 := ⟨a.x * s, a.y * s, a.z * s⟩
def Vec3.dot (a b : Vec3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def Vec3.cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def Vec3.normSq (a : Vec3) : Int := a.dot a

structure Body6Dof where
  pos : Vec3
  vel : Vec3
  angVel : Vec3
  invMass : Int
  invInertia : Vec3
  deriving DecidableEq, Repr

def scaledAdd (v a b : Vec3) : Vec3 :=
  v.add ⟨(a.x * b.x).tdiv SCALE, (a.y * b.y).tdiv SCALE, (a.z * b.z).tdiv SCALE⟩

def applyLinearImpulse (b : Body6Dof) (j : Vec3) : Body6Dof :=
  { b with vel := scaledAdd b.vel (.splat b.invMass) j }

def applyAngularImpulse (b : Body6Dof) (tau : Vec3) : Body6Dof :=
  { b with angVel := scaledAdd b.angVel b.invInertia tau }

def applyContactImpulse6Dof (b : Body6Dof) (r j : Vec3) : Body6Dof :=
  applyAngularImpulse (applyLinearImpulse b j) (r.cross j)

def stepRigidBody6Dof (b : Body6Dof) (dt : Int) : Body6Dof :=
  { b with pos := scaledAdd b.pos b.vel (.splat dt) }

def normalImpulse (vn invMassSum restitution : Int) : Int :=
  if vn < 0 ∧ 0 < invMassSum ∧ 0 ≤ restitution ∧ restitution ≤ SCALE then
    ((SCALE + restitution) * (-vn)).tdiv invMassSum
  else 0

def clampFrictionImpulse (jt mu jn : Int) : Int :=
  if 0 ≤ mu ∧ 0 ≤ jn then
    let limit := (mu * jn).tdiv SCALE
    max (-limit) (min jt limit)
  else 0

def linearEnergyWeighted (mass : Int) (v : Vec3) : Int := mass * v.normSq

def kineticEnergyWeighted (mass : Int) (inertia : Vec3) (b : Body6Dof) : Int :=
  let w := b.angVel
  linearEnergyWeighted mass b.vel + inertia.x * (w.x * w.x) +
    inertia.y * (w.y * w.y) + inertia.z * (w.z * w.z)

def fitsI64 (x : Int) : Prop := -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807
def fitsI128 (x : Int) : Prop :=
  -170141183460469231731687303715884105728 ≤ x ∧ x ≤ 170141183460469231731687303715884105727

def Vec3.fits (v : Vec3) : Prop := fitsI64 v.x ∧ fitsI64 v.y ∧ fitsI64 v.z
def Body6Dof.fits (b : Body6Dof) : Prop :=
  b.pos.fits ∧ b.vel.fits ∧ b.angVel.fits ∧ fitsI64 b.invMass ∧ b.invInertia.fits

instance (x : Int) : Decidable (fitsI64 x) := by unfold fitsI64; infer_instance
instance (x : Int) : Decidable (fitsI128 x) := by unfold fitsI128; infer_instance
instance (v : Vec3) : Decidable v.fits := by unfold Vec3.fits; infer_instance
instance (b : Body6Dof) : Decidable b.fits := by unfold Body6Dof.fits; infer_instance

def checkedI64 (x : Int) : Option Int := if fitsI64 x then some x else none
def checkedI128 (x : Int) : Option Int := if fitsI128 x then some x else none

def checkedAxis (v a b : Int) : Option Int := do
  let product ← checkedI128 (a * b)
  checkedI64 (v + product.tdiv SCALE)

def checkedScaledAdd (v a b : Vec3) : Option Vec3 := do
  pure ⟨← checkedAxis v.x a.x b.x, ← checkedAxis v.y a.y b.y, ← checkedAxis v.z a.z b.z⟩

def checkedApplyLinearImpulse (b : Body6Dof) (j : Vec3) : Option Body6Dof := do
  guard (b.fits ∧ j.fits)
  let vel ← checkedScaledAdd b.vel (.splat b.invMass) j
  pure { b with vel }

def checkedApplyAngularImpulse (b : Body6Dof) (tau : Vec3) : Option Body6Dof := do
  guard (b.fits ∧ tau.fits)
  let angVel ← checkedScaledAdd b.angVel b.invInertia tau
  pure { b with angVel }

def checkedDet (a b c d : Int) : Option Int := do
  let left ← checkedI128 (a * b)
  let right ← checkedI128 (c * d)
  checkedI64 (← checkedI128 (left - right))

def checkedCross (a b : Vec3) : Option Vec3 := do
  guard (a.fits ∧ b.fits)
  pure ⟨← checkedDet a.y b.z a.z b.y, ← checkedDet a.z b.x a.x b.z,
    ← checkedDet a.x b.y a.y b.x⟩

def checkedApplyContactImpulse6Dof (b : Body6Dof) (r j : Vec3) : Option Body6Dof := do
  let linear ← checkedApplyLinearImpulse b j
  let tau ← checkedCross r j
  checkedApplyAngularImpulse linear tau

def checkedStepRigidBody6Dof (b : Body6Dof) (dt : Int) : Option Body6Dof := do
  guard (b.fits ∧ fitsI64 dt)
  let pos ← checkedScaledAdd b.pos b.vel (.splat dt)
  pure { b with pos }

def checkedNormalImpulse (vn invMassSum restitution : Int) : Option Int := do
  guard (fitsI64 vn ∧ fitsI64 invMassSum ∧ fitsI64 restitution)
  if vn < 0 ∧ 0 < invMassSum ∧ 0 ≤ restitution ∧ restitution ≤ SCALE then
    let numerator ← checkedI128 ((SCALE + restitution) * (-vn))
    checkedI64 (numerator.tdiv invMassSum)
  else pure 0

def checkedClampFrictionImpulse (jt mu jn : Int) : Option Int := do
  guard (fitsI64 jt ∧ fitsI64 mu ∧ fitsI64 jn)
  if 0 ≤ mu ∧ 0 ≤ jn then
    let product ← checkedI128 (mu * jn)
    let limit := product.tdiv SCALE
    checkedI64 (max (-limit) (min jt limit))
  else pure 0

private theorem bindSome {α β : Type} {o : Option α} {f : α → Option β} {b : β} :
    (o >>= f) = some b ↔ ∃ a, o = some a ∧ f a = some b := Option.bind_eq_some_iff

private theorem narrow64 (x y : Int) : checkedI64 x = some y ↔ fitsI64 x ∧ y = x := by
  unfold checkedI64
  split <;> simp_all [eq_comm]

private theorem narrow128 (x y : Int) : checkedI128 x = some y ↔ fitsI128 x ∧ y = x := by
  unfold checkedI128
  split <;> simp_all [eq_comm]

private theorem checkedAxis_eq {v a b out : Int} (h : checkedAxis v a b = some out) :
    out = v + (a * b).tdiv SCALE := by
  simp only [checkedAxis, bindSome, narrow128, narrow64] at h
  obtain ⟨_, ⟨_, rfl⟩, _, rfl⟩ := h
  rfl

private theorem checkedScaledAdd_eq {v a b out : Vec3} (h : checkedScaledAdd v a b = some out) :
    out = scaledAdd v a b := by
  simp only [checkedScaledAdd, bindSome, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
  rw [checkedAxis_eq hx, checkedAxis_eq hy, checkedAxis_eq hz]
  rfl

private theorem checkedDet_eq {a b c d out : Int} (h : checkedDet a b c d = some out) :
    out = a * b - c * d := by
  simp only [checkedDet, bindSome, narrow128, narrow64] at h
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, rfl⟩ := h
  rfl

private theorem checkedCross_eq {a b out : Vec3} (h : checkedCross a b = some out) :
    out = a.cross b := by
  simp only [checkedCross, bindSome, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, x, hx, y, hy, z, hz, rfl⟩ := h
  rw [checkedDet_eq hx, checkedDet_eq hy, checkedDet_eq hz]
  rfl

theorem checkedApplyLinearImpulse_eq {b out : Body6Dof} {j : Vec3}
    (h : checkedApplyLinearImpulse b j = some out) : out = applyLinearImpulse b j := by
  simp only [checkedApplyLinearImpulse, bindSome, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, hv, rfl⟩ := h
  rw [checkedScaledAdd_eq hv]
  rfl

theorem checkedApplyAngularImpulse_eq {b out : Body6Dof} {tau : Vec3}
    (h : checkedApplyAngularImpulse b tau = some out) : out = applyAngularImpulse b tau := by
  simp only [checkedApplyAngularImpulse, bindSome, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, hw, rfl⟩ := h
  rw [checkedScaledAdd_eq hw]
  rfl

theorem checkedApplyContactImpulse6Dof_eq {b out : Body6Dof} {r j : Vec3}
    (h : checkedApplyContactImpulse6Dof b r j = some out) : out = applyContactImpulse6Dof b r j := by
  simp only [checkedApplyContactImpulse6Dof, bindSome] at h
  obtain ⟨_, hl, _, hc, ha⟩ := h
  rw [checkedApplyAngularImpulse_eq ha, checkedApplyLinearImpulse_eq hl, checkedCross_eq hc]
  rfl

theorem checkedStepRigidBody6Dof_eq {b out : Body6Dof} {dt : Int}
    (h : checkedStepRigidBody6Dof b dt = some out) : out = stepRigidBody6Dof b dt := by
  simp only [checkedStepRigidBody6Dof, bindSome, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, hp, rfl⟩ := h
  rw [checkedScaledAdd_eq hp]
  rfl

theorem checkedNormalImpulse_eq {vn invMassSum restitution out : Int}
    (h : checkedNormalImpulse vn invMassSum restitution = some out) :
    out = normalImpulse vn invMassSum restitution := by
  simp only [checkedNormalImpulse, bindSome] at h
  obtain ⟨_, _, h⟩ := h
  unfold normalImpulse
  split <;> rename_i hc
  · simp only [ite_eq_left hc, bindSome, narrow128, narrow64] at h
    obtain ⟨_, ⟨_, rfl⟩, _, rfl⟩ := h
    rfl
  · simp [hc] at h
    exact h.symm

theorem checkedClampFrictionImpulse_eq {jt mu jn out : Int}
    (h : checkedClampFrictionImpulse jt mu jn = some out) :
    out = clampFrictionImpulse jt mu jn := by
  simp only [checkedClampFrictionImpulse, bindSome] at h
  obtain ⟨_, _, h⟩ := h
  unfold clampFrictionImpulse
  split <;> rename_i hc
  · simp only [ite_eq_left hc, bindSome, narrow128, narrow64] at h
    obtain ⟨_, ⟨_, rfl⟩, _, rfl⟩ := h
    rfl
  · simp [hc] at h
    exact h.symm

theorem stepRigidBody6Dof_zero_dt (b : Body6Dof) : stepRigidBody6Dof b 0 = b := by
  simp [stepRigidBody6Dof, scaledAdd, Vec3.splat, Vec3.add]

theorem applyContactImpulse6Dof_zero_impulse (b : Body6Dof) (r : Vec3) :
    applyContactImpulse6Dof b r Vec3.zero = b := by
  simp [applyContactImpulse6Dof, applyLinearImpulse, applyAngularImpulse, scaledAdd,
    Vec3.cross, Vec3.zero, Vec3.add]

theorem staticBody_impulse_invariant (b : Body6Dof) (r j : Vec3)
    (hm : b.invMass = 0) (hi : b.invInertia = Vec3.zero) :
    (applyContactImpulse6Dof b r j).vel = b.vel ∧
    (applyContactImpulse6Dof b r j).angVel = b.angVel := by
  simp [applyContactImpulse6Dof, applyLinearImpulse, applyAngularImpulse, scaledAdd,
    hm, hi, Vec3.splat, Vec3.zero, Vec3.add]

theorem twoBody_linearMomentum_conserved (a b : Body6Dof) (j : Vec3)
    (hm : a.invMass = b.invMass) :
    (applyLinearImpulse a j).vel.add (applyLinearImpulse b j.neg).vel = a.vel.add b.vel := by
  simp only [applyLinearImpulse, scaledAdd, Vec3.splat, Vec3.add, Vec3.neg, hm,
    Int.mul_neg, Int.neg_tdiv, Vec3.mk.injEq]
  omega

private theorem squareBound {x y : Int} (h : x.natAbs ≤ y.natAbs) : x * x ≤ y * y := by
  rw [← Int.natAbs_mul_self', ← Int.natAbs_mul_self' y]
  exact Int.mul_self_le_mul_self (Int.natCast_nonneg _) (by omega)

theorem normalBounce_passive_speed_nonincreasing (vn invM e : Int)
    (hv : vn ≤ 0) (hm : 0 < invM) (he : 0 ≤ e) (hp : e ≤ SCALE) :
    let v' := vn + (invM * normalImpulse vn invM e).tdiv SCALE
    v'.natAbs ≤ vn.natAbs ∧ v' * v' ≤ vn * vn := by
  dsimp only
  suffices h : (vn + (invM * normalImpulse vn invM e).tdiv SCALE).natAbs ≤ vn.natAbs from
    ⟨h, squareBound h⟩
  rcases Int.lt_or_eq_of_le hv with hclose | rfl
  · rw [normalImpulse, ite_eq_left ⟨hclose, hm, he, hp⟩]
    have hn : 0 ≤ (SCALE + e) * (-vn) := Int.mul_nonneg (by unfold SCALE; omega) (by omega)
    have hj := Int.mul_nonneg (Int.le_of_lt hm) (Int.tdiv_nonneg hn (Int.le_of_lt hm))
    have hlo := Int.tdiv_nonneg hj (show 0 ≤ SCALE by decide)
    have hhi := Int.mul_tdiv_self_le (k := SCALE) hj
    have hnum := Int.mul_tdiv_self_le (k := invM) hn
    have hmax := Int.mul_le_mul_of_nonneg_right
      (show SCALE + e ≤ 2000 by unfold SCALE at *; omega) (show 0 ≤ -vn by omega)
    unfold SCALE at *
    omega
  · simp [normalImpulse]

theorem unitBounce_passive_speed_nonincreasing (vn e : Int)
    (hv : vn ≤ 0) (he : 0 ≤ e) (hp : e ≤ SCALE) :
    let v' := (-(e * vn)).tdiv SCALE
    v'.natAbs ≤ vn.natAbs ∧ v' * v' ≤ vn * vn := by
  dsimp only
  rw [← Int.mul_neg]
  have hn := Int.mul_nonneg he (show 0 ≤ -vn by omega)
  have hlo := Int.tdiv_nonneg hn (show 0 ≤ SCALE by decide)
  have hhi := Int.mul_tdiv_self_le (k := SCALE) hn
  have hmax := Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ -vn by omega)
  unfold SCALE at *
  exact ⟨by omega, squareBound (by omega)⟩

theorem frictionClamp_cone_bound (jt mu jn : Int) (hm : 0 ≤ mu) (hn : 0 ≤ jn) :
    let f := clampFrictionImpulse jt mu jn
    let limit := (mu * jn).tdiv SCALE
    (f.natAbs : Int) ≤ limit ∧ f * f ≤ limit * limit := by
  dsimp only
  rw [clampFrictionImpulse, ite_eq_left ⟨hm, hn⟩]
  dsimp only
  have h := Int.tdiv_nonneg (Int.mul_nonneg hm hn) (show 0 ≤ SCALE by decide)
  exact ⟨by omega, squareBound (by omega)⟩

private theorem squareNonneg (x : Int) : 0 ≤ x * x := by
  rw [← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

theorem kineticEnergyWeighted_nonneg (mass : Int) (inertia : Vec3) (b : Body6Dof)
    (hm : 0 ≤ mass) (hx : 0 ≤ inertia.x) (hy : 0 ≤ inertia.y) (hz : 0 ≤ inertia.z) :
    0 ≤ kineticEnergyWeighted mass inertia b := by
  have hv : 0 ≤ b.vel.normSq := Int.add_nonneg
    (Int.add_nonneg (squareNonneg _) (squareNonneg _)) (squareNonneg _)
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hm hv)
    (Int.mul_nonneg hx (squareNonneg _))) (Int.mul_nonneg hy (squareNonneg _)))
    (Int.mul_nonneg hz (squareNonneg _))

theorem overflow_mutant_rejected :
    checkedApplyContactImpulse6Dof ⟨.zero, ⟨1, 0, 0⟩, .zero, SCALE, .zero⟩
      .zero ⟨9223372036854775807, 0, 0⟩ = none := by decide

theorem superElastic_energy_violation_witness :
    let vn : Int := -1000
    let e : Int := 1500
    let j := ((SCALE + e) * (-vn)).tdiv SCALE
    let v' := vn + (SCALE * j).tdiv SCALE
    SCALE < e ∧ normalImpulse vn SCALE e = 0 ∧ v' * v' > vn * vn := by decide

def checkedKineticEnergyWeighted (mass : Int) (inertia : Vec3) (b : Body6Dof) : Option Int := do
  guard (fitsI64 mass ∧ inertia.fits ∧ b.fits)
  let n ← checkedI128 b.vel.normSq
  let linear ← checkedI128 (mass * n)
  let w := b.angVel
  let x ← checkedI128 (inertia.x * (w.x * w.x))
  let y ← checkedI128 (inertia.y * (w.y * w.y))
  let z ← checkedI128 (inertia.z * (w.z * w.z))
  let first ← checkedI128 (linear + x)
  let second ← checkedI128 (first + y)
  checkedI128 (second + z)

theorem checkedKineticEnergyWeighted_eq {mass out : Int} {inertia : Vec3} {b : Body6Dof}
    (h : checkedKineticEnergyWeighted mass inertia b = some out) :
    out = kineticEnergyWeighted mass inertia b := by
  simp only [checkedKineticEnergyWeighted, bindSome, narrow128] at h
  obtain ⟨_, _, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩,
    _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, rfl⟩ := h
  rfl

def trajectoryDigest (states : List Body6Dof) : UInt64 :=
  states.foldl (fun hash b =>
    [b.pos.x, b.pos.y, b.pos.z, b.vel.x, b.vel.y, b.vel.z, b.angVel.x, b.angVel.y,
      b.angVel.z, b.invMass, b.invInertia.x, b.invInertia.y, b.invInertia.z].foldl
        (fun h x => (h ^^^ UInt64.ofInt x) * 1099511628211) hash) 14695981039346656037

end Proofseam.Rigid6Dof
