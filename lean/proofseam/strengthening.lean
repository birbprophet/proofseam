import proofseam.antitheater
import proofseam.bindingcomp
import proofseam.rigid6dofbounds
import proofseam.witnesssound

namespace Proofseam.Strengthening

open AntiTheater

def check1 (r : Receipt) := r.witness.any r.premise
def check2 (r : Receipt) := decide (r.kind = .universal)
def check3 (r : Receipt) := r.surface.live
def check4 (r : Receipt) := decide (0 < r.ratio.mutantsKilled) && decide r.ratio.meetsFloor
def check5 (r : Receipt) := decide (r.claimed = .proven) && decide (r.observed = .proven)
def check6 (r : Receipt) :=
  r.ledger.entries.all fun a => decide (a.active = true → r.ledger.linked a)
def check7 (r : Receipt) := decide (r.source = .kernel) && r.replayDigest.any (· != "")
def check8 (r : Receipt) := decide (r.headHash = r.baseHash)

theorem acceptReceipt_eq_all8 (r : Receipt) :
    acceptReceipt r = (check1 r && check2 r && check3 r && check4 r &&
      check5 r && check6 r && check7 r && check8 r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [acceptReceipt, ReceiptGate.both, naiveAccept, theoremGate, surfaceGate,
    evidenceGate, replayGate, check1, check2, check3, check4, check5, check6, check7,
    check8, Bool.and_eq_true, decide_eq_true_eq]
  simp only [and_assoc, and_left_comm, and_comm]

private def validReceipt : Receipt where
  premise := fun x => x == 1
  witness := some 1
  kind := .universal
  surface := ⟨[0], [(0, 1)], 1, 2, [(2, 3)], [3]⟩
  ratio := ⟨8, 10, 80⟩
  observed := .proven
  claimed := .proven
  ledger := ⟨[⟨1, true⟩], [1], []⟩
  source := .kernel
  replayDigest := some "digest"
  baseHash := "abc"
  headHash := "abc"

def r1 : Receipt := { validReceipt with witness := some 0 }
def r2 : Receipt := { validReceipt with kind := .groundRfl }
def r3 : Receipt := { validReceipt with surface.flows := [] }
def r4 : Receipt := { validReceipt with ratio.mutantsKilled := 7 }
def r5 : Receipt := { validReceipt with observed := .assumed }
def r6 : Receipt := { validReceipt with ledger.differentialWitnesses := [] }
def r7 : Receipt := { validReceipt with replayDigest := none }
def r8 : Receipt := { validReceipt with headHash := "def" }

theorem indep_1 :
    check1 r1 = false ∧ check2 r1 = true ∧ check3 r1 = true ∧ check4 r1 = true ∧
    check5 r1 = true ∧ check6 r1 = true ∧ check7 r1 = true ∧ check8 r1 = true := by decide

theorem indep_2 :
    check1 r2 = true ∧ check2 r2 = false ∧ check3 r2 = true ∧ check4 r2 = true ∧
    check5 r2 = true ∧ check6 r2 = true ∧ check7 r2 = true ∧ check8 r2 = true := by decide

theorem indep_3 :
    check1 r3 = true ∧ check2 r3 = true ∧ check3 r3 = false ∧ check4 r3 = true ∧
    check5 r3 = true ∧ check6 r3 = true ∧ check7 r3 = true ∧ check8 r3 = true := by decide

theorem indep_4 :
    check1 r4 = true ∧ check2 r4 = true ∧ check3 r4 = true ∧ check4 r4 = false ∧
    check5 r4 = true ∧ check6 r4 = true ∧ check7 r4 = true ∧ check8 r4 = true := by decide

theorem indep_5 :
    check1 r5 = true ∧ check2 r5 = true ∧ check3 r5 = true ∧ check4 r5 = true ∧
    check5 r5 = false ∧ check6 r5 = true ∧ check7 r5 = true ∧ check8 r5 = true := by decide

theorem indep_6 :
    check1 r6 = true ∧ check2 r6 = true ∧ check3 r6 = true ∧ check4 r6 = true ∧
    check5 r6 = true ∧ check6 r6 = false ∧ check7 r6 = true ∧ check8 r6 = true := by decide

theorem indep_7 :
    check1 r7 = true ∧ check2 r7 = true ∧ check3 r7 = true ∧ check4 r7 = true ∧
    check5 r7 = true ∧ check6 r7 = true ∧ check7 r7 = false ∧ check8 r7 = true := by decide

theorem indep_8 :
    check1 r8 = true ∧ check2 r8 = true ∧ check3 r8 = true ∧ check4 r8 = true ∧
    check5 r8 = true ∧ check6 r8 = true ∧ check7 r8 = true ∧ check8 r8 = false := by decide

open Binding BindingComp

def isTestOnly : RustItem → Prop
  | .testOnlyItem _ => True
  | _ => False

theorem stripCfgTest_removes_all_testItems (items : List RustItem) (x : RustItem)
    (h : x ∈ stripCfgTestItems items) : ¬ isTestOnly x := by
  cases x <;> simp [stripCfgTestItems, isTestOnly] at h ⊢

theorem stripCfgTest_ne_id : ∃ items, stripCfgTestItems items ≠ items :=
  ⟨[.testOnlyItem "fn t() {}"], by decide⟩

theorem minimal_callee_soundness (c : CallerCalleeSpec) (fs : List String)
    (order : topological c fs)
    (verified : ∀ f ∈ fs, (c.obligation f).sig.rustPath = f ∧
      GuardedEquivalence (c.obligation f) (implement c (leanEnv c)) c.spec)
    (safe : ∀ f ∈ fs, discharges c f) :
    ∀ f ∈ fs, GuardedEquivalence (c.obligation f) (link c fs) c.spec := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨fresh, edges, sorted⟩ := order
    have tailVerified := fun g (h : g ∈ fs) => verified g (List.mem_cons_of_mem f h)
    have tailSound := ih sorted tailVerified (fun g h => safe g (List.mem_cons_of_mem f h))
    intro g mem xs arity pre
    obtain ⟨path, proof⟩ := verified g mem
    rw [path, link]
    rcases List.mem_cons.mp mem with rfl | old
    · simp only [↓reduceIte]
      rw [callee_refinement_subst c g (link c fs) (fun k hk =>
        ⟨(tailVerified k (edges k hk)).1, tailSound k (edges k hk)⟩)
        (safe g mem) xs ⟨arity, pre⟩]
      have result := proof xs arity pre
      rw [path] at result
      exact result
    · have ne : g ≠ f := fun e => fresh (e ▸ old)
      simp only [ne, ↓reduceIte]
      have result := tailSound g old xs arity pre
      rw [path] at result
      exact result

open Rigid6DofBounds
open Sdf (sdSphere)

def conservativeRayStep (origin dir : Sdf.Vec3) (t : Nat) (dist : Sdf.Vec3 → Int) : Nat :=
  let d := dist (rayPoint origin dir t)
  if 0 < d then t + max 1 (d - 1).toNat else t

def conservativeRayMarch (origin dir : Sdf.Vec3) (t : Nat) (dist : Sdf.Vec3 → Int) :
    Nat → Nat
  | 0 => t
  | k + 1 => conservativeRayStep origin dir (conservativeRayMarch origin dir t dist k) dist

theorem conservativeRayMarch_never_tunnels (origin dir : Sdf.Vec3) (t r steps : Nat)
    (hd : unitAxis dir) (h : 0 ≤ sdSphere (rayPoint origin dir t) r) :
    0 ≤ sdSphere (rayPoint origin dir
      (conservativeRayMarch origin dir t (fun p => sdSphere p r) steps)) r := by
  induction steps with
  | zero => exact h
  | succ k ih =>
    rw [conservativeRayMarch, conservativeRayStep]
    split
    · rename_i pos
      exact (sdSphere_conservative_step origin dir r _ hd pos _ (Nat.le_refl _)).1
    · exact ih

theorem conservativeRayMarch_segment_safe (origin dir : Sdf.Vec3) (t r steps u : Nat)
    (hd : unitAxis dir) (h : 0 ≤ sdSphere (rayPoint origin dir t) r)
    (lo : t ≤ u)
    (hi : u ≤ conservativeRayMarch origin dir t (fun p => sdSphere p r) steps) :
    0 ≤ sdSphere (rayPoint origin dir u) r := by
  induction steps with
  | zero =>
    rw [conservativeRayMarch] at hi
    rwa [Nat.le_antisymm hi lo]
  | succ k ih =>
    let p := conservativeRayMarch origin dir t (fun x => sdSphere x r) k
    by_cases before : u ≤ p
    · exact ih before
    change u ≤ conservativeRayStep origin dir p (fun x => sdSphere x r) at hi
    rw [conservativeRayStep] at hi
    split at hi
    · rename_i pos
      have bound : u - p ≤ max 1 (sdSphere (rayPoint origin dir p) r - 1).toNat := by omega
      have safe := (sdSphere_conservative_step origin dir r p hd pos _ bound).1
      rwa [Nat.add_sub_of_le (by omega : p ≤ u)] at safe
    · exact (before hi).elim

open Rigid6Dof

def frictionMagnitude (v m mu jn : Int) : Int :=
  clampFrictionImpulse ((SCALE * (v.natAbs : Int)).tdiv m) mu jn

def tangentImpulse (v m mu jn : Int) : Int :=
  let j := frictionMagnitude v m mu jn
  if 0 < v then -j else j

theorem friction_rounding_bounds (v m mu jn : Int) (hm : 0 < m)
    (hmu : 0 ≤ mu) (hn : 0 ≤ jn) :
    let j := frictionMagnitude v m mu jn
    let dv := (m * j).tdiv SCALE
    0 ≤ dv ∧ dv ≤ (v.natAbs : Int) ∧ 0 ≤ m * j - SCALE * dv ∧ m * j - SCALE * dv < SCALE := by
  have num := Int.mul_nonneg (show 0 ≤ SCALE by decide) (Int.natCast_nonneg v.natAbs)
  have target := Int.tdiv_nonneg num (Int.le_of_lt hm)
  have limit := Int.tdiv_nonneg (Int.mul_nonneg hmu hn) (show 0 ≤ SCALE by decide)
  intro j dv
  have hj : 0 ≤ j ∧ j ≤ (SCALE * (v.natAbs : Int)).tdiv m := by
    unfold j frictionMagnitude
    rw [clampFrictionImpulse, ite_eq_left ⟨hmu, hn⟩]
    dsimp only
    omega
  have lo := Int.mul_nonneg (Int.le_of_lt hm) hj.1
  have hi := Int.le_trans (Int.mul_le_mul_of_nonneg_left hj.2 (Int.le_of_lt hm))
    (Int.mul_tdiv_self_le num)
  unfold dv
  rw [Int.tdiv_eq_ediv_of_nonneg lo]
  unfold SCALE at *
  omega

def stepWithFrictionImpulse (dt mu e : Int) (b : Body6Dof) : Body6Dof :=
  let jn := normalImpulse b.vel.x b.invMass e
  let jt := tangentImpulse b.vel.y b.invMass mu jn
  applyLinearImpulse (stepRigidBody6Dof b dt) ⟨jn, jt, 0⟩

def dissipativeStepN (dt mu e : Int) (b : Body6Dof) : Nat → Body6Dof
  | 0 => b
  | n + 1 => stepWithFrictionImpulse dt mu e (dissipativeStepN dt mu e b n)

theorem dissipative_stepN_energy_nonincreasing (dt mu e mass : Int) (inertia : Vec3)
    (b : Body6Dof) (n : Nat) (hm : 0 < b.invMass) (hw : 0 ≤ mass)
    (hmu : 0 ≤ mu) (he : 0 ≤ e) (hp : e ≤ SCALE) :
    let energy := fun k => kineticEnergyWeighted mass inertia (dissipativeStepN dt mu e b k)
    energy (n + 1) ≤ energy n ∧ energy n ≤ energy 0 := by
  have step (a : Body6Dof) (ha : 0 < a.invMass) :
      kineticEnergyWeighted mass inertia (stepWithFrictionImpulse dt mu e a) ≤
        kineticEnergyWeighted mass inertia a := by
    let jn := normalImpulse a.vel.x a.invMass e
    have hn : 0 ≤ jn := by
      by_cases hx : a.vel.x < 0
      · exact (normalImpulse_bounds _ _ _ hx ha he hp).1
      · simp [jn, normalImpulse, hx]
    have hx : postVelocity a.vel.x a.invMass e * postVelocity a.vel.x a.invMass e ≤
        a.vel.x * a.vel.x := normalImpulses_energy _ [(a.invMass, e)]
    let y := a.vel.y + (a.invMass * tangentImpulse a.vel.y a.invMass mu jn).tdiv SCALE
    have hy : y.natAbs ≤ a.vel.y.natAbs := by
      obtain ⟨lo, hi, _⟩ := friction_rounding_bounds a.vel.y a.invMass mu jn ha hmu hn
      unfold y tangentImpulse
      dsimp only
      split
      · rw [Int.mul_neg, Int.neg_tdiv]
        omega
      · omega
    have sq : y * y ≤ a.vel.y * a.vel.y := by
      rw [← Int.natAbs_mul_self', ← Int.natAbs_mul_self' a.vel.y]
      exact Int.mul_self_le_mul_self (Int.natCast_nonneg _) (Int.ofNat_le.mpr hy)
    simp only [kineticEnergyWeighted, linearEnergyWeighted, stepWithFrictionImpulse,
      stepRigidBody6Dof, applyLinearImpulse, scaledAdd, Vec3.splat, Vec3.add,
      Vec3.normSq, Vec3.dot, Int.mul_zero, Int.zero_tdiv, Int.add_zero]
    apply Int.add_le_add_right
    apply Int.add_le_add_right
    apply Int.add_le_add_right
    exact Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add (Int.add_le_add hx sq) (Int.le_refl _)) hw
  have inv (k : Nat) : (dissipativeStepN dt mu e b k).invMass = b.invMass := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  intro energy
  have next (k : Nat) : energy (k + 1) ≤ energy k :=
    step (dissipativeStepN dt mu e b k) (by rw [inv]; exact hm)
  refine ⟨next n, ?_⟩
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih => exact Int.le_trans (next k) ih

open WitnessSound

theorem canonExpr_eq_iff_alpha (ctx1 ctx2 : List String) (e f : SpecExpr) :
    normalize ctx1 e = normalize ctx2 f ↔ Alpha ctx1 ctx2 e f := by
  constructor
  · intro h
    induction e generalizing ctx1 ctx2 f <;> cases f <;> simp [normalize] at h
    · exact .var h
    · cases h
      exact .const
    · cases h
      exact .int
    · cases h
      exact .bool
    · rename_i ih _
      exact .not (ih _ _ _ h)
    · rename_i ih₁ ih₂ _ _ _
      obtain ⟨rfl, hl, hr⟩ := h
      exact .bin (ih₁ _ _ _ hl) (ih₂ _ _ _ hr)
    · rename_i ih₁ ih₂ _ _ _
      exact .letE (ih₁ _ _ _ h.1) (ih₂ _ _ _ h.2)
  · intro h
    induction h <;> simp_all [normalize]

end Proofseam.Strengthening
