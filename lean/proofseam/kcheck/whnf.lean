import proofseam.kcheck.defeq
import proofseam.kcheck.subst

namespace Proofseam.KCheck

structure DeltaEnv where
  lookup : Nat → Option (ReducibilityHint × Expr) := fun _ => none
  threshold : ReducibilityHint := .irreducible

def DeltaEnv.unfold? (env : DeltaEnv) (id : Nat) : Option Expr := do
  let (hint, value) ← env.lookup id
  if hint.gt env.threshold then some value else none

def IsWhnf (env : DeltaEnv) : Expr → Prop
  | .sort _ | .bvar _ | .lam .. | .forallE .. => True
  | .fvar id => env.unfold? id = none
  | .app (.lam ..) _ => False
  | .app f _ => IsWhnf env f
  | .letE .. | .mdata _ => False

def spineLength : Expr → Nat
  | .app f _ => spineLength f + 1
  | _ => 0

def whnfFuel (env : DeltaEnv) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e.stripMData with
    | .letE _ v b => whnfFuel env n (Expr.instantiateAt 0 v b)
    | .fvar id =>
      match env.unfold? id with
      | some v => whnfFuel env n v
      | none => some (.fvar id)
    | .app f a =>
      match whnfFuel env n f with
      | none => none
      | some (.lam _ b) => whnfFuel env n (Expr.instantiateAt 0 a b)
      | some g => some (.app g a)
    | other => some other

theorem whnfFuel_fuel_zero (env : DeltaEnv) (e : Expr) : whnfFuel env 0 e = none := rfl

theorem whnfFuel_fixes_whnf (env : DeltaEnv) (n : Nat) (e : Expr) (h : IsWhnf env e)
    (fuel : spineLength e < n) : whnfFuel env n e = some e := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    cases e with
    | app f a =>
      have step (hw : IsWhnf env f) : whnfFuel env n f = some f :=
        ih f hw (Nat.lt_of_succ_lt_succ fuel)
      rw [whnfFuel]
      dsimp only [Expr.stripMData]
      cases f with
      | lam | letE | mdata => exact False.elim h
      | _ => rw [step h]
    | fvar id =>
      rw [whnfFuel]
      dsimp only [Expr.stripMData]
      rw [show env.unfold? id = none from h]
    | letE | mdata => exact False.elim h
    | _ => rfl

theorem whnfFuel_isWhnf (env : DeltaEnv) (n : Nat) (e r : Expr)
    (h : whnfFuel env n e = some r) : IsWhnf env r := by
  induction n generalizing e r with
  | zero => contradiction
  | succ n ih =>
    rw [whnfFuel] at h
    split at h
    · exact ih _ _ h
    · split at h
      · exact ih _ _ h
      · cases h
        assumption
    · split at h
      · contradiction
      · exact ih _ _ h
      · rename_i g notLam hg
        cases h
        have hw := ih _ _ hg
        cases g <;> simp_all [IsWhnf]
    · cases h
      have notMData := stripMData_not_mdata e
      generalize e.stripMData = head at *
      cases head <;> simp_all [IsWhnf, isMData]

theorem whnfFuel_stripMData (env : DeltaEnv) (n : Nat) (e : Expr) :
    whnfFuel env n e.stripMData = whnfFuel env n e := by
  cases n with
  | zero => rfl
  | succ n => simp only [whnfFuel, Expr.stripMData_idempotent]

def isDefEqFuel (env : DeltaEnv) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    decide (a.stripMData = b.stripMData) ||
      match whnfFuel env (n + 1) a, whnfFuel env (n + 1) b with
      | some x, some y => decide (x = y)
      | _, _ => false

theorem isDefEqFuel_fuel_zero_false (env : DeltaEnv) (a b : Expr) :
    isDefEqFuel env 0 a b = false := rfl

theorem isDefEqFuel_refl (env : DeltaEnv) (n : Nat) (e : Expr) :
    isDefEqFuel env (n + 1) e e = true := by
  simp [isDefEqFuel]

theorem isDefEqFuel_symm (env : DeltaEnv) (n : Nat) (a b : Expr) :
    isDefEqFuel env n a b = isDefEqFuel env n b a := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [isDefEqFuel]
    cases whnfFuel env (n + 1) a <;> cases whnfFuel env (n + 1) b <;> simp [eq_comm]

inductive Convertible (env : DeltaEnv) : Expr → Expr → Prop where
  | refl (e) : Convertible env e e
  | symm {a b} : Convertible env a b → Convertible env b a
  | trans {a b c} : Convertible env a b → Convertible env b c → Convertible env a c
  | strip (e : Expr) : Convertible env e e.stripMData
  | app {f g} (a) : Convertible env f g → Convertible env (.app f a) (.app g a)
  | beta (t b a : Expr) : Convertible env (.app (.lam t b) a) (Expr.instantiateAt 0 a b)
  | zeta (t v b : Expr) : Convertible env (.letE t v b) (Expr.instantiateAt 0 v b)
  | delta {id v} : env.unfold? id = some v → Convertible env (.fvar id) v

theorem whnfFuel_sound (env : DeltaEnv) (n : Nat) (e r : Expr)
    (h : whnfFuel env n e = some r) : Convertible env e r := by
  induction n generalizing e r with
  | zero => contradiction
  | succ n ih =>
    apply Convertible.trans (.strip e)
    rw [whnfFuel] at h
    generalize e.stripMData = head at h ⊢
    split at h
    · exact .trans (.zeta ..) (ih _ _ h)
    · split at h
      · exact .trans (.delta (by assumption)) (ih _ _ h)
      · cases h
        exact .refl _
    · split at h
      · contradiction
      · exact .trans (.app _ (ih _ _ (by assumption))) (.trans (.beta ..) (ih _ _ h))
      · cases h
        exact .app _ (ih _ _ (by assumption))
    · cases h
      exact .refl _

theorem isDefEqFuel_sound (env : DeltaEnv) (n : Nat) (a b : Expr)
    (h : isDefEqFuel env n a b = true) : Convertible env a b := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [isDefEqFuel, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · apply Convertible.trans (.strip a)
      rw [h]
      exact .symm (.strip b)
    · split at h
      · rename_i x y hx hy
        have eq : x = y := of_decide_eq_true h
        subst y
        exact .trans (whnfFuel_sound _ _ _ _ hx) (.symm (whnfFuel_sound _ _ _ _ hy))
      · contradiction

def headStep (env : DeltaEnv) : Expr → Expr
  | .mdata e => e
  | .letE _ v b => Expr.instantiateAt 0 v b
  | .fvar id => (env.unfold? id).getD (.fvar id)
  | .app (.lam _ b) a => Expr.instantiateAt 0 a b
  | .app f a => .app (headStep env f) a
  | e => e

def headSteps (env : DeltaEnv) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => headSteps env n (headStep env e)

theorem headSteps_add (env : DeltaEnv) (m n : Nat) (e : Expr) :
    headSteps env (m + n) e = headSteps env n (headSteps env m e) := by
  induction m generalizing e with
  | zero => rw [Nat.zero_add, headSteps]
  | succ m ih => rw [Nat.succ_add, headSteps, headSteps, ih]

theorem headSteps_app (env : DeltaEnv) (n : Nat) (f a : Expr) :
    ∃ k, headSteps env k (.app f a) = .app (headSteps env n f) a := by
  induction n generalizing f with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (headStep env f)
    cases f with
    | lam => exact ⟨k, hk⟩
    | _ => exact ⟨k + 1, hk⟩

theorem headSteps_stripMData (env : DeltaEnv) (e : Expr) :
    ∃ n, headSteps env n e = e.stripMData := by
  induction e with
  | mdata _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn⟩
  | _ => exact ⟨0, rfl⟩

theorem headSteps_whnf (env : DeltaEnv) (n : Nat) (e : Expr) (h : IsWhnf env e) :
    headSteps env n e = e := by
  have fixed : headStep env e = e := by
    induction e with
    | app f a ih =>
      cases f with
      | lam | letE | mdata => exact False.elim h
      | _ => exact congrArg (Expr.app · a) (ih h)
    | fvar id => rw [headStep, show env.unfold? id = none from h]; rfl
    | letE | mdata => exact False.elim h
    | _ => rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [headSteps, fixed, ih]

theorem Convertible.joinable {env : DeltaEnv} {a b : Expr} (h : Convertible env a b) :
    ∃ m n, headSteps env m a = headSteps env n b := by
  induction h with
  | refl => exact ⟨0, 0, rfl⟩
  | symm _ ih =>
    obtain ⟨m, n, h⟩ := ih
    exact ⟨n, m, h.symm⟩
  | trans _ _ ihab ihbc =>
    obtain ⟨m, n, hab⟩ := ihab
    obtain ⟨p, q, hbc⟩ := ihbc
    exact ⟨m + p, q + n, by
      rw [headSteps_add, hab, ← headSteps_add, Nat.add_comm, headSteps_add, hbc, ← headSteps_add]⟩
  | strip e =>
    obtain ⟨n, h⟩ := headSteps_stripMData env e
    exact ⟨n, 0, h⟩
  | app a _ ih =>
    obtain ⟨m, n, h⟩ := ih
    obtain ⟨j, hj⟩ := headSteps_app env m _ a
    obtain ⟨k, hk⟩ := headSteps_app env n _ a
    exact ⟨j, k, by rw [hj, hk, h]⟩
  | beta | zeta => exact ⟨1, 0, rfl⟩
  | delta h => exact ⟨1, 0, by simp [headSteps, headStep, h]⟩

theorem Convertible.whnf_unique {env : DeltaEnv} {a b : Expr} (h : Convertible env a b)
    (ha : IsWhnf env a) (hb : IsWhnf env b) : a = b := by
  obtain ⟨m, n, h⟩ := h.joinable
  rwa [headSteps_whnf env m a ha, headSteps_whnf env n b hb] at h

theorem Convertible.sort_injective {env : DeltaEnv} {u v : Level}
    (h : Convertible env (.sort u) (.sort v)) : u = v :=
  Expr.sort.inj (h.whnf_unique trivial trivial)

end Proofseam.KCheck
