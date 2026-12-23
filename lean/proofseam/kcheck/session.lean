import proofseam.kcheck.defeq
import proofseam.kcheck.level

namespace Proofseam.KCheck.Session

open Proofseam.KCheck

def levelParams : Level → List Nat | .zero => [] | .param id => [id] | .succ inner => levelParams inner | .max l r => levelParams l ++ levelParams r | .imax l r => levelParams l ++ levelParams r
def lookupLevel (pairs : List (Nat × Level)) (id : Nat) : Level := match pairs with | [] => .param id | (k, v) :: rest => if k == id then v else lookupLevel rest id
def levelSubst (pairs : List (Nat × Level)) : Level → Level | .zero => .zero | .param id => lookupLevel pairs id | .succ inner => .succ (levelSubst pairs inner) | .max l r => .max (levelSubst pairs l) (levelSubst pairs r) | .imax l r => .imax (levelSubst pairs l) (levelSubst pairs r)

inductive SExpr where | bvar (idx : Nat) | sort (lvl : Level) | const (name : Nat) (levels : List Level) | app (fn arg : SExpr) | lam (dom body : SExpr) | forallE (dom body : SExpr) deriving DecidableEq, Repr

namespace SExpr
def usedLevels : SExpr → List Nat | .bvar _ => [] | .sort lvl => levelParams lvl | .const _ lvls => lvls.flatMap levelParams | .app f a => usedLevels f ++ usedLevels a | .lam d b => usedLevels d ++ usedLevels b | .forallE d b => usedLevels d ++ usedLevels b
def usedConsts : SExpr → List Nat | .bvar _ => [] | .sort _ => [] | .const name _ => [name] | .app f a => usedConsts f ++ usedConsts a | .lam d b => usedConsts d ++ usedConsts b | .forallE d b => usedConsts d ++ usedConsts b
def hasLooseBVarGe (cutoff : Nat) : SExpr → Bool | .bvar idx => decide (cutoff ≤ idx) | .sort _ => false | .const _ _ => false | .app f a => hasLooseBVarGe cutoff f || hasLooseBVarGe cutoff a | .lam d b => hasLooseBVarGe cutoff d || hasLooseBVarGe (cutoff + 1) b | .forallE d b => hasLooseBVarGe cutoff d || hasLooseBVarGe (cutoff + 1) b
def isClosed (e : SExpr) : Bool := !e.hasLooseBVarGe 0
def liftBVars (cutoff amount : Nat) : SExpr → SExpr | .bvar idx => if cutoff ≤ idx then .bvar (idx + amount) else .bvar idx | .sort lvl => .sort lvl | .const name lvls => .const name lvls | .app f a => .app (liftBVars cutoff amount f) (liftBVars cutoff amount a) | .lam d b => .lam (liftBVars cutoff amount d) (liftBVars (cutoff + 1) amount b) | .forallE d b => .forallE (liftBVars cutoff amount d) (liftBVars (cutoff + 1) amount b)
def instAt (offset : Nat) (val : SExpr) : SExpr → SExpr | .bvar idx => if idx < offset then .bvar idx else if idx = offset then liftBVars 0 offset val else .bvar (idx - 1) | .sort lvl => .sort lvl | .const name lvls => .const name lvls | .app f a => .app (instAt offset val f) (instAt offset val a) | .lam d b => .lam (instAt offset val d) (instAt (offset + 1) val b) | .forallE d b => .forallE (instAt offset val d) (instAt (offset + 1) val b)
def substLevels (pairs : List (Nat × Level)) : SExpr → SExpr | .bvar idx => .bvar idx | .sort lvl => .sort (levelSubst pairs lvl) | .const name lvls => .const name (lvls.map (levelSubst pairs)) | .app f a => .app (substLevels pairs f) (substLevels pairs a) | .lam d b => .lam (substLevels pairs d) (substLevels pairs b) | .forallE d b => .forallE (substLevels pairs d) (substLevels pairs b)

theorem instAt_closed (e val : SExpr) (offset : Nat) (h : hasLooseBVarGe offset e = false) : instAt offset val e = e := by
  induction e generalizing offset with
  | bvar idx => simp only [hasLooseBVarGe, decide_eq_false_iff_not] at h; simp only [instAt, Nat.lt_of_not_le h, ↓reduceIte]
  | sort _ => rfl | const _ _ => rfl
  | app fn arg ihf iha => simp only [hasLooseBVarGe, Bool.or_eq_false_iff] at h; simp only [instAt, ihf offset h.1, iha offset h.2]
  | lam dom body ihd ihb => simp only [hasLooseBVarGe, Bool.or_eq_false_iff] at h; simp only [instAt, ihd offset h.1, ihb (offset + 1) h.2]
  | forallE dom body ihd ihb => simp only [hasLooseBVarGe, Bool.or_eq_false_iff] at h; simp only [instAt, ihd offset h.1, ihb (offset + 1) h.2]

theorem mem_usedConsts_liftBVars (e : SExpr) (cutoff amount c : Nat) (h : c ∈ (liftBVars cutoff amount e).usedConsts) : c ∈ e.usedConsts := by
  induction e generalizing cutoff with
  | bvar idx => simp only [liftBVars] at h; split at h <;> simp [usedConsts] at h
  | sort _ => simp [liftBVars, usedConsts] at h | const _ _ => exact h
  | app fn arg ihf iha => simp only [liftBVars, usedConsts, List.mem_append] at h ⊢; exact h.elim (fun hl => Or.inl (ihf cutoff hl)) (fun hr => Or.inr (iha cutoff hr))
  | lam dom body ihd ihb => simp only [liftBVars, usedConsts, List.mem_append] at h ⊢; exact h.elim (fun hl => Or.inl (ihd cutoff hl)) (fun hr => Or.inr (ihb (cutoff + 1) hr))
  | forallE dom body ihd ihb => simp only [liftBVars, usedConsts, List.mem_append] at h ⊢; exact h.elim (fun hl => Or.inl (ihd cutoff hl)) (fun hr => Or.inr (ihb (cutoff + 1) hr))

theorem mem_usedConsts_instAt (e val : SExpr) (offset c : Nat) (h : c ∈ (instAt offset val e).usedConsts) : c ∈ e.usedConsts ∨ c ∈ val.usedConsts := by
  induction e generalizing offset with
  | bvar idx => simp only [instAt] at h; split at h; simp [usedConsts] at h; split at h; exact Or.inr (mem_usedConsts_liftBVars val 0 offset c h); simp [usedConsts] at h
  | sort _ => simp [instAt, usedConsts] at h | const _ _ => exact Or.inl h
  | app fn arg ihf iha => simp only [instAt, usedConsts, List.mem_append] at h ⊢; exact h.elim (fun hl => (ihf offset hl).elim (Or.inl ∘ Or.inl) Or.inr) (fun hr => (iha offset hr).elim (Or.inl ∘ Or.inr) Or.inr)
  | lam dom body ihd ihb => simp only [instAt, usedConsts, List.mem_append] at h ⊢; exact h.elim (fun hl => (ihd offset hl).elim (Or.inl ∘ Or.inl) Or.inr) (fun hr => (ihb (offset + 1) hr).elim (Or.inl ∘ Or.inr) Or.inr)
  | forallE dom body ihd ihb => simp only [instAt, usedConsts, List.mem_append] at h ⊢; exact h.elim (fun hl => (ihd offset hl).elim (Or.inl ∘ Or.inl) Or.inr) (fun hr => (ihb (offset + 1) hr).elim (Or.inl ∘ Or.inr) Or.inr)

theorem usedConsts_substLevels (e : SExpr) (pairs : List (Nat × Level)) : (substLevels pairs e).usedConsts = e.usedConsts := by
  induction e with
  | bvar _ => rfl | sort _ => rfl | const _ _ => rfl
  | app _ _ ihf iha => simp only [substLevels, usedConsts, ihf, iha]
  | lam _ _ ihd ihb => simp only [substLevels, usedConsts, ihd, ihb]
  | forallE _ _ ihd ihb => simp only [substLevels, usedConsts, ihd, ihb]
end SExpr

structure Decl where
  name : Nat
  levelParams : List Nat
  ty : SExpr
  val : Option SExpr
  hint : ReducibilityHint
  isTheorem : Bool
deriving DecidableEq, Repr

def Decl.usedConsts (d : Decl) : List Nat :=
  d.ty.usedConsts ++ match d.val with | some v => v.usedConsts | none => []

abbrev Env := List Decl

def lookupDecl (env : Env) (name : Nat) : Option Decl :=
  match env with | [] => none | d :: rest => if d.name == name then some d else lookupDecl rest name

def containsConst (env : Env) (name : Nat) : Bool := (lookupDecl env name).isSome

def EnvClosed (env : Env) : Prop :=
  ∀ c d, lookupDecl env c = some d → ∀ k ∈ d.usedConsts, containsConst env k = true

def EnvPrefix (e1 e2 : Env) : Prop :=
  ∀ c d, lookupDecl e1 c = some d → lookupDecl e2 c = some d

def ConsistentEnvs (e1 e2 : Env) : Prop :=
  ∀ c d1 d2, lookupDecl e1 c = some d1 → lookupDecl e2 c = some d2 → d1 = d2

theorem envPrefix_consistent {e1 e2 : Env} (h : EnvPrefix e1 e2) : ConsistentEnvs e1 e2 := by
  intro c d1 d2 h1 h2; rw [h c d1 h1] at h2; exact Option.some.inj h2

theorem envPrefix_cons {env : Env} {d : Decl} (hf : containsConst env d.name = false) :
    EnvPrefix env (d :: env) := by
  intro c d' h
  have hne : d.name ≠ c := fun heq => by subst heq; simp only [containsConst, h, Option.isSome_some] at hf; exact Bool.noConfusion hf
  simp only [lookupDecl, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, h]

private theorem envClosed_empty : EnvClosed [] := fun _ _ h => nomatch h

theorem envClosed_cons {env : Env} {d : Decl} (hc : EnvClosed env)
    (hf : containsConst env d.name = false) (hd : ∀ k ∈ d.usedConsts, containsConst env k = true) :
    EnvClosed (d :: env) := by
  have hpre : EnvPrefix env (d :: env) := envPrefix_cons hf
  intro c d' h k hk; simp only [lookupDecl] at h
  by_cases heq : d.name = c
  · simp only [heq, beq_self_eq_true, ↓reduceIte] at h; cases h
    have hk' := hd k hk; simp only [containsConst] at hk' ⊢
    cases hlu : lookupDecl env k with | none => simp [hlu] at hk' | some dk => rw [hpre k dk hlu]; rfl
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h
    have hk' := hc c d' h k hk; simp only [containsConst] at hk' ⊢
    cases hlu : lookupDecl env k with | none => simp [hlu] at hk' | some dk => rw [hpre k dk hlu]; rfl

theorem lookup_eq_of_consistent {e1 e2 : Env} {c : Nat}
    (hcon : ConsistentEnvs e1 e2) (h1 : containsConst e1 c = true) (h2 : containsConst e2 c = true) :
    lookupDecl e1 c = lookupDecl e2 c := by
  simp only [containsConst] at h1 h2
  cases hl1 : lookupDecl e1 c with
  | none => simp [hl1] at h1
  | some d1 => cases hl2 : lookupDecl e2 c with | none => simp [hl2] at h2 | some d2 => exact congrArg some (hcon c d1 d2 hl1 hl2)

def isRegularHint : ReducibilityHint → Bool | .regular _ => true | _ => false

def whnfFuel (env : Env) : Nat → SExpr → Option SExpr
  | 0, _ => none
  | n + 1, .app fn arg =>
    match whnfFuel env n fn with
    | some (.lam _ body) => whnfFuel env n (SExpr.instAt 0 arg body)
    | some g => some (.app g arg)
    | none => none
  | n + 1, .const name lvls =>
    match lookupDecl env name with
    | some d =>
      if d.hint != .irreducible && d.levelParams.length == lvls.length then
        match d.val with | some v => whnfFuel env n (SExpr.substLevels (d.levelParams.zip lvls) v) | none => some (.const name lvls)
      else some (.const name lvls)
    | none => some (.const name lvls)
  | _ + 1, other => some other

theorem whnfFuel_preserves_consts (env : Env) (hc : EnvClosed env) (n : Nat) (e r : SExpr)
    (he : ∀ k ∈ e.usedConsts, containsConst env k = true) (hw : whnfFuel env n e = some r) :
    ∀ k ∈ r.usedConsts, containsConst env k = true := by
  induction n generalizing e r with
  | zero => cases hw
  | succ n ih =>
    cases e with
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at he; simp only [whnfFuel] at hw
      cases hwf : whnfFuel env n fn with
      | none => rw [hwf] at hw; cases hw
      | some g =>
        rw [hwf] at hw; have hg := ih fn g (fun k hk => he k (Or.inl hk)) hwf
        cases g with
        | lam dom body =>
          refine ih (SExpr.instAt 0 arg body) r (fun k hk => ?_) hw
          rcases SExpr.mem_usedConsts_instAt body arg 0 k hk with hb | ha
          · exact hg k (by simp [SExpr.usedConsts, hb])
          · exact he k (Or.inr ha)
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ =>
          cases hw; intro k hk; rcases List.mem_append.mp hk with h1 | h2
          · exact hg k h1
          · exact he k (Or.inr h2)
    | const name lvls =>
      simp only [whnfFuel] at hw
      cases hlu : lookupDecl env name with
      | none => rw [hlu] at hw; cases hw; exact he
      | some d =>
        rw [hlu] at hw; dsimp only at hw; split at hw
        · cases hval : d.val with
          | none => rw [hval] at hw; cases hw; exact he
          | some v =>
            rw [hval] at hw
            refine ih _ r (fun k hk => ?_) hw
            rw [SExpr.usedConsts_substLevels] at hk; exact hc name d hlu k (by simp [Decl.usedConsts, hval, hk])
        · cases hw; exact he
    | bvar _ | sort _ | lam _ _ | forallE _ _ => simp only [whnfFuel] at hw; cases hw; exact he

theorem whnfFuel_congr_envs (e1 e2 : Env) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hcon : ConsistentEnvs e1 e2)
    (n : Nat) (e : SExpr) (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true)
    (h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true) :
    whnfFuel e1 n e = whnfFuel e2 n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    cases e with
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2; simp only [whnfFuel]
      have hfeq := ih fn (fun k hk => h1 k (Or.inl hk)) (fun k hk => h2 k (Or.inl hk)); rw [hfeq]
      cases hwf2 : whnfFuel e2 n fn with
      | none => rfl
      | some g =>
        cases g with
        | lam dom body =>
          have hg1 := whnfFuel_preserves_consts e1 hc1 n fn (.lam dom body) (fun k hk => h1 k (Or.inl hk)) (hfeq.trans hwf2)
          have hg2 := whnfFuel_preserves_consts e2 hc2 n fn (.lam dom body) (fun k hk => h2 k (Or.inl hk)) hwf2
          refine ih (SExpr.instAt 0 arg body) (fun k hk => ?_) (fun k hk => ?_)
          · rcases SExpr.mem_usedConsts_instAt body arg 0 k hk with hb | ha
            · exact hg1 k (by simp [SExpr.usedConsts, hb])
            · exact h1 k (Or.inr ha)
          · rcases SExpr.mem_usedConsts_instAt body arg 0 k hk with hb | ha
            · exact hg2 k (by simp [SExpr.usedConsts, hb])
            · exact h2 k (Or.inr ha)
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rfl
    | const name lvls =>
      have hlu := lookup_eq_of_consistent hcon (h1 name (by simp [SExpr.usedConsts])) (h2 name (by simp [SExpr.usedConsts]))
      simp only [whnfFuel, hlu]
      cases hl2 : lookupDecl e2 name with
      | none => rfl
      | some d =>
        have hl1 := hlu.trans hl2; dsimp only; split
        · cases hval : d.val with
          | none => rfl
          | some v =>
            refine ih (SExpr.substLevels (d.levelParams.zip lvls) v) (fun k hk => ?_) (fun k hk => ?_)
            · rw [SExpr.usedConsts_substLevels] at hk; exact hc1 name d hl1 k (by simp [Decl.usedConsts, hval, hk])
            · rw [SExpr.usedConsts_substLevels] at hk; exact hc2 name d hl2 k (by simp [Decl.usedConsts, hval, hk])
        · rfl
    | bvar _ | sort _ | lam _ _ | forallE _ _ => rfl

theorem whnfFuel_mono_prefix (e1 e2 : Env) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2)
    (n : Nat) (e : SExpr) (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) :
    whnfFuel e2 n e = whnfFuel e1 n e := by
  have h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true := fun k hk => by
    have hk1 := h1 k hk; simp only [containsConst] at hk1 ⊢
    cases hlu : lookupDecl e1 k with | none => simp [hlu] at hk1 | some d => rw [hpre k d hlu]; rfl
  exact (whnfFuel_congr_envs e1 e2 hc1 hc2 (envPrefix_consistent hpre) n e h1 h2).symm

def isDefEqUnfolded (env : Env) : Nat → SExpr → SExpr → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    decide (a = b) ||
      match whnfFuel env (n + 1) a, whnfFuel env (n + 1) b with
      | some (.sort u), some (.sort v) => decide (u.normalize = v.normalize)
      | some x, some y => decide (x = y)
      | _, _ => false

theorem isDefEqUnfolded_symm (env : Env) (n : Nat) (a b : SExpr) :
    isDefEqUnfolded env n a b = isDefEqUnfolded env n b a := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [isDefEqUnfolded]
    cases whnfFuel env (n + 1) a with
    | none =>
      cases whnfFuel env (n + 1) b <;> simp [eq_comm]
    | some x =>
      cases whnfFuel env (n + 1) b with
      | none => simp [eq_comm]
      | some y =>
        cases x <;> cases y <;> simp [eq_comm]

theorem isDefEqUnfolded_congr_envs (e1 e2 : Env)
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hcon : ConsistentEnvs e1 e2)
    (n : Nat) (a b : SExpr)
    (ha1 : ∀ k ∈ a.usedConsts, containsConst e1 k = true)
    (ha2 : ∀ k ∈ a.usedConsts, containsConst e2 k = true)
    (hb1 : ∀ k ∈ b.usedConsts, containsConst e1 k = true)
    (hb2 : ∀ k ∈ b.usedConsts, containsConst e2 k = true) :
    isDefEqUnfolded e1 n a b = isDefEqUnfolded e2 n a b := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [isDefEqUnfolded,
      whnfFuel_congr_envs e1 e2 hc1 hc2 hcon (n + 1) a ha1 ha2,
      whnfFuel_congr_envs e1 e2 hc1 hc2 hcon (n + 1) b hb1 hb2]

def specArgs? (env : Env) (a b : SExpr) : Option (SExpr × SExpr) :=
  match a, b with
  | .app (.const c1 ls1) x, .app (.const c2 ls2) y =>
    if c1 == c2 && ls1.map Level.normalize == ls2.map Level.normalize then
      match lookupDecl env c1 with
      | some d =>
        if isRegularHint d.hint && d.levelParams.length == ls1.length && d.val.isSome then
          some (x, y)
        else none
      | none => none
    else none
  | _, _ => none

def specAttempt (env : Env) (specBudget : Nat) (a b : SExpr) : Bool :=
  match specArgs? env a b with
  | some (x, y) => isDefEqUnfolded env specBudget x y
  | none => false

theorem specAttempt_symm (env : Env) (specBudget : Nat) (a b : SExpr) :
    specAttempt env specBudget a b = specAttempt env specBudget b a := by
  cases a with
  | app fa xa =>
    cases fa with
    | const c1 ls1 =>
      cases b with
      | app fb xb =>
        cases fb with
        | const c2 ls2 =>
          simp only [specAttempt, specArgs?]
          by_cases hc : c1 = c2
          · subst hc
            by_cases hl : ls1.map Level.normalize = ls2.map Level.normalize
            · have hlen : ls1.length = ls2.length := by have := congrArg List.length hl; simp only [List.length_map] at this; exact this
              rw [hl]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hlen]
              cases lookupDecl env c1 with
              | none => rfl
              | some d =>
                dsimp only
                by_cases hreg : (isRegularHint d.hint && d.levelParams.length == ls2.length && d.val.isSome) = true
                · simp only [hreg, ↓reduceIte]; exact isDefEqUnfolded_symm env specBudget xa xb
                · simp only [Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte]
            · simp only [beq_self_eq_true, beq_false_of_ne hl, beq_false_of_ne (Ne.symm hl), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · simp only [beq_false_of_ne hc, beq_false_of_ne (Ne.symm hc), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rfl
      | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rfl
    | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => cases b with | app fb _ => cases fb <;> rfl | _ => rfl
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => cases b with | app fb _ => cases fb <;> rfl | _ => rfl

def isDefEqNoCache (env : Env) (fuel specBudget : Nat) (a b : SExpr) : Bool :=
  if fuel = 0 then false else if a = b then true else if specAttempt env specBudget a b then true else isDefEqUnfolded env fuel a b

def pairInCache (cache : List (SExpr × SExpr)) (a b : SExpr) : Bool :=
  cache.contains (a, b) || cache.contains (b, a)

def isDefEqWithSpecCache (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr) : Bool × List (SExpr × SExpr) :=
  if fuel = 0 then (false, cache)
  else if a = b then (true, cache)
  else match specArgs? env a b with
    | some (x, y) =>
      if pairInCache cache a b then (isDefEqUnfolded env fuel a b, cache)
      else if isDefEqUnfolded env specBudget x y then (true, cache)
      else (isDefEqUnfolded env fuel a b, (a, b) :: cache)
    | none => (isDefEqUnfolded env fuel a b, cache)

def SpecCacheValid (env : Env) (specBudget : Nat) (cache : List (SExpr × SExpr)) : Prop :=
  ∀ p q, (p, q) ∈ cache → specAttempt env specBudget p q = false

def SpecCacheClosed (env : Env) (cache : List (SExpr × SExpr)) : Prop :=
  ∀ p q, (p, q) ∈ cache → (∀ k ∈ p.usedConsts, containsConst env k = true) ∧ (∀ k ∈ q.usedConsts, containsConst env k = true)

theorem spec_cache_preserves_verdict (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr) (hv : SpecCacheValid env specBudget cache) :
    (isDefEqWithSpecCache env fuel specBudget cache a b).1 = isDefEqNoCache env fuel specBudget a b ∧
    SpecCacheValid env specBudget (isDefEqWithSpecCache env fuel specBudget cache a b).2 := by
  unfold isDefEqWithSpecCache isDefEqNoCache
  by_cases hf : fuel = 0
  · simp only [hf, ↓reduceIte]; exact ⟨trivial, hv⟩
  · simp only [hf, ↓reduceIte]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; exact ⟨trivial, hv⟩
    · simp only [hab, ↓reduceIte]; unfold specAttempt
      cases hsp : specArgs? env a b with
      | none => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hv⟩
      | some xy =>
        rcases xy with ⟨x, y⟩
        by_cases hmem : pairInCache cache a b = true
        · simp only [hmem, ↓reduceIte]
          have hfail : specAttempt env specBudget a b = false := by
            simp only [pairInCache, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmem
            exact hmem.elim (hv a b) (fun h2 => by rw [specAttempt_symm]; exact hv b a h2)
          simp only [specAttempt, hsp] at hfail; simp only [hfail, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hv⟩
        · simp only [Bool.eq_false_iff.mpr hmem, Bool.false_eq_true, ↓reduceIte]
          by_cases hxy : isDefEqUnfolded env specBudget x y = true
          · simp only [hxy, ↓reduceIte]; exact ⟨trivial, hv⟩
          · have hxyf := Bool.eq_false_iff.mpr hxy
            simp only [hxyf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, fun p q hpq => ?_⟩
            rcases List.mem_cons.mp hpq with heq | hrest
            · cases heq; simp only [specAttempt, hsp, hxyf]
            · exact hv p q hrest

theorem spec_failure_never_poisons_fallback (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr) (hfuel : fuel ≠ 0) (hfallback : isDefEqUnfolded env fuel a b = true) :
    (isDefEqWithSpecCache env fuel specBudget cache a b).1 = true := by
  unfold isDefEqWithSpecCache; simp only [hfuel, ↓reduceIte]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
  · simp only [hab, ↓reduceIte]
    cases specArgs? env a b with
    | none => exact hfallback
    | some xy =>
      by_cases hmem : pairInCache cache a b = true
      · simp only [hmem, ↓reduceIte, hfallback]
      · simp only [Bool.eq_false_iff.mpr hmem, Bool.false_eq_true, ↓reduceIte]
        cases isDefEqUnfolded env specBudget xy.1 xy.2 <;> simp [hfallback]

theorem spec_cache_only_short_circuits_speculation (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr) (hfuel : fuel ≠ 0) (hab : a ≠ b) (hmem : pairInCache cache a b = true) :
    (isDefEqWithSpecCache env fuel specBudget cache a b).1 = isDefEqUnfolded env fuel a b := by
  unfold isDefEqWithSpecCache; simp only [hfuel, hab, ↓reduceIte]
  cases specArgs? env a b with | none => rfl | some _ => simp only [hmem, ↓reduceIte]

inductive SConvertible (env : Env) : SExpr → SExpr → Prop where
  | refl (e : SExpr) : SConvertible env e e
  | symm {a b : SExpr} : SConvertible env a b → SConvertible env b a
  | trans {a b c : SExpr} : SConvertible env a b → SConvertible env b c → SConvertible env a c
  | sortNorm {u v : Level} : u.normalize = v.normalize → SConvertible env (.sort u) (.sort v)
  | constNorm {c : Nat} {ls1 ls2 : List Level} : ls1.map Level.normalize = ls2.map Level.normalize → SConvertible env (.const c ls1) (.const c ls2)
  | appCongr {f g a b : SExpr} : SConvertible env f g → SConvertible env a b → SConvertible env (.app f a) (.app g b)
  | beta (dom body arg : SExpr) : SConvertible env (.app (.lam dom body) arg) (SExpr.instAt 0 arg body)
  | delta {c : Nat} {ls : List Level} {d : Decl} {v : SExpr} :
    lookupDecl env c = some d → d.hint ≠ .irreducible → d.levelParams.length = ls.length → d.val = some v →
    SConvertible env (.const c ls) (SExpr.substLevels (d.levelParams.zip ls) v)

theorem whnfFuel_sound (env : Env) (n : Nat) (e r : SExpr) (hw : whnfFuel env n e = some r) : SConvertible env e r := by
  induction n generalizing e r with
  | zero => cases hw
  | succ n ih =>
    cases e with
    | app fn arg =>
      simp only [whnfFuel] at hw
      cases hwf : whnfFuel env n fn with
      | none => rw [hwf] at hw; cases hw
      | some g =>
        rw [hwf] at hw; have hfg := ih fn g hwf
        cases g with
        | lam dom body => exact .trans (.appCongr hfg (.refl arg)) (.trans (.beta dom body arg) (ih _ r hw))
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => cases hw; exact .appCongr hfg (.refl arg)
    | const name lvls =>
      simp only [whnfFuel] at hw
      cases hlu : lookupDecl env name with
      | none => rw [hlu] at hw; cases hw; exact .refl _
      | some d =>
        rw [hlu] at hw; dsimp only at hw
        by_cases hcond : (d.hint != .irreducible && d.levelParams.length == lvls.length) = true
        · simp only [hcond, ↓reduceIte] at hw; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
          cases hval : d.val with
          | none => rw [hval] at hw; cases hw; exact .refl _
          | some v => rw [hval] at hw; exact .trans (.delta hlu hcond.1 hcond.2 hval) (ih _ r hw)
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hw; cases hw; exact .refl _
    | bvar _ | sort _ | lam _ _ | forallE _ _ => simp only [whnfFuel] at hw; cases hw; exact .refl _

theorem isDefEqUnfolded_sound (env : Env) (n : Nat) (a b : SExpr) (h : isDefEqUnfolded env n a b = true) : SConvertible env a b := by
  cases n with
  | zero => exact Bool.noConfusion h
  | succ n =>
    simp only [isDefEqUnfolded, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with heq | hred
    · subst heq; exact .refl _
    · cases ha : whnfFuel env (n + 1) a with
      | none => rw [ha] at hred; exact Bool.noConfusion hred
      | some x =>
        rw [ha] at hred
        cases hb : whnfFuel env (n + 1) b with
        | none => rw [hb] at hred; cases x <;> exact Bool.noConfusion hred
        | some y =>
          rw [hb] at hred; have hax := whnfFuel_sound env (n + 1) a x ha; have hby := whnfFuel_sound env (n + 1) b y hb
          cases x with
          | sort u =>
            cases y with
            | sort v => exact .trans hax (.trans (.sortNorm (of_decide_eq_true hred)) (.symm hby))
            | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => exact nomatch (of_decide_eq_true hred)
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
            have hxy := of_decide_eq_true hred; subst hxy; exact .trans hax (.symm hby)

theorem spec_cache_sound_wrt_convertible (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr) (h : (isDefEqWithSpecCache env fuel specBudget cache a b).1 = true) :
    SConvertible env a b := by
  unfold isDefEqWithSpecCache at h
  by_cases hf : fuel = 0
  · simp only [hf, ↓reduceIte] at h; exact Bool.noConfusion h
  · simp only [hf, ↓reduceIte] at h
    by_cases hab : a = b
    · subst hab; exact .refl _
    · simp only [hab, ↓reduceIte] at h
      cases hsp : specArgs? env a b with
      | none => rw [hsp] at h; exact isDefEqUnfolded_sound env fuel a b h
      | some xy =>
        rw [hsp] at h; rcases xy with ⟨x, y⟩
        by_cases hmem : pairInCache cache a b = true
        · simp only [hmem, ↓reduceIte] at h; exact isDefEqUnfolded_sound env fuel a b h
        · simp only [Bool.eq_false_iff.mpr hmem, Bool.false_eq_true, ↓reduceIte] at h
          cases hxy : isDefEqUnfolded env specBudget x y with
          | false => simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h; exact isDefEqUnfolded_sound env fuel a b h
          | true =>
            cases a with
            | app fa xa =>
              cases fa with
              | const c1 ls1 =>
                cases b with
                | app fb xb =>
                  cases fb with
                  | const c2 ls2 =>
                    simp only [specArgs?] at hsp
                    split at hsp
                    · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      cases hlu : lookupDecl env c1 with
                      | none => rw [hlu] at hsp; cases hsp
                      | some d =>
                        rw [hlu] at hsp; dsimp only at hsp
                        split at hsp
                        · cases hsp; rcases hcond with ⟨hc, hl⟩; subst hc
                          exact .appCongr (.constNorm hl) (isDefEqUnfolded_sound env specBudget x y hxy)
                        · cases hsp
                    · cases hsp
                  | _ => cases hsp
                | _ => cases hsp
              | _ => cases hsp
            | _ => cases hsp

theorem specCacheValid_mono_prefix (e1 e2 : Env) (specBudget : Nat) (cache : List (SExpr × SExpr))
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2)
    (hv : SpecCacheValid e1 specBudget cache) (hcl : SpecCacheClosed e1 cache) :
    SpecCacheValid e2 specBudget cache ∧ SpecCacheClosed e2 cache := by
  have hcon := envPrefix_consistent hpre
  have liftConst : ∀ k, containsConst e1 k = true → containsConst e2 k = true := fun k hk => by
    simp only [containsConst] at hk ⊢; cases hl : lookupDecl e1 k with | none => simp [hl] at hk | some d => rw [hpre k d hl]; rfl
  refine ⟨fun p q hpq => ?_, fun p q hpq => ⟨fun k hk => liftConst k ((hcl p q hpq).1 k hk), fun k hk => liftConst k ((hcl p q hpq).2 k hk)⟩⟩
  have hfail := hv p q hpq; obtain ⟨hp1, hq1⟩ := hcl p q hpq
  cases p with
  | app fp xp =>
    cases fp with
    | const c1 ls1 =>
      cases q with
      | app fq xq =>
        cases fq with
        | const c2 ls2 =>
          have hc1in : containsConst e1 c1 = true := hp1 c1 (by simp [SExpr.usedConsts])
          have hlueq := lookup_eq_of_consistent hcon hc1in (liftConst c1 hc1in)
          simp only [specAttempt, specArgs?, ← hlueq] at hfail ⊢
          by_cases hcond : (c1 == c2 && ls1.map Level.normalize == ls2.map Level.normalize) = true
          · simp only [hcond, ↓reduceIte] at hfail ⊢
            cases hlu : lookupDecl e1 c1 with
            | none => rfl
            | some d =>
              rw [hlu] at hfail; dsimp only at hfail ⊢
              by_cases hreg : (isRegularHint d.hint && d.levelParams.length == ls1.length && d.val.isSome) = true
              · simp only [hreg, ↓reduceIte] at hfail ⊢
                rw [← isDefEqUnfolded_congr_envs e1 e2 hc1 hc2 hcon specBudget xp xq
                  (fun k hk => hp1 k (by simp [SExpr.usedConsts, hk])) (fun k hk => liftConst k (hp1 k (by simp [SExpr.usedConsts, hk])))
                  (fun k hk => hq1 k (by simp [SExpr.usedConsts, hk])) (fun k hk => liftConst k (hq1 k (by simp [SExpr.usedConsts, hk])))]
                exact hfail
              · simp only [Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem isDefEqNoCache_symm (env : Env) (fuel specBudget : Nat) (a b : SExpr) :
    isDefEqNoCache env fuel specBudget a b = isDefEqNoCache env fuel specBudget b a := by
  unfold isDefEqNoCache
  by_cases hf : fuel = 0
  · simp only [hf, ↓reduceIte]
  · simp only [hf, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
    · simp only [hab, Ne.symm hab, ↓reduceIte, specAttempt_symm env specBudget a b, isDefEqUnfolded_symm env fuel a b]

def idBound : Nat := 4294967296
def pairKey (a b : Nat) : Nat := a * idBound + b
def finalUnequalKey (a b : Nat) : Nat := pairKey (min a b) (max a b)
def specUnequalKey (a b : Nat) : Nat := pairKey (max a b) (min a b)
def isFinalKey (k : Nat) : Bool := decide (k / idBound < k % idBound)
def isSpecKey (k : Nat) : Bool := decide (k % idBound < k / idBound)

theorem pairKey_injective (a1 b1 a2 b2 : Nat) (hb1 : b1 < idBound) (hb2 : b2 < idBound)
    (heq : pairKey a1 b1 = pairKey a2 b2) : a1 = a2 ∧ b1 = b2 := by
  simp only [pairKey, idBound] at heq hb1 hb2; omega

theorem finalUnequalKey_symm (a b : Nat) : finalUnequalKey a b = finalUnequalKey b a := by
  unfold finalUnequalKey; rw [Nat.min_comm, Nat.max_comm]

theorem specUnequalKey_symm (a b : Nat) : specUnequalKey a b = specUnequalKey b a := by
  unfold specUnequalKey; rw [Nat.min_comm, Nat.max_comm]

theorem finalUnequalKey_eq_iff (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) :
    finalUnequalKey a b = finalUnequalKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [finalUnequalKey, pairKey, idBound] at ha hb hc hd ⊢; constructor <;> intro h <;> omega

theorem specUnequalKey_eq_iff (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) :
    specUnequalKey a b = specUnequalKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [specUnequalKey, pairKey, idBound] at ha hb hc hd ⊢; constructor <;> intro h <;> omega

theorem final_spec_key_disjoint (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : a ≠ b) :
    (finalUnequalKey a b == specUnequalKey c d) = false := by
  rw [beq_eq_false_iff_ne]; simp only [finalUnequalKey, specUnequalKey, pairKey, idBound] at ha hb hc hd ⊢; omega

theorem spec_final_key_disjoint (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : c ≠ d) :
    (finalUnequalKey a b == specUnequalKey c d) = false := by
  rw [beq_eq_false_iff_ne]; simp only [finalUnequalKey, specUnequalKey, pairKey, idBound] at ha hb hc hd ⊢; omega

theorem isFinalKey_finalUnequalKey (a b : Nat) (ha : a < idBound) (hb : b < idBound) (hne : a ≠ b) :
    isFinalKey (finalUnequalKey a b) = true := by
  unfold isFinalKey; rw [decide_eq_true_eq]; simp only [finalUnequalKey, pairKey, idBound] at ha hb ⊢; omega

theorem isSpecKey_specUnequalKey (a b : Nat) (ha : a < idBound) (hb : b < idBound) (hne : a ≠ b) :
    isSpecKey (specUnequalKey a b) = true := by
  unfold isSpecKey; rw [decide_eq_true_eq]; simp only [specUnequalKey, pairKey, idBound] at ha hb ⊢; omega

theorem final_spec_partition_disjoint (k : Nat) (h : isFinalKey k = true) : isSpecKey k = false := by
  unfold isFinalKey at h; rw [decide_eq_true_eq] at h; unfold isSpecKey; rw [decide_eq_false_iff_not]; omega

theorem spec_write_never_poisons_final_lookup (unequal : List Nat) (a b c d : Nat)
    (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : a ≠ b) :
    (specUnequalKey c d :: unequal).contains (finalUnequalKey a b) = unequal.contains (finalUnequalKey a b) := by
  simp only [List.contains_cons, final_spec_key_disjoint a b c d ha hb hc hd hne, Bool.false_or]

theorem final_write_never_poisons_spec_lookup (unequal : List Nat) (a b c d : Nat)
    (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : c ≠ d) :
    (finalUnequalKey a b :: unequal).contains (specUnequalKey c d) = unequal.contains (specUnequalKey c d) := by
  have hne' : (specUnequalKey c d == finalUnequalKey a b) = false :=
    beq_false_of_ne (Ne.symm (beq_eq_false_iff_ne.mp (spec_final_key_disjoint a b c d ha hb hc hd hne)))
  simp only [List.contains_cons, hne', Bool.false_or]

structure ArenaIds where
  idOf : SExpr → Option Nat
  bound : ∀ e i, idOf e = some i → i < idBound
  inj : ∀ e1 e2 i, idOf e1 = some i → idOf e2 = some i → e1 = e2

structure SharedDefEqCache where
  equal : List Nat
  unequal : List Nat
deriving DecidableEq, Repr

def SharedDefEqCache.empty : SharedDefEqCache := { equal := [], unequal := [] }

def isDefEqWithSharedCache (ids : ArenaIds) (env : Env) (fuel specBudget : Nat)
    (cache : SharedDefEqCache) (a b : SExpr) : Bool × SharedDefEqCache :=
  if fuel = 0 then (false, cache)
  else if a = b then (true, cache)
  else match ids.idOf a, ids.idOf b with
    | some ia, some ib =>
      let finalKey := finalUnequalKey ia ib
      if cache.equal.contains finalKey then (true, cache)
      else if cache.unequal.contains finalKey then (false, cache)
      else match specArgs? env a b with
        | some (x, y) =>
          let specKey := specUnequalKey ia ib
          if cache.unequal.contains specKey then
            let res := isDefEqUnfolded env fuel a b
            (res, if res then { cache with equal := finalKey :: cache.equal } else { cache with unequal := finalKey :: cache.unequal })
          else if isDefEqUnfolded env specBudget x y then
            (true, { cache with equal := finalKey :: cache.equal })
          else
            let unequalWithSpec := specKey :: cache.unequal
            let res := isDefEqUnfolded env fuel a b
            (res, if res then { equal := finalKey :: cache.equal, unequal := unequalWithSpec } else { equal := cache.equal, unequal := finalKey :: unequalWithSpec })
        | none =>
          let res := isDefEqUnfolded env fuel a b
          (res, if res then { cache with equal := finalKey :: cache.equal } else { cache with unequal := finalKey :: cache.unequal })
    | _, _ => (isDefEqNoCache env fuel specBudget a b, cache)

def SharedDefEqCacheValid (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) (cache : SharedDefEqCache) : Prop :=
  (∀ k ∈ cache.equal, ∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = finalUnequalKey ip iq ∧ isDefEqNoCache env fuel specBudget p q = true) ∧
  (∀ k ∈ cache.unequal,
    (∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = finalUnequalKey ip iq ∧ isDefEqNoCache env fuel specBudget p q = false) ∨
    (∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = specUnequalKey ip iq ∧ specAttempt env specBudget p q = false))

theorem sharedDefEqCacheValid_empty (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) :
    SharedDefEqCacheValid ids env fuel specBudget SharedDefEqCache.empty :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem shared_final_hit_eq (ids : ArenaIds) (env : Env) (fuel specBudget : Nat)
    (a b : SExpr) (ia ib : Nat) (ha : ids.idOf a = some ia) (hb : ids.idOf b = some ib)
    (p q : SExpr) (ip iq : Nat) (hp : ids.idOf p = some ip) (hq : ids.idOf q = some iq)
    (hkey : finalUnequalKey ia ib = finalUnequalKey ip iq) :
    isDefEqNoCache env fuel specBudget a b = isDefEqNoCache env fuel specBudget p q := by
  rcases (finalUnequalKey_eq_iff ia ib ip iq (ids.bound a ia ha) (ids.bound b ib hb) (ids.bound p ip hp) (ids.bound q iq hq)).mp hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ids.inj a p ia ha hp, ids.inj b q ib hb hq]
  · rw [ids.inj a q ia ha hq, ids.inj b p ib hb hp, isDefEqNoCache_symm]

private theorem shared_spec_hit_eq (ids : ArenaIds) (env : Env) (specBudget : Nat)
    (a b : SExpr) (ia ib : Nat) (ha : ids.idOf a = some ia) (hb : ids.idOf b = some ib)
    (p q : SExpr) (ip iq : Nat) (hp : ids.idOf p = some ip) (hq : ids.idOf q = some iq)
    (hkey : specUnequalKey ia ib = specUnequalKey ip iq) :
    specAttempt env specBudget a b = specAttempt env specBudget p q := by
  rcases (specUnequalKey_eq_iff ia ib ip iq (ids.bound a ia ha) (ids.bound b ib hb) (ids.bound p ip hp) (ids.bound q iq hq)).mp hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ids.inj a p ia ha hp, ids.inj b q ib hb hq]
  · rw [ids.inj a q ia ha hq, ids.inj b p ib hb hp, specAttempt_symm]

private theorem recordFinal_valid (ids : ArenaIds) (env : Env) (fuel specBudget : Nat)
    (equal unequal : List Nat) (a b : SExpr) (ia ib : Nat) (ha : ids.idOf a = some ia) (hb : ids.idOf b = some ib) (hneId : ia ≠ ib)
    (heqV : ∀ k ∈ equal, ∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = finalUnequalKey ip iq ∧ isDefEqNoCache env fuel specBudget p q = true)
    (huneqV : ∀ k ∈ unequal,
      (∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = finalUnequalKey ip iq ∧ isDefEqNoCache env fuel specBudget p q = false) ∨
      (∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = specUnequalKey ip iq ∧ specAttempt env specBudget p q = false))
    (hnoCache : isDefEqNoCache env fuel specBudget a b = isDefEqUnfolded env fuel a b) :
    let res := isDefEqUnfolded env fuel a b
    let finalKey := finalUnequalKey ia ib
    res = isDefEqNoCache env fuel specBudget a b ∧
    SharedDefEqCacheValid ids env fuel specBudget
      (if res then { equal := finalKey :: equal, unequal := unequal } else { equal := equal, unequal := finalKey :: unequal }) := by
  dsimp only
  cases hres : isDefEqUnfolded env fuel a b with
  | true =>
    simp only [↓reduceIte, hnoCache, hres]
    refine ⟨trivial, fun k hk => ?_, huneqV⟩
    rcases List.mem_cons.mp hk with rfl | hrest
    · exact ⟨a, b, ia, ib, ha, hb, hneId, rfl, hnoCache.trans hres⟩
    · exact heqV k hrest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hnoCache, hres]
    refine ⟨trivial, heqV, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hrest
    · exact Or.inl ⟨a, b, ia, ib, ha, hb, hneId, rfl, hnoCache.trans hres⟩
    · exact huneqV k hrest

theorem shared_unequal_cache_preserves_verdict (ids : ArenaIds) (env : Env)
    (fuel specBudget : Nat) (cache : SharedDefEqCache) (a b : SExpr) (hv : SharedDefEqCacheValid ids env fuel specBudget cache) :
    (isDefEqWithSharedCache ids env fuel specBudget cache a b).1 = isDefEqNoCache env fuel specBudget a b ∧
    SharedDefEqCacheValid ids env fuel specBudget (isDefEqWithSharedCache ids env fuel specBudget cache a b).2 := by
  rcases hv with ⟨heqV, huneqV⟩; have hvFull : SharedDefEqCacheValid ids env fuel specBudget cache := ⟨heqV, huneqV⟩
  unfold isDefEqWithSharedCache
  by_cases hf : fuel = 0
  · subst hf; simp only [↓reduceIte, isDefEqNoCache]; exact ⟨trivial, hvFull⟩
  · simp only [hf, ↓reduceIte]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, isDefEqNoCache, hf]; exact ⟨trivial, hvFull⟩
    · simp only [hab, ↓reduceIte]
      cases ha : ids.idOf a with
      | none => exact ⟨rfl, hvFull⟩
      | some ia =>
        cases hb : ids.idOf b with
        | none => exact ⟨rfl, hvFull⟩
        | some ib =>
          dsimp only; have hneId : ia ≠ ib := fun h => hab (ids.inj a b ia ha (h ▸ hb))
          have hiaB := ids.bound a ia ha; have hibB := ids.bound b ib hb
          by_cases hhitEq : cache.equal.contains (finalUnequalKey ia ib) = true
          · simp only [hhitEq, ↓reduceIte]
            obtain ⟨p, q, ip, iq, hp, hq, _, hkey, htrue⟩ := heqV _ (by simpa [List.contains_eq_mem] using hhitEq)
            rw [shared_final_hit_eq ids env fuel specBudget a b ia ib ha hb p q ip iq hp hq hkey, htrue]; exact ⟨rfl, hvFull⟩
          · simp only [Bool.eq_false_iff.mpr hhitEq, Bool.false_eq_true, ↓reduceIte]
            by_cases hhitUneq : cache.unequal.contains (finalUnequalKey ia ib) = true
            · simp only [hhitUneq, ↓reduceIte]
              rcases huneqV _ (by simpa [List.contains_eq_mem] using hhitUneq) with
                ⟨p, q, ip, iq, hp, hq, _, hkey, hfalse⟩ | ⟨p, q, ip, iq, hp, hq, _, hkey, _⟩
              · rw [shared_final_hit_eq ids env fuel specBudget a b ia ib ha hb p q ip iq hp hq hkey, hfalse]; exact ⟨rfl, hvFull⟩
              · exact False.elim ((beq_eq_false_iff_ne.mp (final_spec_key_disjoint ia ib ip iq hiaB hibB (ids.bound p ip hp) (ids.bound q iq hq) hneId)) hkey)
            · simp only [Bool.eq_false_iff.mpr hhitUneq, Bool.false_eq_true, ↓reduceIte]
              cases hsp : specArgs? env a b with
              | none =>
                exact recordFinal_valid ids env fuel specBudget cache.equal cache.unequal a b ia ib ha hb hneId heqV huneqV
                  (by simp only [isDefEqNoCache, hf, hab, specAttempt, hsp, Bool.false_eq_true, ↓reduceIte])
              | some xy =>
                rcases xy with ⟨x, y⟩; dsimp only
                by_cases hhitSpec : cache.unequal.contains (specUnequalKey ia ib) = true
                · simp only [hhitSpec, ↓reduceIte]
                  have hspecFail : specAttempt env specBudget a b = false := by
                    rcases huneqV _ (by simpa [List.contains_eq_mem] using hhitSpec) with
                      ⟨p, q, ip, iq, hp, hq, _, hkey, _⟩ | ⟨p, q, ip, iq, hp, hq, _, hkey, hfail⟩
                    · exact False.elim ((beq_eq_false_iff_ne.mp (spec_final_key_disjoint ip iq ia ib (ids.bound p ip hp) (ids.bound q iq hq) hiaB hibB hneId)) hkey.symm)
                    · rw [shared_spec_hit_eq ids env specBudget a b ia ib ha hb p q ip iq hp hq hkey]; exact hfail
                  exact recordFinal_valid ids env fuel specBudget cache.equal cache.unequal a b ia ib ha hb hneId heqV huneqV
                    (by simp only [isDefEqNoCache, hf, hab, hspecFail, Bool.false_eq_true, ↓reduceIte])
                · simp only [Bool.eq_false_iff.mpr hhitSpec, Bool.false_eq_true, ↓reduceIte]
                  by_cases hxy : isDefEqUnfolded env specBudget x y = true
                  · simp only [hxy, ↓reduceIte]
                    have hnoCache : isDefEqNoCache env fuel specBudget a b = true := by simp only [isDefEqNoCache, hf, hab, specAttempt, hsp, hxy, ↓reduceIte]
                    rw [hnoCache]; refine ⟨rfl, fun k hk => ?_, huneqV⟩
                    rcases List.mem_cons.mp hk with rfl | hrest
                    · exact ⟨a, b, ia, ib, ha, hb, hneId, rfl, hnoCache⟩
                    · exact heqV k hrest
                  · have hxyF := Bool.eq_false_iff.mpr hxy
                    have hspecFail : specAttempt env specBudget a b = false := by simp only [specAttempt, hsp, hxyF]
                    simp only [hxyF, Bool.false_eq_true, ↓reduceIte]
                    refine recordFinal_valid ids env fuel specBudget cache.equal (specUnequalKey ia ib :: cache.unequal) a b ia ib ha hb hneId heqV
                      (fun k hk => ?_) (by simp only [isDefEqNoCache, hf, hab, hspecFail, Bool.false_eq_true, ↓reduceIte])
                    rcases List.mem_cons.mp hk with rfl | hrest
                    · exact Or.inr ⟨a, b, ia, ib, ha, hb, hneId, rfl, hspecFail⟩
                    · exact huneqV k hrest

theorem shared_unequal_refines_spec_cache (ids : ArenaIds) (env : Env)
    (fuel specBudget : Nat) (shared : SharedDefEqCache) (spec : List (SExpr × SExpr)) (a b : SExpr)
    (hsh : SharedDefEqCacheValid ids env fuel specBudget shared) (hsp : SpecCacheValid env specBudget spec) :
    (isDefEqWithSharedCache ids env fuel specBudget shared a b).1 = (isDefEqWithSpecCache env fuel specBudget spec a b).1 := by
  rw [(shared_unequal_cache_preserves_verdict ids env fuel specBudget shared a b hsh).1,
    (spec_cache_preserves_verdict env fuel specBudget spec a b hsp).1]

theorem shared_spec_write_never_poisons_verdict (ids : ArenaIds) (env : Env)
    (fuel specBudget : Nat) (cache : SharedDefEqCache) (a b c d : SExpr) (ic id' : Nat)
    (hv : SharedDefEqCacheValid ids env fuel specBudget cache) (hc : ids.idOf c = some ic) (hd : ids.idOf d = some id')
    (hcd : c ≠ d) (hfail : specAttempt env specBudget c d = false) :
    (isDefEqWithSharedCache ids env fuel specBudget { cache with unequal := specUnequalKey ic id' :: cache.unequal } a b).1 =
      isDefEqNoCache env fuel specBudget a b := by
  have hneId : ic ≠ id' := fun h => hcd (ids.inj c d ic hc (h ▸ hd))
  have hv' : SharedDefEqCacheValid ids env fuel specBudget { cache with unequal := specUnequalKey ic id' :: cache.unequal } := by
    refine ⟨hv.1, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hrest
    · exact Or.inr ⟨c, d, ic, id', hc, hd, hneId, rfl, hfail⟩
    · exact hv.2 k hrest
  exact (shared_unequal_cache_preserves_verdict ids env fuel specBudget _ a b hv').1

theorem shared_unequal_sound_wrt_convertible (ids : ArenaIds) (env : Env)
    (fuel specBudget : Nat) (cache : SharedDefEqCache) (a b : SExpr)
    (hv : SharedDefEqCacheValid ids env fuel specBudget cache) (h : (isDefEqWithSharedCache ids env fuel specBudget cache a b).1 = true) :
    SConvertible env a b := by
  rw [shared_unequal_refines_spec_cache ids env fuel specBudget cache [] a b hv (fun _ _ hm => nomatch hm)] at h
  exact spec_cache_sound_wrt_convertible env fuel specBudget [] a b h

def lookupWhnf (wcache : List (SExpr × SExpr)) (e : SExpr) : Option SExpr :=
  match wcache with | [] => none | (k, v) :: rest => if k == e then some v else lookupWhnf rest e

def whnfWithCache (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) (e : SExpr) : Option SExpr :=
  match lookupWhnf wcache e with | some r => some r | none => whnfFuel env F e

def WhnfCacheSound (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) : Prop :=
  ∀ e r, (e, r) ∈ wcache → whnfFuel env F e = some r

theorem lookupWhnf_mem (wcache : List (SExpr × SExpr)) (e r : SExpr) (h : lookupWhnf wcache e = some r) : (e, r) ∈ wcache := by
  induction wcache with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨k, v⟩; simp only [lookupWhnf] at h
    by_cases hke : k = e
    · subst hke; simp only [beq_self_eq_true, ↓reduceIte] at h; cases h; exact List.mem_cons_self
    · simp only [beq_false_of_ne hke, Bool.false_eq_true, ↓reduceIte] at h; exact List.mem_cons_of_mem (k, v) (ih h)

theorem whnfWithCache_eq (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) (hs : WhnfCacheSound env F wcache) (e : SExpr) :
    whnfWithCache env F wcache e = whnfFuel env F e := by
  unfold whnfWithCache; cases hlu : lookupWhnf wcache e with | none => rfl | some r => exact (hs e r (lookupWhnf_mem wcache e r hlu)).symm

def inferTypeWithWhnfCache (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) (ctx : List SExpr) : Nat → SExpr → Option SExpr
  | 0, _ => none
  | _ + 1, .bvar idx => match ctx[idx]? with | some ty => some (SExpr.liftBVars 0 (idx + 1) ty) | none => none
  | _ + 1, .sort lvl => some (.sort (.succ lvl))
  | _ + 1, .const name lvls =>
    match lookupDecl env name with
    | some d => if d.levelParams.length == lvls.length then some (SExpr.substLevels (d.levelParams.zip lvls) d.ty) else none
    | none => none
  | d + 1, .lam dom body =>
    match inferTypeWithWhnfCache env F wcache ctx d dom with
    | some domTy => match whnfWithCache env F wcache domTy with
      | some (.sort _) => match inferTypeWithWhnfCache env F wcache (dom :: ctx) d body with | some bodyTy => some (.forallE dom bodyTy) | none => none
      | _ => none
    | none => none
  | d + 1, .forallE dom body =>
    match inferTypeWithWhnfCache env F wcache ctx d dom with
    | some domTy => match whnfWithCache env F wcache domTy with
      | some (.sort u) => match inferTypeWithWhnfCache env F wcache (dom :: ctx) d body with
        | some bodyTy => match whnfWithCache env F wcache bodyTy with | some (.sort v) => some (.sort (.imax u v)) | _ => none
        | none => none
      | _ => none
    | none => none
  | d + 1, .app fn arg =>
    match inferTypeWithWhnfCache env F wcache ctx d fn with
    | some fnTy => match whnfWithCache env F wcache fnTy with
      | some (.forallE dom cod) => match inferTypeWithWhnfCache env F wcache ctx d arg with
        | some argTy => if isDefEqUnfolded env F argTy dom then some (SExpr.instAt 0 arg cod) else none
        | none => none
      | _ => none
    | none => none

def inferTypeFuel (env : Env) (F : Nat) (ctx : List SExpr) (depth : Nat) (e : SExpr) : Option SExpr :=
  inferTypeWithWhnfCache env F [] ctx depth e

theorem typing_isolation_sound (env : Env) (F : Nat) (wcache : List (SExpr × SExpr))
    (hs : WhnfCacheSound env F wcache) (ctx : List SExpr) (depth : Nat) (e : SExpr) :
    inferTypeWithWhnfCache env F wcache ctx depth e = inferTypeFuel env F ctx depth e := by
  unfold inferTypeFuel
  induction depth generalizing ctx e with
  | zero => rfl
  | succ d ih =>
    cases e with
    | bvar _ => rfl | sort _ => rfl | const _ _ => rfl
    | lam dom body =>
      simp only [inferTypeWithWhnfCache, ih ctx dom, ih (dom :: ctx) body]
      cases inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rfl
      | some domTy => dsimp only; rw [whnfWithCache_eq env F wcache hs domTy, whnfWithCache_eq env F [] (fun _ _ h => nomatch h) domTy]
    | forallE dom body =>
      simp only [inferTypeWithWhnfCache, ih ctx dom, ih (dom :: ctx) body]
      cases inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rfl
      | some domTy =>
        dsimp only; rw [whnfWithCache_eq env F wcache hs domTy, whnfWithCache_eq env F [] (fun _ _ h => nomatch h) domTy]
        cases whnfFuel env F domTy with
        | none => rfl
        | some s =>
          cases s with
          | sort u =>
            dsimp only
            cases inferTypeWithWhnfCache env F [] (dom :: ctx) d body with
            | none => rfl
            | some bodyTy => dsimp only; rw [whnfWithCache_eq env F wcache hs bodyTy, whnfWithCache_eq env F [] (fun _ _ h => nomatch h) bodyTy]
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rfl
    | app fn arg =>
      simp only [inferTypeWithWhnfCache, ih ctx fn, ih ctx arg]
      cases inferTypeWithWhnfCache env F [] ctx d fn with
      | none => rfl
      | some fnTy => dsimp only; rw [whnfWithCache_eq env F wcache hs fnTy, whnfWithCache_eq env F [] (fun _ _ h => nomatch h) fnTy]

theorem erased_arg_typing_isolation (env : Env) (F depth : Nat) (wcache : List (SExpr × SExpr)) (hs : WhnfCacheSound env F wcache)
    (dom body badArg : SExpr) (herased : body.hasLooseBVarGe 0 = false) (hbad : inferTypeFuel env F [] depth badArg = none) :
    whnfFuel env (F + 2) (.app (.lam dom body) badArg) = whnfFuel env (F + 1) body ∧
    inferTypeWithWhnfCache env F wcache [] (depth + 1) (.app (.lam dom body) badArg) = none := by
  constructor
  · simp only [whnfFuel, SExpr.instAt_closed body badArg 0 herased]
  · rw [typing_isolation_sound env F wcache hs [] (depth + 1) (.app (.lam dom body) badArg)]
    simp only [inferTypeFuel, inferTypeWithWhnfCache]
    cases inferTypeWithWhnfCache env F [] [] depth (.lam dom body) with
    | none => rfl
    | some fnTy =>
      dsimp only
      cases whnfWithCache env F [] fnTy with
      | none => rfl
      | some fw => cases fw with | forallE _ _ => unfold inferTypeFuel at hbad; dsimp only; rw [hbad] | _ => rfl

def erasedIllTypedTerm : SExpr := .app (.lam (.sort .zero) (.sort .zero)) (.app (.sort .zero) (.sort .zero))

theorem typing_isolation_counterexample_witness :
    whnfFuel [] 4 erasedIllTypedTerm = some (.sort .zero) ∧
    inferTypeFuel [] 4 [] 4 (.sort .zero) = some (.sort (.succ .zero)) ∧
    inferTypeWithWhnfCache [] 4 [(erasedIllTypedTerm, .sort .zero)] [] 4 erasedIllTypedTerm = none := by
  decide

theorem inferTypeFuel_preserves_consts (env : Env) (hc : EnvClosed env) (F depth : Nat)
    (ctx : List SExpr) (e ty : SExpr)
    (hctx : ∀ t ∈ ctx, ∀ k ∈ t.usedConsts, containsConst env k = true)
    (he : ∀ k ∈ e.usedConsts, containsConst env k = true)
    (hinfer : inferTypeFuel env F ctx depth e = some ty) :
    ∀ k ∈ ty.usedConsts, containsConst env k = true := by
  unfold inferTypeFuel at hinfer
  induction depth generalizing ctx e ty with
  | zero => cases hinfer
  | succ d ih =>
    cases e with
    | bvar idx =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hget : ctx[idx]? with
      | none => rw [hget] at hinfer; cases hinfer
      | some t =>
        rw [hget] at hinfer; cases hinfer
        exact fun k hk => hctx t (List.mem_of_getElem? hget) k (SExpr.mem_usedConsts_liftBVars t 0 (idx + 1) k hk)
    | sort _ => simp only [inferTypeWithWhnfCache] at hinfer; cases hinfer; intro k hk; simp [SExpr.usedConsts] at hk
    | const name lvls =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hlu : lookupDecl env name with
      | none => rw [hlu] at hinfer; cases hinfer
      | some decl =>
        rw [hlu] at hinfer; dsimp only at hinfer; split at hinfer
        · cases hinfer; intro k hk; rw [SExpr.usedConsts_substLevels] at hk; exact hc name decl hlu k (by simp [Decl.usedConsts, hk])
        · cases hinfer
    | lam dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at he; simp only [inferTypeWithWhnfCache] at hinfer
      cases hdt : inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rw [hdt] at hinfer; cases hinfer
      | some domTy =>
        rw [hdt] at hinfer; dsimp only at hinfer
        cases hdw : whnfWithCache env F [] domTy with
        | none => rw [hdw] at hinfer; cases hinfer
        | some s =>
          rw [hdw] at hinfer
          cases s with
          | sort _ =>
            cases hbt : inferTypeWithWhnfCache env F [] (dom :: ctx) d body with
            | none => rw [hbt] at hinfer; cases hinfer
            | some bodyTy =>
              rw [hbt] at hinfer; cases hinfer
              have hctx' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst env k = true := fun t ht => by
                rcases List.mem_cons.mp ht with rfl | hr; exact fun k hk => he k (Or.inl hk); exact hctx t hr
              have hbtC := ih (dom :: ctx) body bodyTy hctx' (fun k hk => he k (Or.inr hk)) hbt
              intro k hk; simp only [SExpr.usedConsts, List.mem_append] at hk
              rcases hk with h1 | h2; exact he k (Or.inl h1); exact hbtC k h2
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hinfer
    | forallE dom body =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hdt : inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rw [hdt] at hinfer; cases hinfer
      | some domTy =>
        rw [hdt] at hinfer; dsimp only at hinfer
        cases hdw : whnfWithCache env F [] domTy with
        | none => rw [hdw] at hinfer; cases hinfer
        | some s1 =>
          rw [hdw] at hinfer
          cases s1 with
          | sort u =>
            cases hbt : inferTypeWithWhnfCache env F [] (dom :: ctx) d body with
            | none => rw [hbt] at hinfer; cases hinfer
            | some bodyTy =>
              rw [hbt] at hinfer; dsimp only at hinfer
              cases hbw : whnfWithCache env F [] bodyTy with
              | none => rw [hbw] at hinfer; cases hinfer
              | some s2 =>
                rw [hbw] at hinfer
                cases s2 with
                | sort _ => cases hinfer; intro k hk; simp [SExpr.usedConsts] at hk
                | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hinfer
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hinfer
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at he; simp only [inferTypeWithWhnfCache] at hinfer
      cases hft : inferTypeWithWhnfCache env F [] ctx d fn with
      | none => rw [hft] at hinfer; cases hinfer
      | some fnTy =>
        rw [hft] at hinfer; dsimp only at hinfer
        have hftC := ih ctx fn fnTy hctx (fun k hk => he k (Or.inl hk)) hft
        cases hfw : whnfWithCache env F [] fnTy with
        | none => rw [hfw] at hinfer; cases hinfer
        | some fw =>
          rw [hfw] at hinfer
          have hfwC := whnfFuel_preserves_consts env hc F fnTy fw hftC (by simpa [whnfWithCache, lookupWhnf] using hfw)
          cases fw with
          | forallE dom cod =>
            cases hat : inferTypeWithWhnfCache env F [] ctx d arg with
            | none => rw [hat] at hinfer; cases hinfer
            | some argTy =>
              rw [hat] at hinfer; dsimp only at hinfer; split at hinfer
              · cases hinfer; intro k hk
                rcases SExpr.mem_usedConsts_instAt cod arg 0 k hk with h1 | h2
                · exact hfwC k (by simp [SExpr.usedConsts, h1])
                · exact he k (Or.inr h2)
              · cases hinfer
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => cases hinfer

theorem inferTypeFuel_congr_envs (e1 e2 : Env)
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hcon : ConsistentEnvs e1 e2)
    (F depth : Nat) (ctx : List SExpr) (e : SExpr)
    (hctx1 : ∀ t ∈ ctx, ∀ k ∈ t.usedConsts, containsConst e1 k = true)
    (hctx2 : ∀ t ∈ ctx, ∀ k ∈ t.usedConsts, containsConst e2 k = true)
    (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true)
    (h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true) :
    inferTypeFuel e1 F ctx depth e = inferTypeFuel e2 F ctx depth e := by
  unfold inferTypeFuel
  induction depth generalizing ctx e with
  | zero => rfl
  | succ d ih =>
    cases e with
    | bvar _ => rfl | sort _ => rfl
    | const name _ =>
      simp only [inferTypeWithWhnfCache,
        lookup_eq_of_consistent hcon (h1 name (by simp [SExpr.usedConsts])) (h2 name (by simp [SExpr.usedConsts]))]
    | lam dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hctx1' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e1 k = true := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | hr; exact fun k hk => h1 k (Or.inl hk); exact hctx1 t hr
      have hctx2' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e2 k = true := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | hr; exact fun k hk => h2 k (Or.inl hk); exact hctx2 t hr
      have hdEq := ih ctx dom hctx1 hctx2 (fun k hk => h1 k (Or.inl hk)) (fun k hk => h2 k (Or.inl hk))
      have hbEq := ih (dom :: ctx) body hctx1' hctx2' (fun k hk => h1 k (Or.inr hk)) (fun k hk => h2 k (Or.inr hk))
      simp only [inferTypeWithWhnfCache, hdEq, hbEq]
      cases hdt2 : inferTypeWithWhnfCache e2 F [] ctx d dom with
      | none => rfl
      | some domTy =>
        have hdt1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx dom domTy hctx1 (fun k hk => h1 k (Or.inl hk)) (hdEq.trans hdt2)
        have hdt2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx dom domTy hctx2 (fun k hk => h2 k (Or.inl hk)) hdt2
        simp only [whnfWithCache, lookupWhnf, whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F domTy hdt1C hdt2C]
    | forallE dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hctx1' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e1 k = true := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | hr; exact fun k hk => h1 k (Or.inl hk); exact hctx1 t hr
      have hctx2' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e2 k = true := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | hr; exact fun k hk => h2 k (Or.inl hk); exact hctx2 t hr
      have hdEq := ih ctx dom hctx1 hctx2 (fun k hk => h1 k (Or.inl hk)) (fun k hk => h2 k (Or.inl hk))
      have hbEq := ih (dom :: ctx) body hctx1' hctx2' (fun k hk => h1 k (Or.inr hk)) (fun k hk => h2 k (Or.inr hk))
      simp only [inferTypeWithWhnfCache, hdEq, hbEq]
      cases hdt2 : inferTypeWithWhnfCache e2 F [] ctx d dom with
      | none => rfl
      | some domTy =>
        have hdt1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx dom domTy hctx1 (fun k hk => h1 k (Or.inl hk)) (hdEq.trans hdt2)
        have hdt2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx dom domTy hctx2 (fun k hk => h2 k (Or.inl hk)) hdt2
        simp only [whnfWithCache, lookupWhnf, whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F domTy hdt1C hdt2C]
        cases whnfFuel e2 F domTy with
        | none => rfl
        | some s =>
          cases s with
          | sort _ =>
            dsimp only
            cases hbt2 : inferTypeWithWhnfCache e2 F [] (dom :: ctx) d body with
            | none => rfl
            | some bodyTy =>
              have hbt1C := inferTypeFuel_preserves_consts e1 hc1 F d (dom :: ctx) body bodyTy hctx1' (fun k hk => h1 k (Or.inr hk)) (hbEq.trans hbt2)
              have hbt2C := inferTypeFuel_preserves_consts e2 hc2 F d (dom :: ctx) body bodyTy hctx2' (fun k hk => h2 k (Or.inr hk)) hbt2
              dsimp only; rw [whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F bodyTy hbt1C hbt2C]
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rfl
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hfnEq := ih ctx fn hctx1 hctx2 (fun k hk => h1 k (Or.inl hk)) (fun k hk => h2 k (Or.inl hk))
      have hargEq := ih ctx arg hctx1 hctx2 (fun k hk => h1 k (Or.inr hk)) (fun k hk => h2 k (Or.inr hk))
      simp only [inferTypeWithWhnfCache, hfnEq, hargEq]
      cases hft2 : inferTypeWithWhnfCache e2 F [] ctx d fn with
      | none => rfl
      | some fnTy =>
        have hft1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx fn fnTy hctx1 (fun k hk => h1 k (Or.inl hk)) (hfnEq.trans hft2)
        have hft2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx fn fnTy hctx2 (fun k hk => h2 k (Or.inl hk)) hft2
        have hfwEq := whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F fnTy hft1C hft2C
        simp only [whnfWithCache, lookupWhnf, hfwEq]
        cases hfw2 : whnfFuel e2 F fnTy with
        | none => rfl
        | some fw =>
          cases fw with
          | forallE dom cod =>
            dsimp only
            have hfw1C := whnfFuel_preserves_consts e1 hc1 F fnTy (.forallE dom cod) hft1C (hfwEq.trans hfw2)
            have hfw2C := whnfFuel_preserves_consts e2 hc2 F fnTy (.forallE dom cod) hft2C hfw2
            cases hat2 : inferTypeWithWhnfCache e2 F [] ctx d arg with
            | none => rfl
            | some argTy =>
              have hat1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx arg argTy hctx1 (fun k hk => h1 k (Or.inr hk)) (hargEq.trans hat2)
              have hat2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx arg argTy hctx2 (fun k hk => h2 k (Or.inr hk)) hat2
              dsimp only
              rw [isDefEqUnfolded_congr_envs e1 e2 hc1 hc2 hcon F argTy dom hat1C hat2C
                (fun k hk => hfw1C k (by simp [SExpr.usedConsts, hk])) (fun k hk => hfw2C k (by simp [SExpr.usedConsts, hk]))]
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rfl

theorem inferTypeFuel_mono_prefix (e1 e2 : Env)
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2)
    (F depth : Nat) (e : SExpr) (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) :
    inferTypeFuel e2 F [] depth e = inferTypeFuel e1 F [] depth e := by
  have h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true := fun k hk => by
    have hk1 := h1 k hk; simp only [containsConst] at hk1 ⊢
    cases hlu : lookupDecl e1 k with | none => simp [hlu] at hk1 | some d => rw [hpre k d hlu]; rfl
  exact (inferTypeFuel_congr_envs e1 e2 hc1 hc2 (envPrefix_consistent hpre) F depth [] e
    (fun _ h => nomatch h) (fun _ h => nomatch h) h1 h2).symm

structure DeclScope where
  env : Env
  levelParams : List Nat
deriving DecidableEq, Repr

structure CacheInfo where
  usedLevels : List Nat
  usedConsts : List Nat
deriving DecidableEq, Repr

def exprInfo (e : SExpr) : CacheInfo := { usedLevels := e.usedLevels, usedConsts := e.usedConsts }

def scopeVisibleGuard (scope : DeclScope) (info : CacheInfo) : Bool :=
  info.usedLevels.all (fun u => scope.levelParams.contains u) && info.usedConsts.all (fun c => containsConst scope.env c)

theorem scope_visibility_guard_iff (scope : DeclScope) (info : CacheInfo) :
    scopeVisibleGuard scope info = true ↔ (∀ u ∈ info.usedLevels, u ∈ scope.levelParams) ∧ (∀ c ∈ info.usedConsts, containsConst scope.env c = true) := by
  simp only [scopeVisibleGuard, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]

structure TypedCacheEntry where
  expr : SExpr
  ty : SExpr
  info : CacheInfo
deriving DecidableEq, Repr

def ExprInScope (scope : DeclScope) (e : SExpr) : Prop :=
  (∀ u ∈ e.usedLevels, u ∈ scope.levelParams) ∧ (∀ c ∈ e.usedConsts, containsConst scope.env c = true)
def EntryDerivedIn (originEnv : Env) (F D : Nat) (entry : TypedCacheEntry) : Prop :=
  entry.info = exprInfo entry.expr ∧ (∀ c ∈ entry.expr.usedConsts, containsConst originEnv c = true) ∧ inferTypeFuel originEnv F [] D entry.expr = some entry.ty
def ReusableSoundly (scope : DeclScope) (F D : Nat) (entry : TypedCacheEntry) : Prop :=
  ExprInScope scope entry.expr ∧ inferTypeFuel scope.env F [] D entry.expr = some entry.ty

theorem reuse_sound_iff_guarded (originEnv : Env) (scope : DeclScope) (F D : Nat) (entry : TypedCacheEntry)
    (hcOrig : EnvClosed originEnv) (hcScope : EnvClosed scope.env) (hcon : ConsistentEnvs originEnv scope.env)
    (hderived : EntryDerivedIn originEnv F D entry) :
    ReusableSoundly scope F D entry ↔ scopeVisibleGuard scope entry.info = true := by
  rcases hderived with ⟨hinfo, horigConsts, hinferOrig⟩; rw [hinfo, scope_visibility_guard_iff]
  constructor
  · rintro ⟨⟨hlevels, hconsts⟩, _⟩; exact ⟨hlevels, hconsts⟩
  · rintro ⟨hlevels, hconsts⟩; refine ⟨⟨hlevels, hconsts⟩, ?_⟩
    rw [← inferTypeFuel_congr_envs originEnv scope.env hcOrig hcScope hcon F D [] entry.expr (fun _ h => nomatch h) (fun _ h => nomatch h) horigConsts hconsts]
    exact hinferOrig

def noDup : List Nat → Bool | [] => true | x :: xs => !xs.contains x && noDup xs

def checkDeclFresh (env : Env) (F D S : Nat) (decl : Decl) : Bool × Env :=
  if containsConst env decl.name || !noDup decl.levelParams then (false, env)
  else
    let scope : DeclScope := { env := env, levelParams := decl.levelParams }
    if !decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty) then (false, env)
    else match inferTypeFuel env F [] D decl.ty with
      | some tyOfTy => match whnfFuel env F tyOfTy with
        | some (.sort u) =>
          if decl.isTheorem && !u.isAlwaysZero then (false, env)
          else match decl.val with
            | none => (true, decl :: env)
            | some v =>
              if !v.isClosed || !scopeVisibleGuard scope (exprInfo v) then (false, env)
              else match inferTypeFuel env F [] D v with
                | some vTy => if isDefEqNoCache env F S vTy decl.ty then (true, decl :: env) else (false, env)
                | none => (false, env)
        | _ => (false, env)
      | none => (false, env)

structure WhnfCacheEntry where
  expr : SExpr
  reduced : SExpr
  info : CacheInfo
deriving DecidableEq, Repr

structure SessionState where
  env : Env
  whnfCache : List WhnfCacheEntry
  typeCache : List TypedCacheEntry
  specFailCache : List (SExpr × SExpr)
deriving DecidableEq, Repr
def SessionState.empty : SessionState := { env := [], whnfCache := [], typeCache := [], specFailCache := [] }
inductive EvictPolicy where | all | whnfOnly | typeOnly | specOnly | keepEveryOther deriving DecidableEq, Repr
def dropEveryOther {α : Type} : List α → List α | [] => [] | [x] => [x] | x :: _ :: rest => x :: dropEveryOther rest

theorem dropEveryOther_sub {α : Type} (xs : List α) (x : α) (h : x ∈ dropEveryOther xs) : x ∈ xs :=
  match xs, h with
  | [], h => nomatch h | [_], h => h
  | _ :: _ :: rest, h => by simp only [dropEveryOther, List.mem_cons] at h ⊢; rcases h with rfl | hr; exact Or.inl rfl; exact Or.inr (Or.inr (dropEveryOther_sub rest x hr))

def evictSession (s : SessionState) (policy : EvictPolicy) : SessionState :=
  match policy with
  | .all => { s with whnfCache := [], typeCache := [], specFailCache := [] }
  | .whnfOnly => { s with whnfCache := [] }
  | .typeOnly => { s with typeCache := [] }
  | .specOnly => { s with specFailCache := [] }
  | .keepEveryOther => { s with whnfCache := dropEveryOther s.whnfCache, typeCache := dropEveryOther s.typeCache, specFailCache := dropEveryOther s.specFailCache }

def lookupTypeGuarded (scope : DeclScope) (tcache : List TypedCacheEntry) (e : SExpr) : Option SExpr :=
  match tcache with | [] => none | entry :: rest => if entry.expr == e && scopeVisibleGuard scope entry.info then some entry.ty else lookupTypeGuarded scope rest e

def activeWhnfPairs (scope : DeclScope) (wcache : List WhnfCacheEntry) : List (SExpr × SExpr) :=
  (wcache.filter fun entry => scopeVisibleGuard scope entry.info).map fun entry => (entry.expr, entry.reduced)

def checkDeclSession (s : SessionState) (F D S : Nat) (decl : Decl) : Bool × SessionState :=
  if containsConst s.env decl.name || !noDup decl.levelParams then (false, s)
  else
    let scope : DeclScope := { env := s.env, levelParams := decl.levelParams }
    if !decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty) then (false, s)
    else
      let wActive := activeWhnfPairs scope s.whnfCache
      let tyOfTyOpt := match lookupTypeGuarded scope s.typeCache decl.ty with | some t => some t | none => inferTypeWithWhnfCache s.env F wActive [] D decl.ty
      match tyOfTyOpt with
      | some tyOfTy => match whnfWithCache s.env F wActive tyOfTy with
        | some (.sort u) =>
          if decl.isTheorem && !u.isAlwaysZero then (false, s)
          else
            let tyEntry : TypedCacheEntry := { expr := decl.ty, ty := tyOfTy, info := exprInfo decl.ty }
            let whnfEntry : WhnfCacheEntry := { expr := tyOfTy, reduced := .sort u, info := exprInfo tyOfTy }
            match decl.val with
            | none => (true, { env := decl :: s.env, whnfCache := whnfEntry :: s.whnfCache, typeCache := tyEntry :: s.typeCache, specFailCache := s.specFailCache })
            | some v =>
              if !v.isClosed || !scopeVisibleGuard scope (exprInfo v) then (false, s)
              else
                let vTyOpt := match lookupTypeGuarded scope s.typeCache v with | some t => some t | none => inferTypeWithWhnfCache s.env F wActive [] D v
                match vTyOpt with
                | some vTy =>
                  let (eqOk, spec') := isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty
                  if eqOk then
                    let valEntry : TypedCacheEntry := { expr := v, ty := vTy, info := exprInfo v }
                    (true, { env := decl :: s.env, whnfCache := whnfEntry :: s.whnfCache, typeCache := valEntry :: tyEntry :: s.typeCache, specFailCache := spec' })
                  else (false, s)
                | none => (false, s)
        | _ => (false, s)
      | none => (false, s)

def SessionInvariant (F D S : Nat) (s : SessionState) : Prop :=
  EnvClosed s.env ∧
  (∀ entry ∈ s.whnfCache, entry.info = exprInfo entry.expr ∧ (∀ k ∈ entry.expr.usedConsts, containsConst s.env k = true) ∧ whnfFuel s.env F entry.expr = some entry.reduced) ∧
  (∀ entry ∈ s.typeCache, EntryDerivedIn s.env F D entry) ∧ SpecCacheValid s.env S s.specFailCache ∧ SpecCacheClosed s.env s.specFailCache

theorem sessionInvariant_empty (F D S : Nat) : SessionInvariant F D S SessionState.empty :=
  ⟨envClosed_empty, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem evict_preserves_invariant (F D S : Nat) (s : SessionState) (policy : EvictPolicy) (hs : SessionInvariant F D S s) :
    SessionInvariant F D S (evictSession s policy) := by
  rcases hs with ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  cases policy with
  | all => exact ⟨hclosed, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | whnfOnly => exact ⟨hclosed, (fun _ h => nomatch h), htype, hspecV, hspecC⟩
  | typeOnly => exact ⟨hclosed, hwhnf, (fun _ h => nomatch h), hspecV, hspecC⟩
  | specOnly => exact ⟨hclosed, hwhnf, htype, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | keepEveryOther => exact ⟨hclosed, (fun e h => hwhnf e (dropEveryOther_sub _ e h)), (fun e h => htype e (dropEveryOther_sub _ e h)),
      (fun p q h => hspecV p q (dropEveryOther_sub _ (p, q) h)), (fun p q h => hspecC p q (dropEveryOther_sub _ (p, q) h))⟩

private theorem activeWhnfPairs_sound (env : Env) (F : Nat) (scope : DeclScope) (wcache : List WhnfCacheEntry)
    (hw : ∀ entry ∈ wcache, whnfFuel env F entry.expr = some entry.reduced) : WhnfCacheSound env F (activeWhnfPairs scope wcache) := by
  intro e r hmem; simp only [activeWhnfPairs, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨entry, ⟨hent, _⟩, heq⟩; cases heq; exact hw entry hent

private theorem lookupTypeGuarded_sound (env : Env) (F D : Nat) (scope : DeclScope) (tcache : List TypedCacheEntry) (e ty : SExpr)
    (ht : ∀ entry ∈ tcache, EntryDerivedIn env F D entry) (hlu : lookupTypeGuarded scope tcache e = some ty) :
    inferTypeFuel env F [] D e = some ty := by
  induction tcache with
  | nil => cases hlu
  | cons entry rest ih =>
    simp only [lookupTypeGuarded] at hlu
    by_cases hcond : (entry.expr == e && scopeVisibleGuard scope entry.info) = true
    · simp only [hcond, ↓reduceIte] at hlu; cases hlu; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [← hcond.1]; exact (ht entry List.mem_cons_self).2.2
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hlu
      exact ih (fun x hx => ht x (List.mem_cons_of_mem entry hx)) hlu

theorem rejected_decl_rollback (s : SessionState) (F D S : Nat) (decl : Decl)
    (hrej : (checkDeclSession s F D S decl).1 = false) :
    (checkDeclSession s F D S decl).2 = s := by
  unfold checkDeclSession at hrej ⊢
  by_cases h1 : (containsConst s.env decl.name || !noDup decl.levelParams) = true
  · simp only [h1, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
    by_cases h2 : (!decl.ty.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo decl.ty)) = true
    · simp only [h2, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
      cases hty : (match lookupTypeGuarded { env := s.env, levelParams := decl.levelParams } s.typeCache decl.ty with
        | some t => some t | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) [] D decl.ty) with
      | none => rfl
      | some tyOfTy =>
        rw [hty] at hrej; dsimp only at hrej ⊢
        cases hw : whnfWithCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) tyOfTy with
        | none => rfl
        | some sTy =>
          rw [hw] at hrej
          cases sTy with
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rfl
          | sort u =>
            dsimp only at hrej ⊢
            by_cases h3 : (decl.isTheorem && !u.isAlwaysZero) = true
            · simp only [h3, ↓reduceIte]
            · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
              cases hval : decl.val with
              | none => rw [hval] at hrej; exact Bool.noConfusion hrej
              | some v =>
                rw [hval] at hrej; dsimp only at hrej ⊢
                by_cases h4 : (!v.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo v)) = true
                · simp only [h4, ↓reduceIte]
                · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
                  cases hvty : (match lookupTypeGuarded { env := s.env, levelParams := decl.levelParams } s.typeCache v with
                    | some t => some t | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) [] D v) with
                  | none => rfl
                  | some vTy =>
                    rw [hvty] at hrej; dsimp only at hrej ⊢
                    cases heq : (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).1 with
                    | true => simp only [heq, ↓reduceIte] at hrej; exact Bool.noConfusion hrej
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]

theorem session_step_equiv_fresh (F D S : Nat) (s : SessionState) (decl : Decl)
    (hs : SessionInvariant F D S s) :
    (checkDeclSession s F D S decl).1 = (checkDeclFresh s.env F D S decl).1 ∧
    (checkDeclSession s F D S decl).2.env = (checkDeclFresh s.env F D S decl).2 ∧
    SessionInvariant F D S (checkDeclSession s F D S decl).2 := by
  rcases hs with ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  have hinv : SessionInvariant F D S s := ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  unfold checkDeclSession checkDeclFresh
  by_cases hhdr : (containsConst s.env decl.name || !noDup decl.levelParams) = true
  · simp only [hhdr, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
  · have hhdrf := Bool.eq_false_iff.mpr hhdr
    have hnotIn : containsConst s.env decl.name = false := (Bool.or_eq_false_iff.mp hhdrf).1
    simp only [hhdrf, Bool.false_eq_true, ↓reduceIte]
    let scope : DeclScope := { env := s.env, levelParams := decl.levelParams }
    by_cases htyScope : (!decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty)) = true
    · simp only [scope] at htyScope; simp only [htyScope, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
    · have htyScopef := Bool.eq_false_iff.mpr htyScope
      have htyConsts : ∀ k ∈ decl.ty.usedConsts, containsConst s.env k = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at htyScopef
        exact ((scope_visibility_guard_iff scope (exprInfo decl.ty)).mp htyScopef.2).2
      simp only [scope] at htyScopef; simp only [htyScopef, Bool.false_eq_true, ↓reduceIte]
      have hwSound := activeWhnfPairs_sound s.env F scope s.whnfCache (fun e he => (hwhnf e he).2.2)
      have htyEq : (match lookupTypeGuarded scope s.typeCache decl.ty with
          | some t => some t | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs scope s.whnfCache) [] D decl.ty) =
          inferTypeFuel s.env F [] D decl.ty := by
        cases hlu : lookupTypeGuarded scope s.typeCache decl.ty with
        | some t => exact (lookupTypeGuarded_sound s.env F D scope s.typeCache decl.ty t htype hlu).symm
        | none => exact typing_isolation_sound s.env F (activeWhnfPairs scope s.whnfCache) hwSound [] D decl.ty
      simp only [scope] at htyEq; rw [htyEq]
      cases htyRes : inferTypeFuel s.env F [] D decl.ty with
      | none => exact ⟨rfl, rfl, hinv⟩
      | some tyOfTy =>
        dsimp only
        have htyOfTyConsts := inferTypeFuel_preserves_consts s.env hclosed F D [] decl.ty tyOfTy (fun _ h => nomatch h) htyConsts htyRes
        have hwhnfEq := whnfWithCache_eq s.env F (activeWhnfPairs scope s.whnfCache) hwSound tyOfTy
        simp only [scope] at hwhnfEq; rw [hwhnfEq]
        cases hwhnfRes : whnfFuel s.env F tyOfTy with
        | none => exact ⟨rfl, rfl, hinv⟩
        | some sTy =>
          cases sTy with
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => exact ⟨rfl, rfl, hinv⟩
          | sort u =>
            dsimp only
            by_cases hthm : (decl.isTheorem && !u.isAlwaysZero) = true
            · simp only [hthm, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
            · simp only [Bool.eq_false_iff.mpr hthm, Bool.false_eq_true, ↓reduceIte]
              have hpre := envPrefix_cons hnotIn
              have liftC : ∀ k, containsConst s.env k = true → containsConst (decl :: s.env) k = true := fun k hk => by
                simp only [containsConst] at hk ⊢; cases hlu : lookupDecl s.env k with | none => simp [hlu] at hk | some d => rw [hpre k d hlu]; rfl
              cases hval : decl.val with
              | none =>
                have hclosed' := envClosed_cons hclosed hnotIn (fun k hk => by simp only [Decl.usedConsts, hval, List.append_nil] at hk; exact htyConsts k hk)
                refine ⟨rfl, rfl, hclosed', ?_, ?_, specCacheValid_mono_prefix s.env (decl :: s.env) S s.specFailCache hclosed hclosed' hpre hspecV hspecC⟩
                · intro entry hent; rcases List.mem_cons.mp hent with rfl | hrest
                  · exact ⟨rfl, fun k hk => liftC k (htyOfTyConsts k hk), by rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F tyOfTy htyOfTyConsts]; exact hwhnfRes⟩
                  · obtain ⟨hm, hc, hr⟩ := hwhnf entry hrest
                    exact ⟨hm, fun k hk => liftC k (hc k hk), by rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F entry.expr hc]; exact hr⟩
                · intro entry hent; rcases List.mem_cons.mp hent with rfl | hrest
                  · exact ⟨rfl, fun k hk => liftC k (htyConsts k hk), by rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D decl.ty htyConsts]; exact htyRes⟩
                  · obtain ⟨hm, hc, hr⟩ := htype entry hrest
                    exact ⟨hm, fun k hk => liftC k (hc k hk), by rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D entry.expr hc]; exact hr⟩
              | some v =>
                dsimp only
                by_cases hvScope : (!v.isClosed || !scopeVisibleGuard scope (exprInfo v)) = true
                · simp only [scope] at hvScope; simp only [hvScope, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
                · have hvScopef := Bool.eq_false_iff.mpr hvScope
                  have hvConsts : ∀ k ∈ v.usedConsts, containsConst s.env k = true := by
                    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hvScopef
                    exact ((scope_visibility_guard_iff scope (exprInfo v)).mp hvScopef.2).2
                  simp only [scope] at hvScopef; simp only [hvScopef, Bool.false_eq_true, ↓reduceIte]
                  have hvTyEq : (match lookupTypeGuarded scope s.typeCache v with
                      | some t => some t | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs scope s.whnfCache) [] D v) =
                      inferTypeFuel s.env F [] D v := by
                    cases hlu : lookupTypeGuarded scope s.typeCache v with
                    | some t => exact (lookupTypeGuarded_sound s.env F D scope s.typeCache v t htype hlu).symm
                    | none => exact typing_isolation_sound s.env F (activeWhnfPairs scope s.whnfCache) hwSound [] D v
                  simp only [scope] at hvTyEq; rw [hvTyEq]
                  cases hvRes : inferTypeFuel s.env F [] D v with
                  | none => exact ⟨rfl, rfl, hinv⟩
                  | some vTy =>
                    dsimp only
                    have hvTyConsts := inferTypeFuel_preserves_consts s.env hclosed F D [] v vTy (fun _ h => nomatch h) hvConsts hvRes
                    obtain ⟨hspEq, hspValid⟩ := spec_cache_preserves_verdict s.env F S s.specFailCache vTy decl.ty hspecV
                    have hspecC' : SpecCacheClosed s.env (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).2 := by
                      unfold isDefEqWithSpecCache; split; exact hspecC; split; exact hspecC; split
                      · split; exact hspecC; split; exact hspecC
                        intro p q hpq; rcases List.mem_cons.mp hpq with heq | hrest
                        · cases heq; exact ⟨hvTyConsts, htyConsts⟩
                        · exact hspecC p q hrest
                      · exact hspecC
                    rw [← hspEq]
                    cases heqOk : (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).1 with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
                    | true =>
                      simp only [↓reduceIte]
                      have hdeclConsts : ∀ k ∈ decl.usedConsts, containsConst s.env k = true := fun k hk => by
                        simp only [Decl.usedConsts, hval, List.mem_append] at hk; rcases hk with h1 | h2; exact htyConsts k h1; exact hvConsts k h2
                      have hclosed' := envClosed_cons hclosed hnotIn hdeclConsts
                      refine ⟨trivial, trivial, hclosed', ?_, ?_, specCacheValid_mono_prefix s.env (decl :: s.env) S
                        (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).2 hclosed hclosed' hpre hspValid hspecC'⟩
                      · intro entry hent; rcases List.mem_cons.mp hent with rfl | hrest
                        · exact ⟨rfl, fun k hk => liftC k (htyOfTyConsts k hk), by rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F tyOfTy htyOfTyConsts]; exact hwhnfRes⟩
                        · obtain ⟨hm, hc, hr⟩ := hwhnf entry hrest
                          exact ⟨hm, fun k hk => liftC k (hc k hk), by rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F entry.expr hc]; exact hr⟩
                      · intro entry hent; rcases List.mem_cons.mp hent with rfl | hrest
                        · exact ⟨rfl, fun k hk => liftC k (hvConsts k hk), by rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D v hvConsts]; exact hvRes⟩
                        · rcases List.mem_cons.mp hrest with rfl | hrest2
                          · exact ⟨rfl, fun k hk => liftC k (htyConsts k hk), by rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D decl.ty htyConsts]; exact htyRes⟩
                          · obtain ⟨hm, hc, hr⟩ := htype entry hrest2
                            exact ⟨hm, fun k hk => liftC k (hc k hk), by rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D entry.expr hc]; exact hr⟩

inductive SessionEvent where | checkDecl (decl : Decl) | evict (policy : EvictPolicy) deriving DecidableEq, Repr

def runFresh (env : Env) (F D S : Nat) : List SessionEvent → List Bool × Env
  | [] => ([], env)
  | .checkDecl d :: rest => let (ok, env') := checkDeclFresh env F D S d; let (vs, finalEnv) := runFresh env' F D S rest; (ok :: vs, finalEnv)
  | .evict _ :: rest => runFresh env F D S rest

def runSession (s : SessionState) (F D S : Nat) : List SessionEvent → List Bool × SessionState
  | [] => ([], s)
  | .checkDecl d :: rest => let (ok, s') := checkDeclSession s F D S d; let (vs, finalState) := runSession s' F D S rest; (ok :: vs, finalState)
  | .evict policy :: rest => runSession (evictSession s policy) F D S rest

theorem session_rollback_reset_equiv (F D S : Nat) (s : SessionState)
    (hs : SessionInvariant F D S s) (events : List SessionEvent) :
    (runSession s F D S events).1 = (runFresh s.env F D S events).1 ∧
    (runSession s F D S events).2.env = (runFresh s.env F D S events).2 ∧
    SessionInvariant F D S (runSession s F D S events).2 := by
  induction events generalizing s with
  | nil => exact ⟨rfl, rfl, hs⟩
  | cons ev rest ih =>
    cases ev with
    | checkDecl d =>
      obtain ⟨hv, henv, hinv'⟩ := session_step_equiv_fresh F D S s d hs
      obtain ⟨hrestV, hrestEnv, hrestInv⟩ := ih (checkDeclSession s F D S d).2 hinv'
      simp only [runSession, runFresh, ← hv, ← henv]; exact ⟨congrArg _ hrestV, hrestEnv, hrestInv⟩
    | evict policy =>
      have hsameEnv : (evictSession s policy).env = s.env := by cases policy <;> rfl
      obtain ⟨hrestV, hrestEnv, hrestInv⟩ := ih (evictSession s policy) (evict_preserves_invariant F D S s policy hs)
      simp only [runSession, runFresh]; rw [hsameEnv] at hrestV hrestEnv; exact ⟨hrestV, hrestEnv, hrestInv⟩

theorem empty_session_equiv_fresh (F D S : Nat) (events : List SessionEvent) :
    (runSession SessionState.empty F D S events).1 = (runFresh [] F D S events).1 ∧
    (runSession SessionState.empty F D S events).2.env = (runFresh [] F D S events).2 := by
  have h := session_rollback_reset_equiv F D S SessionState.empty (sessionInvariant_empty F D S) events
  exact ⟨h.1, h.2.1⟩

def constIgnoringEnv : Env :=
  [{ name := 1, levelParams := [], ty := .forallE (.sort (.succ .zero)) (.sort (.succ .zero)), val := some (.lam (.sort (.succ .zero)) (.sort .zero)), hint := .regular 1, isTheorem := false }]

def specWitnessLhs : SExpr := .app (.const 1 []) (.sort .zero)
def specWitnessRhs : SExpr := .app (.const 1 []) (.sort (.succ .zero))

theorem spec_failure_isolation_witness :
    specAttempt constIgnoringEnv 4 specWitnessLhs specWitnessRhs = false ∧
    let r1 := isDefEqWithSpecCache constIgnoringEnv 6 4 [] specWitnessLhs specWitnessRhs
    r1.1 = true ∧
    (specWitnessLhs, specWitnessRhs) ∈ r1.2 ∧
    (isDefEqWithSpecCache constIgnoringEnv 6 4 r1.2 specWitnessLhs specWitnessRhs).1 = true := by
  decide

def lookupArenaIdx : List SExpr → Nat → SExpr → Option Nat
  | [], _, _ => none
  | x :: xs, base, e => if e = x then some base else lookupArenaIdx xs (base + 1) e

private theorem lookupArenaIdx_ge (xs : List SExpr) (base : Nat) (e : SExpr) (i : Nat)
    (h : lookupArenaIdx xs base e = some i) : base ≤ i ∧ i < base + xs.length := by
  induction xs generalizing base with
  | nil => cases h
  | cons x rest ih =>
    simp only [lookupArenaIdx] at h
    split at h
    · cases h; simp only [List.length_cons]; omega
    · obtain ⟨h1, h2⟩ := ih (base + 1) h; simp only [List.length_cons]; omega

private theorem lookupArenaIdx_inj (xs : List SExpr) (base : Nat) (e1 e2 : SExpr) (i : Nat)
    (h1 : lookupArenaIdx xs base e1 = some i) (h2 : lookupArenaIdx xs base e2 = some i) :
    e1 = e2 := by
  induction xs generalizing base with
  | nil => cases h1
  | cons x rest ih =>
    simp only [lookupArenaIdx] at h1 h2
    split at h1
    · rename_i he1; cases h1
      split at h2
      · rename_i he2; exact he1.trans he2.symm
      · have hge := (lookupArenaIdx_ge rest (i + 1) e2 i h2).1; omega
    · split at h2
      · cases h2; have hge := (lookupArenaIdx_ge rest (i + 1) e1 i h1).1; omega
      · exact ih (base + 1) h1 h2

def arenaIdsOfList (xs : List SExpr) (hlen : 1 + xs.length ≤ idBound) : ArenaIds where
  idOf := lookupArenaIdx xs 1
  bound := fun e i h => by have := (lookupArenaIdx_ge xs 1 e i h).2; omega
  inj := fun e1 e2 i h1 h2 => lookupArenaIdx_inj xs 1 e1 e2 i h1 h2

def witnessArenaIds : ArenaIds :=
  arenaIdsOfList [specWitnessLhs, specWitnessRhs] (by decide)

theorem shared_unequal_witness :
    (finalUnequalKey 1 2 == specUnequalKey 1 2) = false ∧
    let r1 := isDefEqWithSharedCache witnessArenaIds constIgnoringEnv 6 4 SharedDefEqCache.empty
      specWitnessLhs specWitnessRhs
    r1.1 = true ∧ specUnequalKey 1 2 ∈ r1.2.unequal ∧ finalUnequalKey 1 2 ∈ r1.2.equal ∧
    (isDefEqWithSharedCache witnessArenaIds constIgnoringEnv 6 4
      { equal := [], unequal := r1.2.unequal } specWitnessLhs specWitnessRhs).1 = true := by
  decide

def row (domain : String) (verdict : Bool) (tokens : List String) : String :=
  "[\"" ++ domain ++ "\"," ++ toString verdict ++ ",\"" ++ String.intercalate " " tokens ++ "\"]"

def lcg (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

def levelOfNat (n : Nat) : Level :=
  match n % 4 with | 0 => .zero | 1 => .succ .zero | 2 => .succ (.succ .zero) | _ => .succ (.succ (.succ .zero))

def boolDigit (b : Bool) : String := if b then "1" else "0"

def evictTag : EvictPolicy → String
  | .all => "evict_all" | .whnfOnly => "evict_whnf" | .typeOnly => "evict_type" | .specOnly => "evict_spec" | .keepEveryOther => "evict_half"

inductive TypingCaseKind where | erasedIllTyped | erasedTypeMismatch | wellTypedErased deriving DecidableEq, Repr
inductive ScopeCaseKind where | valid | univMismatch | constMissing | envRolledBack deriving DecidableEq, Repr
inductive SpecCaseKind where | ignoreArgDiff | idArgDiff | idArgSame deriving DecidableEq, Repr

def typingCaseTag : TypingCaseKind → String
  | .erasedIllTyped => "erased_ill_typed" | .erasedTypeMismatch => "erased_type_mismatch" | .wellTypedErased => "well_typed_erased"

def scopeCaseTag : ScopeCaseKind → String
  | .valid => "valid" | .univMismatch => "univ_mismatch" | .constMissing => "const_missing" | .envRolledBack => "env_rolled_back"

def specCaseTag : SpecCaseKind → String
  | .ignoreArgDiff => "ignore_arg_diff" | .idArgDiff => "id_arg_diff" | .idArgSame => "id_arg_same"

inductive SessionVector where
  | typingIsolation (kind : TypingCaseKind) (u v : Nat) (verdict : Bool)
  | scopeGuard (kind : ScopeCaseKind) (declU usedU envConst usedConst : Nat) (verdict : Bool)
  | specIsolation (kind : SpecCaseKind) (height : Nat) (verdict : Bool)
  | rollbackStream (seed idx u v : Nat) (policy : EvictPolicy) (verdicts : List Bool) (equiv : Bool)
deriving DecidableEq, Repr

def renderVector : SessionVector → String
  | .typingIsolation kind u v verdict => row "typing_isolation" verdict [typingCaseTag kind, toString u, toString v]
  | .scopeGuard kind declU usedU envConst usedConst verdict => row "scope_guard" verdict [scopeCaseTag kind, toString declU, toString usedU, toString envConst, toString usedConst]
  | .specIsolation kind height verdict => row "spec_isolation" verdict [specCaseTag kind, toString height]
  | .rollbackStream _ idx u v policy verdicts equiv => row "rollback_stream" equiv [toString idx, toString u, toString v, evictTag policy, String.intercalate "" (verdicts.map boolDigit)]

def typingIsolationTerm (kind : TypingCaseKind) (u : Nat) : SExpr :=
  let domLvl := levelOfNat u; let bodyLvl := levelOfNat (u + 1)
  match kind with
  | .erasedIllTyped => SExpr.app (.lam (.sort domLvl) (.sort bodyLvl)) (SExpr.app (.sort domLvl) (.sort domLvl))
  | .erasedTypeMismatch => SExpr.app (.lam (.sort domLvl) (.sort bodyLvl)) (SExpr.sort (.succ domLvl))
  | .wellTypedErased => SExpr.app (.lam (.sort (.succ domLvl)) (.sort bodyLvl)) (SExpr.sort domLvl)

def typingIsolationWCache (u : Nat) : List (SExpr × SExpr) :=
  let bodySort := SExpr.sort (levelOfNat (u + 1))
  [(typingIsolationTerm .erasedIllTyped u, bodySort), (typingIsolationTerm .erasedTypeMismatch u, bodySort)]

def typingIsolationVectors (seed : Nat) : List SessionVector :=
  let u := seed % 3; let v := (u + 1) % 4; let wcache := typingIsolationWCache u
  [.typingIsolation .erasedIllTyped u v (inferTypeWithWhnfCache [] 6 wcache [] 6 (typingIsolationTerm .erasedIllTyped u)).isSome,
   .typingIsolation .erasedTypeMismatch u v (inferTypeWithWhnfCache [] 6 wcache [] 6 (typingIsolationTerm .erasedTypeMismatch u)).isSome,
   .typingIsolation .wellTypedErased u v (inferTypeWithWhnfCache [] 6 wcache [] 6 (typingIsolationTerm .wellTypedErased u)).isSome]

def scopeBaseDecl (c1 : Nat) : Decl :=
  { name := c1, levelParams := [], ty := .sort (.succ .zero), val := some (.sort .zero), hint := .regular 1, isTheorem := false }

def scopeOriginEnv (c1 : Nat) : Env := [scopeBaseDecl c1]

def scopeTarget (envConst declU : Nat) : DeclScope :=
  { env := if envConst = 0 then [] else scopeOriginEnv envConst, levelParams := [declU] }

def scopeCacheEntry (usedU usedConst : Nat) : TypedCacheEntry :=
  { expr := SExpr.app (.lam (.sort (.succ .zero)) (.sort (.param usedU))) (.const usedConst []), ty := .sort (.succ (.param usedU)), info := { usedLevels := [usedU], usedConsts := [usedConst] } }

def scopeGuardVectors (seed : Nat) : List SessionVector :=
  let u := seed % 5 + 1; let v := u + 1; let c1 := seed % 7 + 10; let c2 := c1 + 1
  [.scopeGuard .valid u u c1 c1 (scopeVisibleGuard (scopeTarget c1 u) (scopeCacheEntry u c1).info),
   .scopeGuard .univMismatch v u c1 c1 (scopeVisibleGuard (scopeTarget c1 v) (scopeCacheEntry u c1).info),
   .scopeGuard .constMissing u u c1 c2 (scopeVisibleGuard (scopeTarget c1 u) (scopeCacheEntry u c2).info),
   .scopeGuard .envRolledBack u u 0 c1 (scopeVisibleGuard (scopeTarget 0 u) (scopeCacheEntry u c1).info)]

def specIsolationEnv (h : Nat) : Env :=
  [{ name := 2, levelParams := [], ty := .forallE (.sort (.succ (.succ .zero))) (.sort (.succ (.succ .zero))), val := some (.lam (.sort (.succ (.succ .zero))) (.bvar 0)), hint := .regular h, isTheorem := false },
   { name := 1, levelParams := [], ty := .forallE (.sort (.succ (.succ .zero))) (.sort (.succ .zero)), val := some (.lam (.sort (.succ (.succ .zero))) (.sort .zero)), hint := .regular h, isTheorem := false }]

def specIsolationPair : SpecCaseKind → SExpr × SExpr
  | .ignoreArgDiff => (SExpr.app (.const 1 []) (.sort .zero), SExpr.app (.const 1 []) (.sort (.succ .zero)))
  | .idArgDiff => (SExpr.app (.const 2 []) (.sort .zero), SExpr.app (.const 2 []) (.sort (.succ .zero)))
  | .idArgSame => (SExpr.app (.const 2 []) (.sort .zero), SExpr.app (.const 2 []) (.sort .zero))

def specIsolationArenaIds : ArenaIds :=
  arenaIdsOfList [SExpr.app (.const 1 []) (.sort .zero), SExpr.app (.const 1 []) (.sort (.succ .zero)), SExpr.app (.const 2 []) (.sort .zero), SExpr.app (.const 2 []) (.sort (.succ .zero))] (by decide)

def specIsolationVectors (seed : Nat) : List SessionVector :=
  let h := seed % 4 + 1; let env := specIsolationEnv h
  let pIgnore := specIsolationPair .ignoreArgDiff; let pIdDiff := specIsolationPair .idArgDiff; let pIdSame := specIsolationPair .idArgSame
  let r1 := isDefEqWithSpecCache env 8 4 [] pIgnore.1 pIgnore.2
  let r2 := isDefEqWithSpecCache env 8 4 r1.2 pIgnore.1 pIgnore.2
  let r3 := isDefEqWithSpecCache env 8 4 r2.2 pIdDiff.1 pIdDiff.2
  let r4 := isDefEqWithSpecCache env 8 4 r3.2 pIdDiff.1 pIdDiff.2
  let r5 := isDefEqWithSpecCache env 8 4 r4.2 pIdSame.1 pIdSame.2
  [.specIsolation .ignoreArgDiff h (r1.1 && r2.1), .specIsolation .idArgDiff h (r3.1 || r4.1), .specIsolation .idArgSame h r5.1]

def rollbackStreamPolicy (seed idx : Nat) : EvictPolicy :=
  match (lcg (seed + idx * 17) / 16 + idx) % 5 with | 0 => .all | 1 => .whnfOnly | 2 => .typeOnly | 3 => .specOnly | _ => .keepEveryOther

def rollbackStreamEvents (seed idx : Nat) : List SessionEvent :=
  let s := lcg (seed + idx * 17); let u := (s / 7 + idx) % 3 + 1; let v := u + 1; let baseId := 100 + idx * 10
  let evictPol := rollbackStreamPolicy seed idx
  let dValidBase : Decl := { name := baseId, levelParams := [u], ty := .sort (.succ (.param u)), val := some (.sort (.param u)), hint := .regular 1, isTheorem := false }
  let dBadType : Decl := { name := baseId + 1, levelParams := [u], ty := .sort (.param u), val := some (.sort (.param u)), hint := .regular 1, isTheorem := false }
  let dUnknownConst : Decl := { name := baseId + 2, levelParams := [], ty := .sort (.succ .zero), val := some (.const (baseId + 99) []), hint := .regular 1, isTheorem := false }
  let dUnivMismatch : Decl := { name := baseId + 3, levelParams := [v], ty := .sort (.succ (.param u)), val := some (.sort (.param u)), hint := .regular 1, isTheorem := false }
  let dReuseAfterReject : Decl := { name := baseId + 1, levelParams := [u], ty := .sort (.succ (.param u)), val := some (.const baseId [.param u]), hint := .regular 2, isTheorem := false }
  let dDuplicate : Decl := { name := baseId, levelParams := [u], ty := .sort (.succ (.param u)), val := some (.sort (.param u)), hint := .regular 1, isTheorem := false }
  let dBadThm : Decl := { name := baseId + 4, levelParams := [], ty := .sort (.succ .zero), val := some (.sort .zero), hint := .irreducible, isTheorem := true }
  let dValidAfterEvict : Decl := { name := baseId + 5, levelParams := [u], ty := .sort (.succ (.param u)), val := some (.const (baseId + 1) [.param u]), hint := .regular 3, isTheorem := false }
  [.checkDecl dValidBase, .checkDecl dBadType, .checkDecl dUnknownConst, .evict evictPol, .checkDecl dUnivMismatch, .checkDecl dReuseAfterReject, .checkDecl dDuplicate, .evict .all, .checkDecl dBadThm, .checkDecl dValidAfterEvict]

def rollbackStreamVector (seed idx : Nat) : SessionVector :=
  let s := lcg (seed + idx * 17); let u := (s / 7 + idx) % 3 + 1; let v := u + 1
  let events := rollbackStreamEvents seed idx
  let sessRes := runSession SessionState.empty 10 8 4 events; let freshRes := runFresh [] 10 8 4 events
  .rollbackStream seed idx u v (rollbackStreamPolicy seed idx) sessRes.1 (decide (sessRes.1 = freshRes.1 && sessRes.2.env = freshRes.2))

def structuredVectors (seed : Nat) : List SessionVector :=
  (List.range 8).flatMap fun n => let s := lcg (seed + n * 31); typingIsolationVectors s ++ scopeGuardVectors s ++ specIsolationVectors s ++ [rollbackStreamVector seed n]

def vectors (seed : Nat) : List String := (structuredVectors seed).map renderVector

def SessionVectorSound : SessionVector → Prop
  | .typingIsolation kind u v verdict =>
    v = (u + 1) % 4 ∧ WhnfCacheSound [] 6 (typingIsolationWCache u) ∧
    whnfFuel [] 6 (typingIsolationTerm kind u) = some (.sort (levelOfNat (u + 1))) ∧
    verdict = (inferTypeWithWhnfCache [] 6 (typingIsolationWCache u) [] 6 (typingIsolationTerm kind u)).isSome ∧
    verdict = (inferTypeFuel [] 6 [] 6 (typingIsolationTerm kind u)).isSome ∧
    verdict = (kind == .wellTypedErased)
  | .scopeGuard kind declU usedU envConst usedConst verdict =>
    let scope := scopeTarget envConst declU; let entry := scopeCacheEntry usedU usedConst
    verdict = scopeVisibleGuard scope entry.info ∧
    (verdict = true ↔ ExprInScope scope entry.expr) ∧
    (kind = .valid ∨ kind = .univMismatch ∨ kind = .envRolledBack → (verdict = true ↔ ReusableSoundly scope 6 6 entry)) ∧
    (kind = .constMissing → verdict = false ∧ inferTypeFuel scope.env 6 [] 6 entry.expr = none)
  | .specIsolation kind h verdict =>
    let env := specIsolationEnv h; let pair := specIsolationPair kind
    verdict = isDefEqNoCache env 8 4 pair.1 pair.2 ∧
    verdict = (isDefEqWithSpecCache env 8 4 [] pair.1 pair.2).1 ∧
    verdict = (isDefEqWithSharedCache specIsolationArenaIds env 8 4 SharedDefEqCache.empty pair.1 pair.2).1 ∧
    (verdict = true → SConvertible env pair.1 pair.2) ∧
    (kind = .ignoreArgDiff → specAttempt env 4 pair.1 pair.2 = false ∧ verdict = true)
  | .rollbackStream seed idx u v policy verdicts equiv =>
    let s := lcg (seed + idx * 17); let events := rollbackStreamEvents seed idx
    u = (s / 7 + idx) % 3 + 1 ∧ v = u + 1 ∧ policy = rollbackStreamPolicy seed idx ∧ equiv = true ∧
    verdicts = (runSession SessionState.empty 10 8 4 events).1 ∧ verdicts = (runFresh [] 10 8 4 events).1 ∧
    (runSession SessionState.empty 10 8 4 events).2.env = (runFresh [] 10 8 4 events).2 ∧
    SessionEvent.evict policy ∈ events ∧ SessionEvent.evict .all ∈ events

theorem typingIsolationWCache_sound (u : Nat) : WhnfCacheSound [] 6 (typingIsolationWCache u) := by
  intro e r hmem
  simp only [typingIsolationWCache, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h <;> (cases h; simp only [typingIsolationTerm, whnfFuel, SExpr.instAt])

private theorem typingIsolation_case_eval (kind : TypingCaseKind) (u : Nat) (hu : u < 3) :
    whnfFuel [] 6 (typingIsolationTerm kind u) = some (.sort (levelOfNat (u + 1))) ∧
    (inferTypeFuel [] 6 [] 6 (typingIsolationTerm kind u)).isSome = (kind == .wellTypedErased) := by
  have huCases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases huCases with rfl | rfl | rfl <;> cases kind <;> decide

private theorem typingIsolation_one_sound (kind : TypingCaseKind) (u : Nat) (hu : u < 3) :
    SessionVectorSound (.typingIsolation kind u ((u + 1) % 4)
      (inferTypeWithWhnfCache [] 6 (typingIsolationWCache u) [] 6 (typingIsolationTerm kind u)).isSome) := by
  have hwc := typingIsolationWCache_sound u
  obtain ⟨hwhnf, hinf⟩ := typingIsolation_case_eval kind u hu
  have hiso := typing_isolation_sound [] 6 (typingIsolationWCache u) hwc [] 6 (typingIsolationTerm kind u)
  exact ⟨rfl, hwc, hwhnf, rfl, by rw [hiso], by rw [hiso, hinf]⟩

theorem typingIsolationVectors_sound (seed : Nat) :
    ∀ v ∈ typingIsolationVectors seed, SessionVectorSound v := by
  intro v hv; have hu : seed % 3 < 3 := Nat.mod_lt seed (by decide)
  simp only [typingIsolationVectors, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> exact typingIsolation_one_sound _ (seed % 3) hu

private theorem scopeOriginEnv_closed (c1 : Nat) : EnvClosed (scopeOriginEnv c1) := by
  intro c d hlu k hk; simp only [scopeOriginEnv, lookupDecl, scopeBaseDecl] at hlu
  split at hlu
  · cases hlu; simp [Decl.usedConsts, SExpr.usedConsts] at hk
  · cases hlu

private theorem scopeTarget_closed (envConst declU : Nat) : EnvClosed (scopeTarget envConst declU).env := by
  simp only [scopeTarget]; split
  · exact envClosed_empty
  · exact scopeOriginEnv_closed envConst

private theorem scopeEntry_derived (u c1 : Nat) : EntryDerivedIn (scopeOriginEnv c1) 6 6 (scopeCacheEntry u c1) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk
    simp only [scopeCacheEntry, SExpr.usedConsts, List.append_nil, List.nil_append, List.mem_singleton] at hk
    subst hk; simp only [containsConst, scopeOriginEnv, lookupDecl, scopeBaseDecl, beq_self_eq_true, ↓reduceIte, Option.isSome_some]
  · simp only [inferTypeFuel, inferTypeWithWhnfCache, scopeCacheEntry, scopeOriginEnv, lookupDecl, scopeBaseDecl,
      beq_self_eq_true, ↓reduceIte, List.length_nil, SExpr.substLevels, levelSubst, whnfWithCache, lookupWhnf, whnfFuel,
      isDefEqUnfolded, SExpr.instAt, decide_true, Bool.true_or]

private theorem scopeGuard_reuse_sound (kind : ScopeCaseKind) (declU usedU envConst c1 : Nat)
    (hnotMissing : kind ≠ .constMissing)
    (hcon : ConsistentEnvs (scopeOriginEnv c1) (scopeTarget envConst declU).env) :
    SessionVectorSound (.scopeGuard kind declU usedU envConst c1
      (scopeVisibleGuard (scopeTarget envConst declU) (scopeCacheEntry usedU c1).info)) :=
  ⟨rfl, scope_visibility_guard_iff _ _,
   fun _ => (reuse_sound_iff_guarded (scopeOriginEnv c1) (scopeTarget envConst declU) 6 6
     (scopeCacheEntry usedU c1) (scopeOriginEnv_closed c1) (scopeTarget_closed envConst declU)
     hcon (scopeEntry_derived usedU c1)).symm,
   fun h => False.elim (hnotMissing h)⟩

theorem scopeGuardVectors_sound (seed : Nat) :
    ∀ v ∈ scopeGuardVectors seed, SessionVectorSound v := by
  intro v hv; have hc1ne0 : seed % 7 + 10 ≠ 0 := by omega
  have hconSelf : ConsistentEnvs (scopeOriginEnv (seed % 7 + 10)) (scopeOriginEnv (seed % 7 + 10)) :=
    fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)
  simp only [scopeGuardVectors, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact scopeGuard_reuse_sound .valid _ _ _ _ (by decide) (by simp only [scopeTarget, hc1ne0, ↓reduceIte]; exact hconSelf)
  · exact scopeGuard_reuse_sound .univMismatch _ _ _ _ (by decide) (by simp only [scopeTarget, hc1ne0, ↓reduceIte]; exact hconSelf)
  · have hne : (seed % 7 + 10 == seed % 7 + 10 + 1) = false := beq_false_of_ne (by omega)
    refine ⟨rfl, scope_visibility_guard_iff _ _, (fun h => by rcases h with h | h | h <;> cases h), fun _ => ⟨?_, ?_⟩⟩
    · simp only [scopeVisibleGuard, scopeTarget, hc1ne0, ↓reduceIte, scopeCacheEntry, containsConst,
        scopeOriginEnv, lookupDecl, scopeBaseDecl, hne, Bool.false_eq_true, Option.isSome_none,
        List.all_cons, List.all_nil, Bool.and_false, Bool.false_and]
    · simp only [inferTypeFuel, inferTypeWithWhnfCache, scopeTarget, hc1ne0, ↓reduceIte, scopeCacheEntry,
        scopeOriginEnv, lookupDecl, scopeBaseDecl, hne, Bool.false_eq_true, whnfWithCache, lookupWhnf, whnfFuel]
  · exact scopeGuard_reuse_sound .envRolledBack _ _ _ _ (by decide) (by simp only [scopeTarget, ↓reduceIte]; intro _ _ _ _ h2; cases h2)

private theorem specIsolation_eval (h : Nat) (hh : 1 ≤ h ∧ h ≤ 4) :
    specAttempt (specIsolationEnv h) 4 (specIsolationPair .ignoreArgDiff).1 (specIsolationPair .ignoreArgDiff).2 = false ∧
    isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair .ignoreArgDiff).1 (specIsolationPair .ignoreArgDiff).2 = true ∧
    isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair .idArgDiff).1 (specIsolationPair .idArgDiff).2 = false ∧
    isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair .idArgSame).1 (specIsolationPair .idArgSame).2 = true := by
  have hhCases : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hhCases with rfl | rfl | rfl | rfl <;> decide

private theorem specIsolation_one_sound (kind : SpecCaseKind) (h : Nat) (verdict : Bool)
    (hverd : verdict = isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair kind).1 (specIsolationPair kind).2)
    (hign : kind = .ignoreArgDiff → specAttempt (specIsolationEnv h) 4 (specIsolationPair kind).1 (specIsolationPair kind).2 = false ∧ verdict = true) :
    SessionVectorSound (.specIsolation kind h verdict) := by
  have hsp := (spec_cache_preserves_verdict (specIsolationEnv h) 8 4 [] (specIsolationPair kind).1 (specIsolationPair kind).2 (fun _ _ hm => nomatch hm)).1
  have hsh := (shared_unequal_cache_preserves_verdict specIsolationArenaIds (specIsolationEnv h) 8 4 SharedDefEqCache.empty
    (specIsolationPair kind).1 (specIsolationPair kind).2 (sharedDefEqCacheValid_empty _ _ _ _)).1
  refine ⟨hverd, hverd.trans hsp.symm, hverd.trans hsh.symm, fun htrue => ?_, hign⟩
  exact spec_cache_sound_wrt_convertible (specIsolationEnv h) 8 4 [] _ _ ((hverd.trans hsp.symm).symm.trans htrue)

theorem specIsolationVectors_sound (seed : Nat) :
    ∀ v ∈ specIsolationVectors seed, SessionVectorSound v := by
  intro v hv; let h := seed % 4 + 1; have hh : 1 ≤ h ∧ h ≤ 4 := by omega
  let env := specIsolationEnv h
  let pIgnore := specIsolationPair .ignoreArgDiff; let pIdDiff := specIsolationPair .idArgDiff; let pIdSame := specIsolationPair .idArgSame
  let r1 := isDefEqWithSpecCache env 8 4 [] pIgnore.1 pIgnore.2
  let r2 := isDefEqWithSpecCache env 8 4 r1.2 pIgnore.1 pIgnore.2
  let r3 := isDefEqWithSpecCache env 8 4 r2.2 pIdDiff.1 pIdDiff.2
  let r4 := isDefEqWithSpecCache env 8 4 r3.2 pIdDiff.1 pIdDiff.2
  let r5 := isDefEqWithSpecCache env 8 4 r4.2 pIdSame.1 pIdSame.2
  have h1 := spec_cache_preserves_verdict env 8 4 [] pIgnore.1 pIgnore.2 (fun _ _ hm => nomatch hm)
  have h2 := spec_cache_preserves_verdict env 8 4 r1.2 pIgnore.1 pIgnore.2 h1.2
  have h3 := spec_cache_preserves_verdict env 8 4 r2.2 pIdDiff.1 pIdDiff.2 h2.2
  have h4 := spec_cache_preserves_verdict env 8 4 r3.2 pIdDiff.1 pIdDiff.2 h3.2
  have h5 := spec_cache_preserves_verdict env 8 4 r4.2 pIdSame.1 pIdSame.2 h4.2
  obtain ⟨hIgnSpecFail, hIgnTrue, _, _⟩ := specIsolation_eval h hh
  simp only [specIsolationVectors, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · have hverd : (r1.1 && r2.1) = isDefEqNoCache env 8 4 pIgnore.1 pIgnore.2 := by rw [h1.1, h2.1, Bool.and_self]
    exact specIsolation_one_sound .ignoreArgDiff h (r1.1 && r2.1) hverd (fun _ => ⟨hIgnSpecFail, hverd.trans hIgnTrue⟩)
  · exact specIsolation_one_sound .idArgDiff h (r3.1 || r4.1) (by rw [h3.1, h4.1, Bool.or_self]) (fun hk => nomatch hk)
  · exact specIsolation_one_sound .idArgSame h r5.1 h5.1 (fun hk => nomatch hk)

theorem rollbackStreamVector_sound (seed idx : Nat) :
    SessionVectorSound (rollbackStreamVector seed idx) := by
  have heq := empty_session_equiv_fresh 10 8 4 (rollbackStreamEvents seed idx)
  refine ⟨rfl, rfl, rfl, by simp only [heq.1, heq.2, Bool.and_self, decide_true], rfl, heq.1, heq.2,
    by simp only [rollbackStreamEvents, List.mem_cons, true_or, or_true],
    by simp only [rollbackStreamEvents, List.mem_cons, true_or, or_true]⟩

theorem structuredVectors_sound (seed : Nat) :
    ∀ v ∈ structuredVectors seed, SessionVectorSound v := by
  intro v hv
  simp only [structuredVectors, List.mem_flatMap, List.mem_append, List.mem_singleton] at hv
  rcases hv with ⟨n, _, ((hv | hv) | hv) | rfl⟩
  · exact typingIsolationVectors_sound (lcg (seed + n * 31)) v hv
  · exact scopeGuardVectors_sound (lcg (seed + n * 31)) v hv
  · exact specIsolationVectors_sound (lcg (seed + n * 31)) v hv
  · exact rollbackStreamVector_sound seed n

private def takeUntilChar (sep : Char) : List Char → Option (List Char × List Char)
  | [] => none | c :: cs => if c = sep then some ([], cs) else (takeUntilChar sep cs).map fun (p, r) => (c :: p, r)
private def splitSpaceNonEmpty : List Char → List (List Char)
  | [] => [[]] | c :: cs => if c = ' ' then [] :: splitSpaceNonEmpty cs else match splitSpaceNonEmpty cs with | [] => [[c]] | w :: ws => (c :: w) :: ws
private def splitSpaceChars : List Char → List (List Char) | [] => [] | c :: cs => splitSpaceNonEmpty (c :: cs)
private def parseBoolChars : List Char → Option Bool | ['t', 'r', 'u', 'e'] => some true | ['f', 'a', 'l', 's', 'e'] => some false | _ => none

private def decodeRawRowChars (cs : List Char) : Option (List Char × Bool × List (List Char)) :=
  match cs with
  | '[' :: '"' :: r0 => takeUntilChar '"' r0 >>= fun (domChars, r1) => match r1 with
    | ',' :: r2 => takeUntilChar ',' r2 >>= fun (verChars, r3) => parseBoolChars verChars >>= fun verdict => match r3 with
      | '"' :: r4 => takeUntilChar '"' r4 >>= fun (payChars, r5) => if r5 = [']'] then some (domChars, verdict, splitSpaceChars payChars) else none
      | _ => none
    | _ => none
  | _ => none

private def evalDecimalAux (acc : Nat) : List Nat → Nat | [] => acc | d :: ds => evalDecimalAux (acc * 10 + d) ds
private def evalDecimal (ds : List Nat) : Nat := evalDecimalAux 0 ds
private def isCanonicalDecimal : List Nat → Bool | [] => false | [d] => decide (d < 10) | d :: ds => decide (0 < d ∧ d < 10) && ds.all (fun x => decide (x < 10))
private def parseDigitChar : Char → Option Nat | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4 | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9 | _ => none
private def parseDigitChars : List Char → Option (List Nat) | [] => some [] | c :: cs => parseDigitChar c >>= fun d => parseDigitChars cs >>= fun ds => some (d :: ds)
private def parseNatChars (cs : List Char) : Option Nat := parseDigitChars cs >>= fun ds => if isCanonicalDecimal ds then some (evalDecimal ds) else none
private def parseBitChar : Char → Option Bool | '0' => some false | '1' => some true | _ => none
private def parseBitsChars : List Char → Option (List Bool) | [] => some [] | c :: cs => parseBitChar c >>= fun b => parseBitsChars cs >>= fun bs => some (b :: bs)
private def parseTypingKindChars (cs : List Char) : Option TypingCaseKind :=
  if cs == "erased_ill_typed".toList then some .erasedIllTyped else if cs == "erased_type_mismatch".toList then some .erasedTypeMismatch else if cs == "well_typed_erased".toList then some .wellTypedErased else none
private def parseScopeKindChars (cs : List Char) : Option ScopeCaseKind :=
  if cs == "valid".toList then some .valid else if cs == "univ_mismatch".toList then some .univMismatch else if cs == "const_missing".toList then some .constMissing else if cs == "env_rolled_back".toList then some .envRolledBack else none
private def parseSpecKindChars (cs : List Char) : Option SpecCaseKind :=
  if cs == "ignore_arg_diff".toList then some .ignoreArgDiff else if cs == "id_arg_diff".toList then some .idArgDiff else if cs == "id_arg_same".toList then some .idArgSame else none
private def parseEvictTagChars (cs : List Char) : Option EvictPolicy :=
  if cs == "evict_all".toList then some .all else if cs == "evict_whnf".toList then some .whnfOnly else if cs == "evict_type".toList then some .typeOnly else if cs == "evict_spec".toList then some .specOnly else if cs == "evict_half".toList then some .keepEveryOther else none

inductive DecodedRow where
  | typingIsolation (verdict : Bool) (kind : TypingCaseKind) (u v : Nat)
  | scopeGuard (verdict : Bool) (kind : ScopeCaseKind) (declU usedU envConst usedConst : Nat)
  | specIsolation (verdict : Bool) (kind : SpecCaseKind) (height : Nat)
  | rollbackStream (equiv : Bool) (idx u v : Nat) (policy : EvictPolicy) (verdicts : List Bool)
deriving DecidableEq, Repr

def DecodedRow.verdict : DecodedRow → Bool | .typingIsolation v _ _ _ | .scopeGuard v _ _ _ _ _ | .specIsolation v _ _ | .rollbackStream v _ _ _ _ _ => v
def SessionVector.verdict : SessionVector → Bool | .typingIsolation _ _ _ v | .scopeGuard _ _ _ _ _ v | .specIsolation _ _ v | .rollbackStream _ _ _ _ _ _ v => v
def DecodedRow.MatchesVector : DecodedRow → SessionVector → Prop
  | .typingIsolation v k u w, .typingIsolation k' u' w' v' => v = v' ∧ k = k' ∧ u = u' ∧ w = w'
  | .scopeGuard v k du uu ec uc, .scopeGuard k' du' uu' ec' uc' v' => v = v' ∧ k = k' ∧ du = du' ∧ uu = uu' ∧ ec = ec' ∧ uc = uc'
  | .specIsolation v k h, .specIsolation k' h' v' => v = v' ∧ k = k' ∧ h = h'
  | .rollbackStream eqv i u w pol bs, .rollbackStream _ i' u' w' pol' bs' eqv' => eqv = eqv' ∧ i = i' ∧ u = u' ∧ w = w' ∧ pol = pol' ∧ bs = bs'
  | _, _ => False
def DecodedRow.Sound (seed : Nat) : DecodedRow → Prop
  | .typingIsolation v k u w => SessionVectorSound (.typingIsolation k u w v)
  | .scopeGuard v k du uu ec uc => SessionVectorSound (.scopeGuard k du uu ec uc v)
  | .specIsolation v k h => SessionVectorSound (.specIsolation k h v)
  | .rollbackStream eqv i u w pol bs => SessionVectorSound (.rollbackStream seed i u w pol bs eqv)

private def decodeRowChars (cs : List Char) : Option DecodedRow :=
  decodeRawRowChars cs >>= fun (domain, verdict, tokens) =>
    if domain == "typing_isolation".toList then match tokens with
      | [tK, tU, tV] => parseTypingKindChars tK >>= fun k => parseNatChars tU >>= fun u => parseNatChars tV >>= fun v => some (.typingIsolation verdict k u v) | _ => none
    else if domain == "scope_guard".toList then match tokens with
      | [tK, tDU, tUU, tEC, tUC] => parseScopeKindChars tK >>= fun k => parseNatChars tDU >>= fun du => parseNatChars tUU >>= fun uu => parseNatChars tEC >>= fun ec => parseNatChars tUC >>= fun uc => some (.scopeGuard verdict k du uu ec uc) | _ => none
    else if domain == "spec_isolation".toList then match tokens with
      | [tK, tH] => parseSpecKindChars tK >>= fun k => parseNatChars tH >>= fun h => some (.specIsolation verdict k h) | _ => none
    else if domain == "rollback_stream".toList then match tokens with
      | [tI, tU, tV, tP, tB] => parseNatChars tI >>= fun i => parseNatChars tU >>= fun u => parseNatChars tV >>= fun v => parseEvictTagChars tP >>= fun p => parseBitsChars tB >>= fun bs => some (.rollbackStream verdict i u v p bs) | _ => none
    else none

def decodeRow (line : String) : Option DecodedRow := decodeRowChars line.toList
private def isCleanToken (s : String) : Bool := !s.toList.isEmpty && s.toList.all (fun c => c != ' ' && c != '"')
private theorem some_bind {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl
private theorem hbind {α β : Type} {o : Option α} {x : α} {f : α → Option β} {y} (h : o = some x) (hf : f x = y) : (o >>= f) = y := by rw [h]; exact hf

private theorem takeUntilChar_append (sep : Char) (pfx rest : List Char) (h : sep ∉ pfx) : takeUntilChar sep (pfx ++ sep :: rest) = some (pfx, rest) := by
  induction pfx with | nil => simp [takeUntilChar] | cons c cs ih =>
    have hne : c ≠ sep := fun heq => h (heq ▸ List.mem_cons_self); simp [takeUntilChar, hne, ih (fun hm => h (List.mem_cons_of_mem c hm))]

private theorem splitSpaceNonEmpty_clean (w : List Char) (h : ' ' ∉ w) : splitSpaceNonEmpty w = [w] := by
  induction w with | nil => rfl | cons c cs ih =>
    have hne : c ≠ ' ' := fun heq => h (heq ▸ List.mem_cons_self); simp [splitSpaceNonEmpty, hne, ih (fun hm => h (List.mem_cons_of_mem c hm))]

private theorem splitSpaceNonEmpty_append_space (w rest : List Char) (h : ' ' ∉ w) : splitSpaceNonEmpty (w ++ ' ' :: rest) = w :: splitSpaceNonEmpty rest := by
  induction w with | nil => simp [splitSpaceNonEmpty] | cons c cs ih =>
    have hne : c ≠ ' ' := fun heq => h (heq ▸ List.mem_cons_self); simp [splitSpaceNonEmpty, hne, ih (fun hm => h (List.mem_cons_of_mem c hm))]

private theorem splitSpaceNonEmpty_intercalate_cons (w : List Char) (ws : List (List Char)) (hclean : ∀ u ∈ w :: ws, ' ' ∉ u) : splitSpaceNonEmpty ([' '].intercalate (w :: ws)) = w :: ws := by
  induction ws generalizing w with
  | nil => simpa [List.intercalate] using splitSpaceNonEmpty_clean w (hclean w List.mem_cons_self)
  | cons w2 ws ih =>
    have hinter : [' '].intercalate (w :: w2 :: ws) = w ++ ' ' :: [' '].intercalate (w2 :: ws) := by simp [List.intercalate, List.intersperse]
    rw [hinter, splitSpaceNonEmpty_append_space w _ (hclean w List.mem_cons_self), ih w2 (fun u hu => hclean u (List.mem_cons_of_mem w hu))]

private theorem splitSpaceChars_intercalate (ws : List (List Char)) (hne : ∀ w ∈ ws, w ≠ []) (hcl : ∀ w ∈ ws, ' ' ∉ w) : splitSpaceChars ([' '].intercalate ws) = ws := by
  cases ws with
  | nil => rfl
  | cons w ws => cases hw : w with
    | nil => exact absurd hw (hne w List.mem_cons_self)
    | cons c cs =>
      have hhead : ∃ c' cs', [' '].intercalate ((c :: cs) :: ws) = c' :: cs' := by cases ws with
        | nil => exact ⟨c, cs, by simp [List.intercalate]⟩ | cons w2 ws2 => exact ⟨c, cs ++ ' ' :: [' '].intercalate (w2 :: ws2), by simp [List.intercalate, List.intersperse]⟩
      obtain ⟨c', cs', hcons⟩ := hhead; rw [hcons]; dsimp [splitSpaceChars]; rw [← hcons]
      exact splitSpaceNonEmpty_intercalate_cons (c :: cs) ws (by simpa [hw] using hcl)

private theorem intercalate_space_no_quote (ws : List (List Char)) (hq : ∀ w ∈ ws, '"' ∉ w) : '"' ∉ [' '].intercalate ws := by
  induction ws with
  | nil => simp [List.intercalate]
  | cons w ws ih => cases ws with
    | nil => simpa [List.intercalate] using hq w List.mem_cons_self
    | cons w2 ws2 =>
      have hinter : [' '].intercalate (w :: w2 :: ws2) = w ++ ' ' :: [' '].intercalate (w2 :: ws2) := by simp [List.intercalate, List.intersperse]
      rw [hinter]; intro hm; rcases List.mem_append.mp hm with h1 | h2
      · exact hq w List.mem_cons_self h1
      · rcases List.mem_cons.mp h2 with heq | h3; exact absurd heq (by decide); exact ih (fun u hu => hq u (List.mem_cons_of_mem w hu)) h3

private theorem isCleanToken_spec (t : String) (h : isCleanToken t = true) : t.toList ≠ [] ∧ ∀ c ∈ t.toList, c ≠ ' ' ∧ c ≠ '"' := by
  simp only [isCleanToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, bne_iff_ne] at h; exact h

private theorem decodeRawRowChars_row (domain : String) (verdict : Bool) (tokens : List String)
    (hdom : '"' ∉ domain.toList) (htoks : tokens.all isCleanToken = true) :
    decodeRawRowChars (row domain verdict tokens).toList = some (domain.toList, verdict, tokens.map String.toList) := by
  have ht : ∀ t ∈ tokens, t.toList ≠ [] ∧ ∀ c ∈ t.toList, c ≠ ' ' ∧ c ≠ '"' := fun t hm => isCleanToken_spec t (List.all_eq_true.mp htoks t hm)
  unfold decodeRawRowChars row
  have hlist : ("[\"" ++ domain ++ "\"," ++ toString verdict ++ ",\"" ++ String.intercalate " " tokens ++ "\"]").toList =
      '[' :: '"' :: (domain.toList ++ '"' :: ',' :: ((toString verdict).toList ++ ',' :: '"' :: ([' '].intercalate (tokens.map String.toList) ++ ['"', ']']))) := by
    simp only [String.toList_append, String.toList_intercalate, List.append_assoc]; rfl
  have hvc : ',' ∉ (toString verdict).toList := by cases verdict <;> decide
  have hvp : parseBoolChars (toString verdict).toList = some verdict := by cases verdict <;> rfl
  have hpq : '"' ∉ [' '].intercalate (tokens.map String.toList) := by
    apply intercalate_space_no_quote; intro w hw; obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hw; exact fun hq => (ht t hm).2 '"' hq |>.2 rfl
  have hsp : splitSpaceChars ([' '].intercalate (tokens.map String.toList)) = tokens.map String.toList := by
    apply splitSpaceChars_intercalate
    · intro w hw; obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hw; exact (ht t hm).1
    · intro w hw; obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hw; exact fun hs => (ht t hm).2 ' ' hs |>.1 rfl
  rw [hlist]; dsimp only
  simp only [takeUntilChar_append '"' domain.toList _ hdom, takeUntilChar_append ',' (toString verdict).toList _ hvc, hvp, takeUntilChar_append '"' _ _ hpq, hsp, some_bind, ↓reduceIte]

private theorem evalDecimalAux_shift (a b : Nat) (ds : List Nat) : evalDecimalAux (a + b) ds = a * 10 ^ ds.length + evalDecimalAux b ds := by
  induction ds generalizing a b with
  | nil => simp only [evalDecimalAux, List.length_nil, Nat.pow_zero, Nat.mul_one]
  | cons d ds ih => simp only [evalDecimalAux, List.length_cons, Nat.pow_succ]; rw [Nat.add_mul, Nat.add_assoc, ih (a * 10) (b * 10 + d), Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ds.length), ← Nat.mul_assoc]

private theorem evalDecimal_cons (d : Nat) (ds : List Nat) : evalDecimal (d :: ds) = d * 10 ^ ds.length + evalDecimal ds := by
  simpa [evalDecimal, evalDecimalAux] using evalDecimalAux_shift d 0 ds

private theorem parseDigitChar_digitChar (d : Nat) (h : d < 10) : parseDigitChar (Nat.digitChar d) = some d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem parseDigitChar_clean (c : Char) (d : Nat) (h : parseDigitChar c = some d) : c ≠ ' ' ∧ c ≠ '"' := by
  unfold parseDigitChar at h; split at h <;> (try cases h) <;> decide

private theorem parseDigitChars_clean (cs : List Char) (ds : List Nat) (h : parseDigitChars cs = some ds) : (ds ≠ [] → cs ≠ []) ∧ ∀ c ∈ cs, c ≠ ' ' ∧ c ≠ '"' := by
  induction cs generalizing ds with
  | nil => cases h; exact ⟨fun hne => absurd rfl hne, by simp⟩
  | cons c cs ih =>
    unfold parseDigitChars at h; cases hc : parseDigitChar c with | none => simp [hc] at h | some d =>
      cases hcs : parseDigitChars cs with | none => simp [hc, hcs] at h | some rest =>
        simp only [hc, hcs, some_bind, Option.some.injEq] at h; subst h; have ih' := ih rest hcs
        refine ⟨fun _ => List.cons_ne_nil _ _, fun x hx => ?_⟩
        cases List.mem_cons.mp hx with | inl he => subst he; exact parseDigitChar_clean x d hc | inr ht => exact ih'.2 x ht

private theorem toDigitsCore_spec (fuel n : Nat) (ds : List Char) (accDs : List Nat)
    (hlt : n < fuel) (hacc : parseDigitChars ds = some accDs) (hbd : ∀ d ∈ accDs, d < 10) :
    ∃ res : List Nat, parseDigitChars (Nat.toDigitsCore 10 fuel n ds) = some res ∧ res ≠ [] ∧ (∀ d ∈ res, d < 10) ∧
      (res.head? = some 0 → n = 0 ∧ res = 0 :: accDs) ∧ evalDecimal res = n * 10 ^ accDs.length + evalDecimal accDs := by
  induction fuel generalizing n ds accDs with
  | zero => omega
  | succ fuel ih =>
    have hunfold : Nat.toDigitsCore 10 (fuel + 1) n ds = if n / 10 = 0 then Nat.digitChar (n % 10) :: ds else Nat.toDigitsCore 10 fuel (n / 10) (Nat.digitChar (n % 10) :: ds) := rfl
    rw [hunfold]; have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
    have hpn : parseDigitChars (Nat.digitChar (n % 10) :: ds) = some ((n % 10) :: accDs) := by simp [parseDigitChars, parseDigitChar_digitChar (n % 10) hmod, hacc]
    have hbn : ∀ d ∈ (n % 10) :: accDs, d < 10 := fun d hd => by cases List.mem_cons.mp hd with | inl he => subst he; exact hmod | inr ht => exact hbd d ht
    by_cases hq : n / 10 = 0
    · simp only [hq, ↓reduceIte]
      have hn : n = n % 10 := by have hdm := Nat.div_add_mod n 10; rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm
      refine ⟨(n % 10) :: accDs, hpn, List.cons_ne_nil _ _, hbn, ?_, by rw [evalDecimal_cons, ← hn]⟩
      intro hh; simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨by omega, by rw [hh]⟩
    · simp only [hq, ↓reduceIte]
      obtain ⟨res, hp, hne, hrb, hh, hev⟩ := ih (n / 10) _ _ (by omega) hpn hbn
      refine ⟨res, hp, hne, hrb, fun h0 => absurd (hh h0).1 hq, ?_⟩
      rw [hev, List.length_cons, evalDecimal_cons, Nat.pow_succ]; have hdm := Nat.div_add_mod n 10
      have hmul : (n / 10) * (10 ^ accDs.length * 10) + (n % 10) * 10 ^ accDs.length = (10 * (n / 10) + n % 10) * 10 ^ accDs.length := by
        rw [Nat.add_mul, Nat.mul_comm 10 (n / 10), Nat.mul_assoc, Nat.mul_comm 10 (10 ^ accDs.length)]
      rw [← Nat.add_assoc, hmul, hdm]

private theorem parseNatChars_toString (n : Nat) : parseNatChars (toString n).toList = some n := by
  obtain ⟨res, hparse, hne, hbd, hhead, hev⟩ := toDigitsCore_spec (n + 1) n [] [] (Nat.lt_succ_self n) rfl (by simp)
  have hcan : isCanonicalDecimal res = true := by cases res with
    | nil => exact absurd rfl hne
    | cons d ds => cases ds with
      | nil => simp [isCanonicalDecimal, hbd d List.mem_cons_self]
      | cons y ys =>
        have hd_lt := hbd d List.mem_cons_self; have hd_ne0 : d ≠ 0 := fun h0 => by subst h0; cases (hhead rfl).2
        simp only [isCanonicalDecimal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]; exact ⟨⟨by omega, hd_lt⟩, fun x hx => hbd x (List.mem_cons_of_mem d hx)⟩
  have hev_n : evalDecimal res = n := by simpa [evalDecimal, evalDecimalAux] using hev
  rw [show (toString n).toList = Nat.toDigits 10 n by simp [toString, Nat.repr]]; unfold parseNatChars Nat.toDigits; rw [hparse, some_bind, hcan]; simp only [↓reduceIte, hev_n]

private theorem isCleanToken_toString (n : Nat) : isCleanToken (toString n) = true := by
  obtain ⟨res, hparse, hne, _, _, _⟩ := toDigitsCore_spec (n + 1) n [] [] (Nat.lt_succ_self n) rfl (by simp)
  have hcl := parseDigitChars_clean (Nat.toDigits 10 n) res hparse
  simp only [isCleanToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, bne_iff_ne, show (toString n).toList = Nat.toDigits 10 n by simp [toString, Nat.repr]]
  exact ⟨hcl.1 hne, hcl.2⟩

private theorem bits_toList (bs : List Bool) : (String.intercalate "" (bs.map boolDigit)).toList = bs.map fun b => if b then '1' else '0' := by
  induction bs with | nil => rfl | cons b bs ih => cases bs with
    | nil => cases b <;> rfl
    | cons b2 bs2 =>
      have hstep : (String.intercalate "" ((b :: b2 :: bs2).map boolDigit)).toList = (boolDigit b).toList ++ (String.intercalate "" ((b2 :: bs2).map boolDigit)).toList := by
        simp only [List.map_cons, String.toList_intercalate, List.intercalate, List.intersperse, List.flatten_cons]; rfl
      rw [hstep, ih]; cases b <;> rfl

private theorem parseBitsChars_bits (bs : List Bool) : parseBitsChars (String.intercalate "" (bs.map boolDigit)).toList = some bs := by
  rw [bits_toList]; induction bs with | nil => rfl | cons b bs ih => cases b <;> simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, parseBitsChars, parseBitChar, some_bind, ih]

private theorem bits_all_clean (bs : List Bool) : (bs.map fun x => if x then '1' else '0').all (fun c => c != ' ' && c != '"') = true := by
  induction bs with | nil => rfl | cons x _ ih => cases x <;> exact ih

private theorem isCleanToken_bits (bs : List Bool) (hne : bs ≠ []) : isCleanToken (String.intercalate "" (bs.map boolDigit)) = true := by
  rw [isCleanToken, bits_toList]; cases bs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have h1 : ((if b then '1' else '0') != ' ' && (if b then '1' else '0') != '"') = true := by cases b <;> decide
    simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, List.all_cons, h1, bits_all_clean bs, Bool.and_self]

private theorem parseTypingKind_roundtrip (k : TypingCaseKind) : parseTypingKindChars (typingCaseTag k).toList = some k := by cases k <;> decide
private theorem parseScopeKind_roundtrip (k : ScopeCaseKind) : parseScopeKindChars (scopeCaseTag k).toList = some k := by cases k <;> decide
private theorem parseSpecKind_roundtrip (k : SpecCaseKind) : parseSpecKindChars (specCaseTag k).toList = some k := by cases k <;> decide
private theorem parseEvictTag_roundtrip (p : EvictPolicy) : parseEvictTagChars (evictTag p).toList = some p := by cases p <;> decide

theorem decodeRow_renderVector_typingIsolation (k : TypingCaseKind) (u v : Nat) (verdict : Bool) :
    decodeRow (renderVector (.typingIsolation k u v verdict)) = some (.typingIsolation verdict k u v) := by
  have hk : isCleanToken (typingCaseTag k) = true := by cases k <;> decide
  unfold renderVector decodeRow decodeRowChars
  rw [decodeRawRowChars_row "typing_isolation" verdict _ (by decide) (by simp only [List.all_cons, List.all_nil, Bool.and_true, hk, isCleanToken_toString])]
  refine hbind rfl ?_; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact hbind (parseTypingKind_roundtrip k) (hbind (parseNatChars_toString u) (hbind (parseNatChars_toString v) rfl))

theorem decodeRow_renderVector_scopeGuard (k : ScopeCaseKind) (du uu ec uc : Nat) (verdict : Bool) :
    decodeRow (renderVector (.scopeGuard k du uu ec uc verdict)) = some (.scopeGuard verdict k du uu ec uc) := by
  have hk : isCleanToken (scopeCaseTag k) = true := by cases k <;> decide
  unfold renderVector decodeRow decodeRowChars
  rw [decodeRawRowChars_row "scope_guard" verdict _ (by decide) (by simp only [List.all_cons, List.all_nil, Bool.and_true, hk, isCleanToken_toString])]
  refine hbind rfl ?_; simp only [show ("scope_guard".toList == "typing_isolation".toList) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact hbind (parseScopeKind_roundtrip k) (hbind (parseNatChars_toString du) (hbind (parseNatChars_toString uu) (hbind (parseNatChars_toString ec) (hbind (parseNatChars_toString uc) rfl))))

theorem decodeRow_renderVector_specIsolation (k : SpecCaseKind) (h : Nat) (verdict : Bool) :
    decodeRow (renderVector (.specIsolation k h verdict)) = some (.specIsolation verdict k h) := by
  have hk : isCleanToken (specCaseTag k) = true := by cases k <;> decide
  unfold renderVector decodeRow decodeRowChars
  rw [decodeRawRowChars_row "spec_isolation" verdict _ (by decide) (by simp only [List.all_cons, List.all_nil, Bool.and_true, hk, isCleanToken_toString])]
  refine hbind rfl ?_; simp only [show ("spec_isolation".toList == "typing_isolation".toList) = false by decide, show ("spec_isolation".toList == "scope_guard".toList) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact hbind (parseSpecKind_roundtrip k) (hbind (parseNatChars_toString h) rfl)

theorem decodeRow_renderVector_rollbackStream (seed idx u v : Nat) (pol : EvictPolicy) (bs : List Bool) (eqv : Bool) (hne : bs ≠ []) :
    decodeRow (renderVector (.rollbackStream seed idx u v pol bs eqv)) = some (.rollbackStream eqv idx u v pol bs) := by
  have hp : isCleanToken (evictTag pol) = true := by cases pol <;> decide
  have hb : isCleanToken (String.intercalate "" (bs.map boolDigit)) = true := isCleanToken_bits bs hne
  unfold renderVector decodeRow decodeRowChars
  rw [decodeRawRowChars_row "rollback_stream" eqv _ (by decide) (by simp only [List.all_cons, List.all_nil, Bool.and_true, isCleanToken_toString, hp, hb])]
  refine hbind rfl ?_; simp only [show ("rollback_stream".toList == "typing_isolation".toList) = false by decide, show ("rollback_stream".toList == "scope_guard".toList) = false by decide, show ("rollback_stream".toList == "spec_isolation".toList) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact hbind (parseNatChars_toString idx) (hbind (parseNatChars_toString u) (hbind (parseNatChars_toString v) (hbind (parseEvictTag_roundtrip pol) (hbind (parseBitsChars_bits bs) rfl))))

private theorem runSession_checkDecl_ne_nil (s : SessionState) (F D S : Nat) (d : Decl) (rest : List SessionEvent) : (runSession s F D S (.checkDecl d :: rest)).1 ≠ [] := by unfold runSession; exact List.cons_ne_nil _ _
private theorem rollbackStream_verdicts_ne_nil (seed idx : Nat) : (runSession SessionState.empty 10 8 4 (rollbackStreamEvents seed idx)).1 ≠ [] := by unfold rollbackStreamEvents; exact runSession_checkDecl_ne_nil _ _ _ _ _ _

private theorem structuredVectors_rollback_wf (seed : Nat) (v : SessionVector) (hv : v ∈ structuredVectors seed) :
    ∀ s i u w pol bs eqv, v = .rollbackStream s i u w pol bs eqv → s = seed ∧ bs ≠ [] := by
  intro s i u w pol bs eqv heq; subst heq; simp only [structuredVectors, List.mem_flatMap, List.mem_append, List.mem_singleton] at hv
  rcases hv with ⟨n, _, ((h1 | h2) | h3) | h4⟩
  · simp only [typingIsolationVectors, List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with h | h | h <;> cases h
  · simp only [scopeGuardVectors, List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with h | h | h | h <;> cases h
  · simp only [specIsolationVectors, List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h | h | h <;> cases h
  · simp only [rollbackStreamVector, SessionVector.rollbackStream.injEq] at h4; exact ⟨h4.1, h4.2.2.2.2.2.1 ▸ rollbackStream_verdicts_ne_nil seed n⟩

theorem encodeCase_sound (seed : Nat) (v : SessionVector) (hv : v ∈ structuredVectors seed) :
    ∃ d : DecodedRow, decodeRow (renderVector v) = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed := by
  have hs := structuredVectors_sound seed v hv
  cases v with
  | typingIsolation k u w verd => exact ⟨.typingIsolation verd k u w, decodeRow_renderVector_typingIsolation k u w verd, rfl, ⟨rfl, rfl, rfl, rfl⟩, hs⟩
  | scopeGuard k du uu ec uc verd => exact ⟨.scopeGuard verd k du uu ec uc, decodeRow_renderVector_scopeGuard k du uu ec uc verd, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hs⟩
  | specIsolation k h verd => exact ⟨.specIsolation verd k h, decodeRow_renderVector_specIsolation k h verd, rfl, ⟨rfl, rfl, rfl⟩, hs⟩
  | rollbackStream s i u w pol bs eqv =>
    obtain ⟨hsEq, hne⟩ := structuredVectors_rollback_wf seed _ hv s i u w pol bs eqv rfl; subst hsEq
    exact ⟨.rollbackStream eqv i u w pol bs, decodeRow_renderVector_rollbackStream s i u w pol bs eqv hne, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hs⟩

theorem emitVectors_sound (seed : Nat) (line : String) (hline : line ∈ vectors seed) :
    ∃ v ∈ structuredVectors seed, ∃ d : DecodedRow, renderVector v = line ∧ decodeRow line = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed := by
  simp only [vectors, List.mem_map] at hline; rcases hline with ⟨v, hv, rfl⟩
  obtain ⟨d, hdec, hver, hm, hs⟩ := encodeCase_sound seed v hv; exact ⟨v, hv, d, rfl, hdec, hver, hm, hs⟩

theorem emitVectors_sound_iff (seed : Nat) (line : String) :
    line ∈ vectors seed ↔ ∃ v ∈ structuredVectors seed, ∃ d : DecodedRow, renderVector v = line ∧ decodeRow line = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed :=
  ⟨emitVectors_sound seed line, fun ⟨v, hv, _, hrend, _⟩ => List.mem_map.mpr ⟨v, hv, hrend⟩⟩

theorem vectors_sound (seed : Nat) :
    ∀ line ∈ vectors seed, ∃ v ∈ structuredVectors seed, ∃ d : DecodedRow, renderVector v = line ∧ decodeRow line = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed :=
  fun line hline => emitVectors_sound seed line hline

theorem structuredVectors_length (seed : Nat) : (structuredVectors seed).length = 88 := by
  simp only [structuredVectors, List.length_flatMap, List.length_append, typingIsolationVectors, scopeGuardVectors, specIsolationVectors, List.length_cons, List.length_nil]; decide

theorem vectors_length (seed : Nat) : (vectors seed).length = 88 := by simp only [vectors, List.length_map, structuredVectors_length]

end Proofseam.KCheck.Session
