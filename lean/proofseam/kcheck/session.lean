import proofseam.kcheck.defeq
import proofseam.kcheck.level

namespace Proofseam.KCheck.Session

open Proofseam.KCheck

def levelParams : Level → List Nat
  | .zero => []
  | .param id => [id]
  | .succ inner => levelParams inner
  | .max lhs rhs => levelParams lhs ++ levelParams rhs
  | .imax lhs rhs => levelParams lhs ++ levelParams rhs

def lookupLevel (pairs : List (Nat × Level)) (id : Nat) : Level :=
  match pairs with
  | [] => .param id
  | (k, v) :: rest => if k == id then v else lookupLevel rest id

def levelSubst (pairs : List (Nat × Level)) : Level → Level
  | .zero => .zero
  | .param id => lookupLevel pairs id
  | .succ inner => .succ (levelSubst pairs inner)
  | .max lhs rhs => .max (levelSubst pairs lhs) (levelSubst pairs rhs)
  | .imax lhs rhs => .imax (levelSubst pairs lhs) (levelSubst pairs rhs)

inductive SExpr where
  | bvar (idx : Nat)
  | sort (lvl : Level)
  | const (name : Nat) (levels : List Level)
  | app (fn arg : SExpr)
  | lam (dom body : SExpr)
  | forallE (dom body : SExpr)
deriving DecidableEq, Repr

namespace SExpr

def usedLevels : SExpr → List Nat
  | .bvar _ => []
  | .sort lvl => levelParams lvl
  | .const _ lvls => lvls.flatMap levelParams
  | .app fn arg => usedLevels fn ++ usedLevels arg
  | .lam dom body => usedLevels dom ++ usedLevels body
  | .forallE dom body => usedLevels dom ++ usedLevels body

def usedConsts : SExpr → List Nat
  | .bvar _ => []
  | .sort _ => []
  | .const name _ => [name]
  | .app fn arg => usedConsts fn ++ usedConsts arg
  | .lam dom body => usedConsts dom ++ usedConsts body
  | .forallE dom body => usedConsts dom ++ usedConsts body

def hasLooseBVarGe (cutoff : Nat) : SExpr → Bool
  | .bvar idx => decide (cutoff ≤ idx)
  | .sort _ => false
  | .const _ _ => false
  | .app fn arg => hasLooseBVarGe cutoff fn || hasLooseBVarGe cutoff arg
  | .lam dom body => hasLooseBVarGe cutoff dom || hasLooseBVarGe (cutoff + 1) body
  | .forallE dom body => hasLooseBVarGe cutoff dom || hasLooseBVarGe (cutoff + 1) body

def isClosed (e : SExpr) : Bool :=
  !e.hasLooseBVarGe 0

def liftBVars (cutoff amount : Nat) : SExpr → SExpr
  | .bvar idx => if cutoff ≤ idx then .bvar (idx + amount) else .bvar idx
  | .sort lvl => .sort lvl
  | .const name lvls => .const name lvls
  | .app fn arg => .app (liftBVars cutoff amount fn) (liftBVars cutoff amount arg)
  | .lam dom body => .lam (liftBVars cutoff amount dom) (liftBVars (cutoff + 1) amount body)
  | .forallE dom body =>
    .forallE (liftBVars cutoff amount dom) (liftBVars (cutoff + 1) amount body)

def instAt (offset : Nat) (val : SExpr) : SExpr → SExpr
  | .bvar idx =>
    if idx < offset then .bvar idx
    else if idx = offset then liftBVars 0 offset val
    else .bvar (idx - 1)
  | .sort lvl => .sort lvl
  | .const name lvls => .const name lvls
  | .app fn arg => .app (instAt offset val fn) (instAt offset val arg)
  | .lam dom body => .lam (instAt offset val dom) (instAt (offset + 1) val body)
  | .forallE dom body => .forallE (instAt offset val dom) (instAt (offset + 1) val body)

def substLevels (pairs : List (Nat × Level)) : SExpr → SExpr
  | .bvar idx => .bvar idx
  | .sort lvl => .sort (levelSubst pairs lvl)
  | .const name lvls => .const name (lvls.map (levelSubst pairs))
  | .app fn arg => .app (substLevels pairs fn) (substLevels pairs arg)
  | .lam dom body => .lam (substLevels pairs dom) (substLevels pairs body)
  | .forallE dom body => .forallE (substLevels pairs dom) (substLevels pairs body)

theorem instAt_closed (e val : SExpr) (offset : Nat) (h : hasLooseBVarGe offset e = false) :
    instAt offset val e = e := by
  induction e generalizing offset with
  | bvar idx =>
    simp only [hasLooseBVarGe, decide_eq_false_iff_not] at h
    have hlt : idx < offset := Nat.lt_of_not_le h
    simp only [instAt, hlt, ↓reduceIte]
  | sort _ => rfl
  | const _ _ => rfl
  | app fn arg ihf iha =>
    simp only [hasLooseBVarGe, Bool.or_eq_false_iff] at h
    simp only [instAt, ihf offset h.1, iha offset h.2]
  | lam dom body ihd ihb =>
    simp only [hasLooseBVarGe, Bool.or_eq_false_iff] at h
    simp only [instAt, ihd offset h.1, ihb (offset + 1) h.2]
  | forallE dom body ihd ihb =>
    simp only [hasLooseBVarGe, Bool.or_eq_false_iff] at h
    simp only [instAt, ihd offset h.1, ihb (offset + 1) h.2]

theorem mem_usedConsts_liftBVars (e : SExpr) (cutoff amount c : Nat)
    (h : c ∈ (liftBVars cutoff amount e).usedConsts) : c ∈ e.usedConsts := by
  induction e generalizing cutoff with
  | bvar idx =>
    simp only [liftBVars] at h
    split at h <;> simp [usedConsts] at h
  | sort _ => simp [liftBVars, usedConsts] at h
  | const name lvls => exact h
  | app fn arg ihf iha =>
    simp only [liftBVars, usedConsts, List.mem_append] at h ⊢
    rcases h with hl | hr
    · exact Or.inl (ihf cutoff hl)
    · exact Or.inr (iha cutoff hr)
  | lam dom body ihd ihb =>
    simp only [liftBVars, usedConsts, List.mem_append] at h ⊢
    rcases h with hl | hr
    · exact Or.inl (ihd cutoff hl)
    · exact Or.inr (ihb (cutoff + 1) hr)
  | forallE dom body ihd ihb =>
    simp only [liftBVars, usedConsts, List.mem_append] at h ⊢
    rcases h with hl | hr
    · exact Or.inl (ihd cutoff hl)
    · exact Or.inr (ihb (cutoff + 1) hr)

theorem mem_usedConsts_instAt (e val : SExpr) (offset c : Nat)
    (h : c ∈ (instAt offset val e).usedConsts) : c ∈ e.usedConsts ∨ c ∈ val.usedConsts := by
  induction e generalizing offset with
  | bvar idx =>
    simp only [instAt] at h
    split at h
    · simp [usedConsts] at h
    · split at h
      · exact Or.inr (mem_usedConsts_liftBVars val 0 offset c h)
      · simp [usedConsts] at h
  | sort _ => simp [instAt, usedConsts] at h
  | const name lvls => exact Or.inl h
  | app fn arg ihf iha =>
    simp only [instAt, usedConsts, List.mem_append] at h ⊢
    rcases h with hl | hr
    · rcases ihf offset hl with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases iha offset hr with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | lam dom body ihd ihb =>
    simp only [instAt, usedConsts, List.mem_append] at h ⊢
    rcases h with hl | hr
    · rcases ihd offset hl with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases ihb (offset + 1) hr with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | forallE dom body ihd ihb =>
    simp only [instAt, usedConsts, List.mem_append] at h ⊢
    rcases h with hl | hr
    · rcases ihd offset hl with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases ihb (offset + 1) hr with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

theorem usedConsts_substLevels (e : SExpr) (pairs : List (Nat × Level)) :
    (substLevels pairs e).usedConsts = e.usedConsts := by
  induction e with
  | bvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app fn arg ihf iha => simp only [substLevels, usedConsts, ihf, iha]
  | lam dom body ihd ihb => simp only [substLevels, usedConsts, ihd, ihb]
  | forallE dom body ihd ihb => simp only [substLevels, usedConsts, ihd, ihb]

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
  match env with
  | [] => none
  | d :: rest => if d.name == name then some d else lookupDecl rest name

def containsConst (env : Env) (name : Nat) : Bool :=
  (lookupDecl env name).isSome

def EnvClosed (env : Env) : Prop :=
  ∀ c d, lookupDecl env c = some d → ∀ k ∈ d.usedConsts, containsConst env k = true

def EnvPrefix (e1 e2 : Env) : Prop :=
  ∀ c d, lookupDecl e1 c = some d → lookupDecl e2 c = some d

def ConsistentEnvs (e1 e2 : Env) : Prop :=
  ∀ c d1 d2, lookupDecl e1 c = some d1 → lookupDecl e2 c = some d2 → d1 = d2

theorem envPrefix_consistent {e1 e2 : Env} (h : EnvPrefix e1 e2) : ConsistentEnvs e1 e2 := by
  intro c d1 d2 h1 h2
  have h1' := h c d1 h1
  rw [h1'] at h2
  exact Option.some.inj h2

theorem envPrefix_cons {env : Env} {d : Decl} (hf : containsConst env d.name = false) :
    EnvPrefix env (d :: env) := by
  intro c d' h
  have hne : d.name ≠ c := by
    intro heq
    subst heq
    simp only [containsConst, h, Option.isSome_some] at hf
    exact Bool.noConfusion hf
  have hbf : (d.name == c) = false := beq_false_of_ne hne
  simp only [lookupDecl, hbf, Bool.false_eq_true, ↓reduceIte, h]

theorem envClosed_empty : EnvClosed [] := by
  intro c d h
  cases h

theorem envClosed_cons {env : Env} {d : Decl}
    (hc : EnvClosed env)
    (hf : containsConst env d.name = false)
    (hd : ∀ k ∈ d.usedConsts, containsConst env k = true) :
    EnvClosed (d :: env) := by
  have hpre : EnvPrefix env (d :: env) := envPrefix_cons hf
  intro c d' h k hk
  simp only [lookupDecl] at h
  by_cases heq : d.name = c
  · simp only [heq, beq_self_eq_true, ↓reduceIte] at h
    cases h
    have hk' := hd k hk
    simp only [containsConst] at hk' ⊢
    cases hlu : lookupDecl env k with
    | none => simp [hlu] at hk'
    | some dk => rw [hpre k dk hlu]; rfl
  · have hbeq : (d.name == c) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    have hk' := hc c d' h k hk
    simp only [containsConst] at hk' ⊢
    cases hlu : lookupDecl env k with
    | none => simp [hlu] at hk'
    | some dk => rw [hpre k dk hlu]; rfl

theorem lookup_eq_of_consistent {e1 e2 : Env} {c : Nat}
    (hcon : ConsistentEnvs e1 e2)
    (h1 : containsConst e1 c = true)
    (h2 : containsConst e2 c = true) :
    lookupDecl e1 c = lookupDecl e2 c := by
  simp only [containsConst] at h1 h2
  cases hl1 : lookupDecl e1 c with
  | none => simp [hl1] at h1
  | some d1 =>
    cases hl2 : lookupDecl e2 c with
    | none => simp [hl2] at h2
    | some d2 => exact congrArg some (hcon c d1 d2 hl1 hl2)

def isRegularHint : ReducibilityHint → Bool
  | .regular _ => true
  | _ => false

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
        match d.val with
        | some v => whnfFuel env n (SExpr.substLevels (d.levelParams.zip lvls) v)
        | none => some (.const name lvls)
      else
        some (.const name lvls)
    | none => some (.const name lvls)
  | _ + 1, other => some other

theorem whnfFuel_preserves_consts (env : Env) (hc : EnvClosed env) (n : Nat) (e r : SExpr)
    (he : ∀ k ∈ e.usedConsts, containsConst env k = true)
    (hw : whnfFuel env n e = some r) :
    ∀ k ∈ r.usedConsts, containsConst env k = true := by
  induction n generalizing e r with
  | zero => cases hw
  | succ n ih =>
    cases e with
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at he
      have hfn : ∀ k ∈ fn.usedConsts, containsConst env k = true := fun k hk => he k (Or.inl hk)
      have harg : ∀ k ∈ arg.usedConsts, containsConst env k = true := fun k hk => he k (Or.inr hk)
      simp only [whnfFuel] at hw
      cases hwf : whnfFuel env n fn with
      | none => rw [hwf] at hw; cases hw
      | some g =>
        rw [hwf] at hw
        have hg := ih fn g hfn hwf
        cases g with
        | lam dom body =>
          have hbody : ∀ k ∈ (SExpr.instAt 0 arg body).usedConsts, containsConst env k = true := by
            intro k hk
            rcases SExpr.mem_usedConsts_instAt body arg 0 k hk with hb | ha
            · exact hg k (by simp [SExpr.usedConsts, hb])
            · exact harg k ha
          exact ih (SExpr.instAt 0 arg body) r hbody hw
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ =>
          cases hw
          intro k hk
          rcases List.mem_append.mp hk with h1 | h2
          · exact hg k h1
          · exact harg k h2
    | const name lvls =>
      simp only [whnfFuel] at hw
      cases hlu : lookupDecl env name with
      | none =>
        rw [hlu] at hw
        cases hw
        exact he
      | some d =>
        rw [hlu] at hw
        dsimp only at hw
        split at hw
        · cases hval : d.val with
          | none =>
            rw [hval] at hw
            cases hw
            exact he
          | some v =>
            rw [hval] at hw
            have hv : ∀ k ∈ (SExpr.substLevels (d.levelParams.zip lvls) v).usedConsts,
                containsConst env k = true := by
              intro k hk
              rw [SExpr.usedConsts_substLevels] at hk
              exact hc name d hlu k (by simp [Decl.usedConsts, hval, hk])
            exact ih _ r hv hw
        · cases hw
          exact he
    | bvar _ | sort _ | lam _ _ | forallE _ _ =>
      simp only [whnfFuel] at hw
      cases hw
      exact he

theorem whnfFuel_congr_envs (e1 e2 : Env)
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hcon : ConsistentEnvs e1 e2)
    (n : Nat) (e : SExpr)
    (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true)
    (h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true) :
    whnfFuel e1 n e = whnfFuel e2 n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    cases e with
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hfn1 : ∀ k ∈ fn.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inl hk)
      have hfn2 : ∀ k ∈ fn.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inl hk)
      have harg1 : ∀ k ∈ arg.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inr hk)
      have harg2 : ∀ k ∈ arg.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inr hk)
      simp only [whnfFuel]
      have hfeq := ih fn hfn1 hfn2
      rw [hfeq]
      cases hwf2 : whnfFuel e2 n fn with
      | none => rfl
      | some g =>
        cases g with
        | lam dom body =>
          have hwf1 : whnfFuel e1 n fn = some (.lam dom body) := hfeq.trans hwf2
          have hg1 := whnfFuel_preserves_consts e1 hc1 n fn (.lam dom body) hfn1 hwf1
          have hg2 := whnfFuel_preserves_consts e2 hc2 n fn (.lam dom body) hfn2 hwf2
          apply ih (SExpr.instAt 0 arg body)
          · intro k hk
            rcases SExpr.mem_usedConsts_instAt body arg 0 k hk with hb | ha
            · exact hg1 k (by simp [SExpr.usedConsts, hb])
            · exact harg1 k ha
          · intro k hk
            rcases SExpr.mem_usedConsts_instAt body arg 0 k hk with hb | ha
            · exact hg2 k (by simp [SExpr.usedConsts, hb])
            · exact harg2 k ha
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rfl
    | const name lvls =>
      have hn1 : containsConst e1 name = true := h1 name (by simp [SExpr.usedConsts])
      have hn2 : containsConst e2 name = true := h2 name (by simp [SExpr.usedConsts])
      have hlu := lookup_eq_of_consistent hcon hn1 hn2
      simp only [whnfFuel, hlu]
      cases hl2 : lookupDecl e2 name with
      | none => rfl
      | some d =>
        have hl1 : lookupDecl e1 name = some d := hlu.trans hl2
        dsimp only
        split
        · cases hval : d.val with
          | none => rfl
          | some v =>
            apply ih (SExpr.substLevels (d.levelParams.zip lvls) v)
            · intro k hk
              rw [SExpr.usedConsts_substLevels] at hk
              exact hc1 name d hl1 k (by simp [Decl.usedConsts, hval, hk])
            · intro k hk
              rw [SExpr.usedConsts_substLevels] at hk
              exact hc2 name d hl2 k (by simp [Decl.usedConsts, hval, hk])
        · rfl
    | bvar _ | sort _ | lam _ _ | forallE _ _ => rfl

theorem whnfFuel_mono_prefix (e1 e2 : Env)
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2)
    (n : Nat) (e : SExpr)
    (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) :
    whnfFuel e2 n e = whnfFuel e1 n e := by
  have h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true := by
    intro k hk
    have hk1 := h1 k hk
    simp only [containsConst] at hk1 ⊢
    cases hlu : lookupDecl e1 k with
    | none => simp [hlu] at hk1
    | some d => rw [hpre k d hlu]; rfl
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
            · have hlen : ls1.length = ls2.length := by
                have := congrArg List.length hl
                simp only [List.length_map] at this
                exact this
              rw [hl]
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hlen]
              cases lookupDecl env c1 with
              | none => rfl
              | some d =>
                dsimp only
                by_cases hreg :
                    (isRegularHint d.hint && d.levelParams.length == ls2.length && d.val.isSome) = true
                · simp only [hreg, ↓reduceIte]
                  exact isDefEqUnfolded_symm env specBudget xa xb
                · have hregf :
                      (isRegularHint d.hint && d.levelParams.length == ls2.length && d.val.isSome) = false :=
                    Bool.eq_false_iff.mpr hreg
                  simp only [hregf, Bool.false_eq_true, ↓reduceIte]
            · have h1 : (ls1.map Level.normalize == ls2.map Level.normalize) = false :=
                beq_false_of_ne hl
              have h2 : (ls2.map Level.normalize == ls1.map Level.normalize) = false :=
                beq_false_of_ne (Ne.symm hl)
              simp only [beq_self_eq_true, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · have h1 : (c1 == c2) = false := beq_false_of_ne hc
            have h2 : (c2 == c1) = false := beq_false_of_ne (Ne.symm hc)
            simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rfl
      | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rfl
    | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ =>
      cases b with
      | app fb _ => cases fb <;> rfl
      | _ => rfl
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ =>
    cases b with
    | app fb _ => cases fb <;> rfl
    | _ => rfl

def isDefEqNoCache (env : Env) (fuel specBudget : Nat) (a b : SExpr) : Bool :=
  if fuel = 0 then false
  else if a = b then true
  else if specAttempt env specBudget a b then true
  else isDefEqUnfolded env fuel a b

def pairInCache (cache : List (SExpr × SExpr)) (a b : SExpr) : Bool :=
  cache.contains (a, b) || cache.contains (b, a)

def isDefEqWithSpecCache (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr) : Bool × List (SExpr × SExpr) :=
  if fuel = 0 then (false, cache)
  else if a = b then (true, cache)
  else match specArgs? env a b with
    | some (x, y) =>
      if pairInCache cache a b then
        (isDefEqUnfolded env fuel a b, cache)
      else if isDefEqUnfolded env specBudget x y then
        (true, cache)
      else
        (isDefEqUnfolded env fuel a b, (a, b) :: cache)
    | none => (isDefEqUnfolded env fuel a b, cache)

def SpecCacheValid (env : Env) (specBudget : Nat) (cache : List (SExpr × SExpr)) : Prop :=
  ∀ p q, (p, q) ∈ cache → specAttempt env specBudget p q = false

def SpecCacheClosed (env : Env) (cache : List (SExpr × SExpr)) : Prop :=
  ∀ p q, (p, q) ∈ cache →
    (∀ k ∈ p.usedConsts, containsConst env k = true) ∧
    (∀ k ∈ q.usedConsts, containsConst env k = true)

theorem spec_cache_preserves_verdict (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr)
    (hv : SpecCacheValid env specBudget cache) :
    (isDefEqWithSpecCache env fuel specBudget cache a b).1 =
      isDefEqNoCache env fuel specBudget a b ∧
    SpecCacheValid env specBudget (isDefEqWithSpecCache env fuel specBudget cache a b).2 := by
  unfold isDefEqWithSpecCache isDefEqNoCache
  by_cases hf : fuel = 0
  · simp only [hf, ↓reduceIte]
    exact ⟨trivial, hv⟩
  · simp only [hf, ↓reduceIte]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact ⟨trivial, hv⟩
    · simp only [hab, ↓reduceIte]
      unfold specAttempt
      cases hsp : specArgs? env a b with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, hv⟩
      | some xy =>
        rcases xy with ⟨x, y⟩
        by_cases hmem : pairInCache cache a b = true
        · simp only [hmem, ↓reduceIte]
          have hfail : specAttempt env specBudget a b = false := by
            simp only [pairInCache, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmem
            rcases hmem with h1 | h2
            · exact hv a b h1
            · rw [specAttempt_symm]
              exact hv b a h2
          simp only [specAttempt, hsp] at hfail
          simp only [hfail, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hv⟩
        · have hmemf : pairInCache cache a b = false := Bool.eq_false_iff.mpr hmem
          simp only [hmemf, Bool.false_eq_true, ↓reduceIte]
          by_cases hxy : isDefEqUnfolded env specBudget x y = true
          · simp only [hxy, ↓reduceIte]
            exact ⟨trivial, hv⟩
          · have hxyf : isDefEqUnfolded env specBudget x y = false := Bool.eq_false_iff.mpr hxy
            simp only [hxyf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, ?_⟩
            intro p q hpq
            rcases List.mem_cons.mp hpq with heq | hrest
            · cases heq
              simp only [specAttempt, hsp, hxyf]
            · exact hv p q hrest

theorem spec_failure_never_poisons_fallback (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr)
    (hfuel : fuel ≠ 0)
    (hfallback : isDefEqUnfolded env fuel a b = true) :
    (isDefEqWithSpecCache env fuel specBudget cache a b).1 = true := by
  unfold isDefEqWithSpecCache
  simp only [hfuel, ↓reduceIte]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
  · simp only [hab, ↓reduceIte]
    cases specArgs? env a b with
    | none => exact hfallback
    | some xy =>
      by_cases hmem : pairInCache cache a b = true
      · simp only [hmem, ↓reduceIte, hfallback]
      · have hmemf : pairInCache cache a b = false := Bool.eq_false_iff.mpr hmem
        simp only [hmemf, Bool.false_eq_true, ↓reduceIte]
        cases isDefEqUnfolded env specBudget xy.1 xy.2 <;> simp [hfallback]

theorem spec_cache_only_short_circuits_speculation (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr)
    (hfuel : fuel ≠ 0) (hab : a ≠ b) (hmem : pairInCache cache a b = true) :
    (isDefEqWithSpecCache env fuel specBudget cache a b).1 = isDefEqUnfolded env fuel a b := by
  unfold isDefEqWithSpecCache
  simp only [hfuel, hab, ↓reduceIte]
  cases specArgs? env a b with
  | none => rfl
  | some _ => simp only [hmem, ↓reduceIte]

inductive SConvertible (env : Env) : SExpr → SExpr → Prop where
  | refl (e : SExpr) : SConvertible env e e
  | symm {a b : SExpr} : SConvertible env a b → SConvertible env b a
  | trans {a b c : SExpr} : SConvertible env a b → SConvertible env b c → SConvertible env a c
  | sortNorm {u v : Level} : u.normalize = v.normalize → SConvertible env (.sort u) (.sort v)
  | constNorm {c : Nat} {ls1 ls2 : List Level} :
    ls1.map Level.normalize = ls2.map Level.normalize →
    SConvertible env (.const c ls1) (.const c ls2)
  | appCongr {f g a b : SExpr} :
    SConvertible env f g → SConvertible env a b → SConvertible env (.app f a) (.app g b)
  | beta (dom body arg : SExpr) :
    SConvertible env (.app (.lam dom body) arg) (SExpr.instAt 0 arg body)
  | delta {c : Nat} {ls : List Level} {d : Decl} {v : SExpr} :
    lookupDecl env c = some d →
    d.hint ≠ .irreducible →
    d.levelParams.length = ls.length →
    d.val = some v →
    SConvertible env (.const c ls) (SExpr.substLevels (d.levelParams.zip ls) v)

theorem whnfFuel_sound (env : Env) (n : Nat) (e r : SExpr)
    (hw : whnfFuel env n e = some r) : SConvertible env e r := by
  induction n generalizing e r with
  | zero => cases hw
  | succ n ih =>
    cases e with
    | app fn arg =>
      simp only [whnfFuel] at hw
      cases hwf : whnfFuel env n fn with
      | none => rw [hwf] at hw; cases hw
      | some g =>
        rw [hwf] at hw
        have hfg := ih fn g hwf
        cases g with
        | lam dom body =>
          exact .trans (.appCongr hfg (.refl arg)) (.trans (.beta dom body arg) (ih _ r hw))
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ =>
          cases hw
          exact .appCongr hfg (.refl arg)
    | const name lvls =>
      simp only [whnfFuel] at hw
      cases hlu : lookupDecl env name with
      | none => rw [hlu] at hw; cases hw; exact .refl _
      | some d =>
        rw [hlu] at hw
        dsimp only at hw
        by_cases hcond : (d.hint != .irreducible && d.levelParams.length == lvls.length) = true
        · simp only [hcond, ↓reduceIte] at hw
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
          cases hval : d.val with
          | none => rw [hval] at hw; cases hw; exact .refl _
          | some v =>
            rw [hval] at hw
            exact .trans (.delta hlu hcond.1 hcond.2 hval) (ih _ r hw)
        · have hcondf : (d.hint != .irreducible && d.levelParams.length == lvls.length) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hcondf, Bool.false_eq_true, ↓reduceIte] at hw
          cases hw
          exact .refl _
    | bvar _ | sort _ | lam _ _ | forallE _ _ =>
      simp only [whnfFuel] at hw
      cases hw
      exact .refl _

theorem isDefEqUnfolded_sound (env : Env) (n : Nat) (a b : SExpr)
    (h : isDefEqUnfolded env n a b = true) : SConvertible env a b := by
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
          rw [hb] at hred
          have hax := whnfFuel_sound env (n + 1) a x ha
          have hby := whnfFuel_sound env (n + 1) b y hb
          cases x with
          | sort u =>
            cases y with
            | sort v =>
              exact .trans hax (.trans (.sortNorm (of_decide_eq_true hred)) (.symm hby))
            | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
              have hxy := of_decide_eq_true hred
              cases hxy
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
            have hxy := of_decide_eq_true hred
            subst hxy
            exact .trans hax (.symm hby)

theorem spec_cache_sound_wrt_convertible (env : Env) (fuel specBudget : Nat)
    (cache : List (SExpr × SExpr)) (a b : SExpr)
    (h : (isDefEqWithSpecCache env fuel specBudget cache a b).1 = true) :
    SConvertible env a b := by
  unfold isDefEqWithSpecCache at h
  by_cases hf : fuel = 0
  · simp only [hf, ↓reduceIte] at h
    exact Bool.noConfusion h
  · simp only [hf, ↓reduceIte] at h
    by_cases hab : a = b
    · subst hab; exact .refl _
    · simp only [hab, ↓reduceIte] at h
      cases hsp : specArgs? env a b with
      | none =>
        rw [hsp] at h
        exact isDefEqUnfolded_sound env fuel a b h
      | some xy =>
        rw [hsp] at h
        rcases xy with ⟨x, y⟩
        by_cases hmem : pairInCache cache a b = true
        · simp only [hmem, ↓reduceIte] at h
          exact isDefEqUnfolded_sound env fuel a b h
        · have hmemf : pairInCache cache a b = false := Bool.eq_false_iff.mpr hmem
          simp only [hmemf, Bool.false_eq_true, ↓reduceIte] at h
          cases hxy : isDefEqUnfolded env specBudget x y with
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
                    · rename_i hcond
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      cases hlu : lookupDecl env c1 with
                      | none => rw [hlu] at hsp; cases hsp
                      | some d =>
                        rw [hlu] at hsp
                        dsimp only at hsp
                        split at hsp
                        · cases hsp
                          rcases hcond with ⟨hc, hl⟩
                          subst hc
                          exact .appCongr (.constNorm hl)
                            (isDefEqUnfolded_sound env specBudget x y hxy)
                        · cases hsp
                    · cases hsp
                  | _ => cases hsp
                | _ => cases hsp
              | _ => cases hsp
            | _ => cases hsp
          | false =>
            simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
            exact isDefEqUnfolded_sound env fuel a b h

theorem specCacheValid_mono_prefix (e1 e2 : Env) (specBudget : Nat)
    (cache : List (SExpr × SExpr))
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2)
    (hv : SpecCacheValid e1 specBudget cache)
    (hcl : SpecCacheClosed e1 cache) :
    SpecCacheValid e2 specBudget cache ∧ SpecCacheClosed e2 cache := by
  have hcon : ConsistentEnvs e1 e2 := envPrefix_consistent hpre
  have liftConst : ∀ k, containsConst e1 k = true → containsConst e2 k = true := by
    intro k hk
    simp only [containsConst] at hk ⊢
    cases hl : lookupDecl e1 k with
    | none => simp [hl] at hk
    | some d => rw [hpre k d hl]; rfl
  constructor
  · intro p q hpq
    have hfail := hv p q hpq
    obtain ⟨hp1, hq1⟩ := hcl p q hpq
    have hp2 : ∀ k ∈ p.usedConsts, containsConst e2 k = true := fun k hk => liftConst k (hp1 k hk)
    have hq2 : ∀ k ∈ q.usedConsts, containsConst e2 k = true := fun k hk => liftConst k (hq1 k hk)
    cases p with
    | app fp xp =>
      cases fp with
      | const c1 ls1 =>
        cases q with
        | app fq xq =>
          cases fq with
          | const c2 ls2 =>
            have hc1in : containsConst e1 c1 = true := hp1 c1 (by simp [SExpr.usedConsts])
            have hc2in : containsConst e2 c1 = true := liftConst c1 hc1in
            have hlueq : lookupDecl e1 c1 = lookupDecl e2 c1 :=
              lookup_eq_of_consistent hcon hc1in hc2in
            simp only [specAttempt, specArgs?, ← hlueq] at hfail ⊢
            by_cases hcond : (c1 == c2 && ls1.map Level.normalize == ls2.map Level.normalize) = true
            · simp only [hcond, ↓reduceIte] at hfail ⊢
              cases hlu : lookupDecl e1 c1 with
              | none => rfl
              | some d =>
                rw [hlu] at hfail
                dsimp only at hfail ⊢
                by_cases hreg :
                    (isRegularHint d.hint && d.levelParams.length == ls1.length && d.val.isSome) = true
                · simp only [hreg, ↓reduceIte] at hfail ⊢
                  have hx1 : ∀ k ∈ xp.usedConsts, containsConst e1 k = true :=
                    fun k hk => hp1 k (by simp [SExpr.usedConsts, hk])
                  have hx2 : ∀ k ∈ xp.usedConsts, containsConst e2 k = true :=
                    fun k hk => hp2 k (by simp [SExpr.usedConsts, hk])
                  have hy1 : ∀ k ∈ xq.usedConsts, containsConst e1 k = true :=
                    fun k hk => hq1 k (by simp [SExpr.usedConsts, hk])
                  have hy2 : ∀ k ∈ xq.usedConsts, containsConst e2 k = true :=
                    fun k hk => hq2 k (by simp [SExpr.usedConsts, hk])
                  rw [← isDefEqUnfolded_congr_envs e1 e2 hc1 hc2 hcon specBudget xp xq hx1 hx2 hy1 hy2]
                  exact hfail
                · have hregf :
                      (isRegularHint d.hint && d.levelParams.length == ls1.length && d.val.isSome) = false :=
                    Bool.eq_false_iff.mpr hreg
                  simp only [hregf, Bool.false_eq_true, ↓reduceIte]
            · have hcondf : (c1 == c2 && ls1.map Level.normalize == ls2.map Level.normalize) = false :=
                Bool.eq_false_iff.mpr hcond
              simp only [hcondf, Bool.false_eq_true, ↓reduceIte]
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  · intro p q hpq
    obtain ⟨hp1, hq1⟩ := hcl p q hpq
    exact ⟨fun k hk => liftConst k (hp1 k hk), fun k hk => liftConst k (hq1 k hk)⟩

def lookupWhnf (wcache : List (SExpr × SExpr)) (e : SExpr) : Option SExpr :=
  match wcache with
  | [] => none
  | (k, v) :: rest => if k == e then some v else lookupWhnf rest e

def whnfWithCache (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) (e : SExpr) :
    Option SExpr :=
  match lookupWhnf wcache e with
  | some r => some r
  | none => whnfFuel env F e

def WhnfCacheSound (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) : Prop :=
  ∀ e r, (e, r) ∈ wcache → whnfFuel env F e = some r

theorem lookupWhnf_mem (wcache : List (SExpr × SExpr)) (e r : SExpr)
    (h : lookupWhnf wcache e = some r) : (e, r) ∈ wcache := by
  induction wcache with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨k, v⟩
    simp only [lookupWhnf] at h
    by_cases hke : k = e
    · subst hke
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases h
      exact List.mem_cons_self
    · have hbf : (k == e) = false := beq_false_of_ne hke
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem (k, v) (ih h)

theorem whnfWithCache_eq (env : Env) (F : Nat) (wcache : List (SExpr × SExpr))
    (hs : WhnfCacheSound env F wcache) (e : SExpr) :
    whnfWithCache env F wcache e = whnfFuel env F e := by
  unfold whnfWithCache
  cases hlu : lookupWhnf wcache e with
  | none => rfl
  | some r => exact (hs e r (lookupWhnf_mem wcache e r hlu)).symm

def inferTypeWithWhnfCache (env : Env) (F : Nat) (wcache : List (SExpr × SExpr))
    (ctx : List SExpr) : Nat → SExpr → Option SExpr
  | 0, _ => none
  | _ + 1, .bvar idx =>
    match ctx[idx]? with
    | some ty => some (SExpr.liftBVars 0 (idx + 1) ty)
    | none => none
  | _ + 1, .sort lvl => some (.sort (.succ lvl))
  | _ + 1, .const name lvls =>
    match lookupDecl env name with
    | some d =>
      if d.levelParams.length == lvls.length then
        some (SExpr.substLevels (d.levelParams.zip lvls) d.ty)
      else none
    | none => none
  | d + 1, .lam dom body =>
    match inferTypeWithWhnfCache env F wcache ctx d dom with
    | some domTy =>
      match whnfWithCache env F wcache domTy with
      | some (.sort _) =>
        match inferTypeWithWhnfCache env F wcache (dom :: ctx) d body with
        | some bodyTy => some (.forallE dom bodyTy)
        | none => none
      | _ => none
    | none => none
  | d + 1, .forallE dom body =>
    match inferTypeWithWhnfCache env F wcache ctx d dom with
    | some domTy =>
      match whnfWithCache env F wcache domTy with
      | some (.sort u) =>
        match inferTypeWithWhnfCache env F wcache (dom :: ctx) d body with
        | some bodyTy =>
          match whnfWithCache env F wcache bodyTy with
          | some (.sort v) => some (.sort (.imax u v))
          | _ => none
        | none => none
      | _ => none
    | none => none
  | d + 1, .app fn arg =>
    match inferTypeWithWhnfCache env F wcache ctx d fn with
    | some fnTy =>
      match whnfWithCache env F wcache fnTy with
      | some (.forallE dom cod) =>
        match inferTypeWithWhnfCache env F wcache ctx d arg with
        | some argTy =>
          if isDefEqUnfolded env F argTy dom then some (SExpr.instAt 0 arg cod) else none
        | none => none
      | _ => none
    | none => none

def inferTypeFuel (env : Env) (F : Nat) (ctx : List SExpr) (depth : Nat) (e : SExpr) :
    Option SExpr :=
  inferTypeWithWhnfCache env F [] ctx depth e

theorem typing_isolation_sound (env : Env) (F : Nat) (wcache : List (SExpr × SExpr))
    (hs : WhnfCacheSound env F wcache) (ctx : List SExpr) (depth : Nat) (e : SExpr) :
    inferTypeWithWhnfCache env F wcache ctx depth e = inferTypeFuel env F ctx depth e := by
  unfold inferTypeFuel
  induction depth generalizing ctx e with
  | zero => rfl
  | succ d ih =>
    cases e with
    | bvar _ => rfl
    | sort _ => rfl
    | const _ _ => rfl
    | lam dom body =>
      simp only [inferTypeWithWhnfCache, ih ctx dom, ih (dom :: ctx) body]
      cases inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rfl
      | some domTy =>
        dsimp only
        rw [whnfWithCache_eq env F wcache hs domTy,
          whnfWithCache_eq env F [] (fun _ _ h => nomatch h) domTy]
    | forallE dom body =>
      simp only [inferTypeWithWhnfCache, ih ctx dom, ih (dom :: ctx) body]
      cases inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rfl
      | some domTy =>
        dsimp only
        rw [whnfWithCache_eq env F wcache hs domTy,
          whnfWithCache_eq env F [] (fun _ _ h => nomatch h) domTy]
        cases whnfFuel env F domTy with
        | none => rfl
        | some s =>
          cases s with
          | sort u =>
            dsimp only
            cases inferTypeWithWhnfCache env F [] (dom :: ctx) d body with
            | none => rfl
            | some bodyTy =>
              dsimp only
              rw [whnfWithCache_eq env F wcache hs bodyTy,
                whnfWithCache_eq env F [] (fun _ _ h => nomatch h) bodyTy]
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rfl
    | app fn arg =>
      simp only [inferTypeWithWhnfCache, ih ctx fn, ih ctx arg]
      cases inferTypeWithWhnfCache env F [] ctx d fn with
      | none => rfl
      | some fnTy =>
        dsimp only
        rw [whnfWithCache_eq env F wcache hs fnTy,
          whnfWithCache_eq env F [] (fun _ _ h => nomatch h) fnTy]

theorem erased_arg_typing_isolation (env : Env) (F depth : Nat)
    (wcache : List (SExpr × SExpr)) (hs : WhnfCacheSound env F wcache)
    (dom body badArg : SExpr)
    (herased : body.hasLooseBVarGe 0 = false)
    (hbad : inferTypeFuel env F [] depth badArg = none) :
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
      | some fw =>
        cases fw with
        | forallE dTy cod =>
          unfold inferTypeFuel at hbad
          dsimp only
          rw [hbad]
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rfl

def erasedIllTypedTerm : SExpr :=
  .app (.lam (.sort .zero) (.sort .zero)) (.app (.sort .zero) (.sort .zero))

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
        rw [hget] at hinfer
        cases hinfer
        intro k hk
        have hmem : t ∈ ctx := List.mem_of_getElem? hget
        exact hctx t hmem k (SExpr.mem_usedConsts_liftBVars t 0 (idx + 1) k hk)
    | sort lvl =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hinfer
      intro k hk
      simp [SExpr.usedConsts] at hk
    | const name lvls =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hlu : lookupDecl env name with
      | none => rw [hlu] at hinfer; cases hinfer
      | some decl =>
        rw [hlu] at hinfer
        dsimp only at hinfer
        split at hinfer
        · cases hinfer
          intro k hk
          rw [SExpr.usedConsts_substLevels] at hk
          exact hc name decl hlu k (by simp [Decl.usedConsts, hk])
        · cases hinfer
    | lam dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at he
      have hdom : ∀ k ∈ dom.usedConsts, containsConst env k = true := fun k hk => he k (Or.inl hk)
      have hbody : ∀ k ∈ body.usedConsts, containsConst env k = true := fun k hk => he k (Or.inr hk)
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hdt : inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rw [hdt] at hinfer; cases hinfer
      | some domTy =>
        rw [hdt] at hinfer
        dsimp only at hinfer
        cases hdw : whnfWithCache env F [] domTy with
        | none => rw [hdw] at hinfer; cases hinfer
        | some s =>
          rw [hdw] at hinfer
          cases s with
          | sort _ =>
            cases hbt : inferTypeWithWhnfCache env F [] (dom :: ctx) d body with
            | none => rw [hbt] at hinfer; cases hinfer
            | some bodyTy =>
              rw [hbt] at hinfer
              cases hinfer
              have hctx' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst env k = true := by
                intro t ht
                rcases List.mem_cons.mp ht with rfl | hrest
                · exact hdom
                · exact hctx t hrest
              have hbtC := ih (dom :: ctx) body bodyTy hctx' hbody hbt
              intro k hk
              simp only [SExpr.usedConsts, List.mem_append] at hk
              rcases hk with h1 | h2
              · exact hdom k h1
              · exact hbtC k h2
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hinfer
    | forallE dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at he
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hdt : inferTypeWithWhnfCache env F [] ctx d dom with
      | none => rw [hdt] at hinfer; cases hinfer
      | some domTy =>
        rw [hdt] at hinfer
        dsimp only at hinfer
        cases hdw : whnfWithCache env F [] domTy with
        | none => rw [hdw] at hinfer; cases hinfer
        | some s1 =>
          rw [hdw] at hinfer
          cases s1 with
          | sort u =>
            cases hbt : inferTypeWithWhnfCache env F [] (dom :: ctx) d body with
            | none => rw [hbt] at hinfer; cases hinfer
            | some bodyTy =>
              rw [hbt] at hinfer
              dsimp only at hinfer
              cases hbw : whnfWithCache env F [] bodyTy with
              | none => rw [hbw] at hinfer; cases hinfer
              | some s2 =>
                rw [hbw] at hinfer
                cases s2 with
                | sort v =>
                  cases hinfer
                  intro k hk
                  simp [SExpr.usedConsts] at hk
                | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hinfer
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hinfer
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at he
      have hfn : ∀ k ∈ fn.usedConsts, containsConst env k = true := fun k hk => he k (Or.inl hk)
      have harg : ∀ k ∈ arg.usedConsts, containsConst env k = true := fun k hk => he k (Or.inr hk)
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hft : inferTypeWithWhnfCache env F [] ctx d fn with
      | none => rw [hft] at hinfer; cases hinfer
      | some fnTy =>
        rw [hft] at hinfer
        dsimp only at hinfer
        have hftC := ih ctx fn fnTy hctx hfn hft
        cases hfw : whnfWithCache env F [] fnTy with
        | none => rw [hfw] at hinfer; cases hinfer
        | some fw =>
          rw [hfw] at hinfer
          have hfw' : whnfFuel env F fnTy = some fw := by
            simpa [whnfWithCache, lookupWhnf] using hfw
          have hfwC := whnfFuel_preserves_consts env hc F fnTy fw hftC hfw'
          cases fw with
          | forallE dom cod =>
            cases hat : inferTypeWithWhnfCache env F [] ctx d arg with
            | none => rw [hat] at hinfer; cases hinfer
            | some argTy =>
              rw [hat] at hinfer
              dsimp only at hinfer
              split at hinfer
              · cases hinfer
                intro k hk
                rcases SExpr.mem_usedConsts_instAt cod arg 0 k hk with h1 | h2
                · exact hfwC k (by simp [SExpr.usedConsts, h1])
                · exact harg k h2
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
    | bvar _ => rfl
    | sort _ => rfl
    | const name lvls =>
      have hn1 : containsConst e1 name = true := h1 name (by simp [SExpr.usedConsts])
      have hn2 : containsConst e2 name = true := h2 name (by simp [SExpr.usedConsts])
      simp only [inferTypeWithWhnfCache, lookup_eq_of_consistent hcon hn1 hn2]
    | lam dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hdom1 : ∀ k ∈ dom.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inl hk)
      have hdom2 : ∀ k ∈ dom.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inl hk)
      have hbody1 : ∀ k ∈ body.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inr hk)
      have hbody2 : ∀ k ∈ body.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inr hk)
      have hctx1' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e1 k = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hr
        · exact hdom1
        · exact hctx1 t hr
      have hctx2' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e2 k = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hr
        · exact hdom2
        · exact hctx2 t hr
      have hdEq := ih ctx dom hctx1 hctx2 hdom1 hdom2
      have hbEq := ih (dom :: ctx) body hctx1' hctx2' hbody1 hbody2
      simp only [inferTypeWithWhnfCache, hdEq, hbEq]
      cases hdt2 : inferTypeWithWhnfCache e2 F [] ctx d dom with
      | none => rfl
      | some domTy =>
        have hdt1 : inferTypeFuel e1 F ctx d dom = some domTy := hdEq.trans hdt2
        have hdt1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx dom domTy hctx1 hdom1 hdt1
        have hdt2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx dom domTy hctx2 hdom2 hdt2
        simp only [whnfWithCache, lookupWhnf,
          whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F domTy hdt1C hdt2C]
    | forallE dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hdom1 : ∀ k ∈ dom.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inl hk)
      have hdom2 : ∀ k ∈ dom.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inl hk)
      have hbody1 : ∀ k ∈ body.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inr hk)
      have hbody2 : ∀ k ∈ body.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inr hk)
      have hctx1' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e1 k = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hr
        · exact hdom1
        · exact hctx1 t hr
      have hctx2' : ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst e2 k = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hr
        · exact hdom2
        · exact hctx2 t hr
      have hdEq := ih ctx dom hctx1 hctx2 hdom1 hdom2
      have hbEq := ih (dom :: ctx) body hctx1' hctx2' hbody1 hbody2
      simp only [inferTypeWithWhnfCache, hdEq, hbEq]
      cases hdt2 : inferTypeWithWhnfCache e2 F [] ctx d dom with
      | none => rfl
      | some domTy =>
        have hdt1 : inferTypeFuel e1 F ctx d dom = some domTy := hdEq.trans hdt2
        have hdt1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx dom domTy hctx1 hdom1 hdt1
        have hdt2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx dom domTy hctx2 hdom2 hdt2
        simp only [whnfWithCache, lookupWhnf,
          whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F domTy hdt1C hdt2C]
        cases whnfFuel e2 F domTy with
        | none => rfl
        | some s =>
          cases s with
          | sort u =>
            dsimp only
            cases hbt2 : inferTypeWithWhnfCache e2 F [] (dom :: ctx) d body with
            | none => rfl
            | some bodyTy =>
              have hbt1 : inferTypeFuel e1 F (dom :: ctx) d body = some bodyTy := hbEq.trans hbt2
              have hbt1C := inferTypeFuel_preserves_consts e1 hc1 F d (dom :: ctx) body bodyTy
                hctx1' hbody1 hbt1
              have hbt2C := inferTypeFuel_preserves_consts e2 hc2 F d (dom :: ctx) body bodyTy
                hctx2' hbody2 hbt2
              dsimp only
              rw [whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F bodyTy hbt1C hbt2C]
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rfl
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hfn1 : ∀ k ∈ fn.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inl hk)
      have hfn2 : ∀ k ∈ fn.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inl hk)
      have harg1 : ∀ k ∈ arg.usedConsts, containsConst e1 k = true := fun k hk => h1 k (Or.inr hk)
      have harg2 : ∀ k ∈ arg.usedConsts, containsConst e2 k = true := fun k hk => h2 k (Or.inr hk)
      have hfnEq := ih ctx fn hctx1 hctx2 hfn1 hfn2
      have hargEq := ih ctx arg hctx1 hctx2 harg1 harg2
      simp only [inferTypeWithWhnfCache, hfnEq, hargEq]
      cases hft2 : inferTypeWithWhnfCache e2 F [] ctx d fn with
      | none => rfl
      | some fnTy =>
        have hft1 : inferTypeFuel e1 F ctx d fn = some fnTy := hfnEq.trans hft2
        have hft1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx fn fnTy hctx1 hfn1 hft1
        have hft2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx fn fnTy hctx2 hfn2 hft2
        have hfwEq := whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F fnTy hft1C hft2C
        simp only [whnfWithCache, lookupWhnf, hfwEq]
        cases hfw2 : whnfFuel e2 F fnTy with
        | none => rfl
        | some fw =>
          cases fw with
          | forallE dom cod =>
            dsimp only
            have hfw1 : whnfFuel e1 F fnTy = some (.forallE dom cod) := hfwEq.trans hfw2
            have hfw1C := whnfFuel_preserves_consts e1 hc1 F fnTy (.forallE dom cod) hft1C hfw1
            have hfw2C := whnfFuel_preserves_consts e2 hc2 F fnTy (.forallE dom cod) hft2C hfw2
            cases hat2 : inferTypeWithWhnfCache e2 F [] ctx d arg with
            | none => rfl
            | some argTy =>
              have hat1 : inferTypeFuel e1 F ctx d arg = some argTy := hargEq.trans hat2
              have hat1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx arg argTy hctx1 harg1 hat1
              have hat2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx arg argTy hctx2 harg2 hat2
              have hdom1C : ∀ k ∈ dom.usedConsts, containsConst e1 k = true :=
                fun k hk => hfw1C k (by simp [SExpr.usedConsts, hk])
              have hdom2C : ∀ k ∈ dom.usedConsts, containsConst e2 k = true :=
                fun k hk => hfw2C k (by simp [SExpr.usedConsts, hk])
              dsimp only
              rw [isDefEqUnfolded_congr_envs e1 e2 hc1 hc2 hcon F argTy dom
                hat1C hat2C hdom1C hdom2C]
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rfl

theorem inferTypeFuel_mono_prefix (e1 e2 : Env)
    (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2)
    (F depth : Nat) (e : SExpr)
    (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) :
    inferTypeFuel e2 F [] depth e = inferTypeFuel e1 F [] depth e := by
  have h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true := by
    intro k hk
    have hk1 := h1 k hk
    simp only [containsConst] at hk1 ⊢
    cases hlu : lookupDecl e1 k with
    | none => simp [hlu] at hk1
    | some d => rw [hpre k d hlu]; rfl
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

def exprInfo (e : SExpr) : CacheInfo :=
  { usedLevels := e.usedLevels, usedConsts := e.usedConsts }

def scopeVisibleGuard (scope : DeclScope) (info : CacheInfo) : Bool :=
  info.usedLevels.all (fun u => scope.levelParams.contains u) &&
  info.usedConsts.all (fun c => containsConst scope.env c)

theorem scope_visibility_guard_iff (scope : DeclScope) (info : CacheInfo) :
    scopeVisibleGuard scope info = true ↔
      (∀ u ∈ info.usedLevels, u ∈ scope.levelParams) ∧
      (∀ c ∈ info.usedConsts, containsConst scope.env c = true) := by
  simp only [scopeVisibleGuard, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq]

structure TypedCacheEntry where
  expr : SExpr
  ty : SExpr
  info : CacheInfo
deriving DecidableEq, Repr

def ExprInScope (scope : DeclScope) (e : SExpr) : Prop :=
  (∀ u ∈ e.usedLevels, u ∈ scope.levelParams) ∧
  (∀ c ∈ e.usedConsts, containsConst scope.env c = true)

def EntryDerivedIn (originEnv : Env) (F D : Nat) (entry : TypedCacheEntry) : Prop :=
  entry.info = exprInfo entry.expr ∧
  (∀ c ∈ entry.expr.usedConsts, containsConst originEnv c = true) ∧
  inferTypeFuel originEnv F [] D entry.expr = some entry.ty

def ReusableSoundly (scope : DeclScope) (F D : Nat) (entry : TypedCacheEntry) : Prop :=
  ExprInScope scope entry.expr ∧
  inferTypeFuel scope.env F [] D entry.expr = some entry.ty

theorem reuse_sound_iff_guarded (originEnv : Env) (scope : DeclScope) (F D : Nat)
    (entry : TypedCacheEntry)
    (hcOrig : EnvClosed originEnv)
    (hcScope : EnvClosed scope.env)
    (hcon : ConsistentEnvs originEnv scope.env)
    (hderived : EntryDerivedIn originEnv F D entry) :
    ReusableSoundly scope F D entry ↔ scopeVisibleGuard scope entry.info = true := by
  rcases hderived with ⟨hinfo, horigConsts, hinferOrig⟩
  rw [hinfo, scope_visibility_guard_iff]
  constructor
  · rintro ⟨⟨hlevels, hconsts⟩, _⟩
    exact ⟨hlevels, hconsts⟩
  · rintro ⟨hlevels, hconsts⟩
    refine ⟨⟨hlevels, hconsts⟩, ?_⟩
    have heq := inferTypeFuel_congr_envs originEnv scope.env hcOrig hcScope hcon F D [] entry.expr
      (fun _ h => nomatch h) (fun _ h => nomatch h) horigConsts hconsts
    rw [← heq]
    exact hinferOrig

def noDup : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDup xs

def checkDeclFresh (env : Env) (F D S : Nat) (decl : Decl) : Bool × Env :=
  if containsConst env decl.name || !noDup decl.levelParams then
    (false, env)
  else
    let scope : DeclScope := { env := env, levelParams := decl.levelParams }
    if !decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty) then
      (false, env)
    else
      match inferTypeFuel env F [] D decl.ty with
      | some tyOfTy =>
        match whnfFuel env F tyOfTy with
        | some (.sort u) =>
          if decl.isTheorem && !u.isAlwaysZero then
            (false, env)
          else
            match decl.val with
            | none => (true, decl :: env)
            | some v =>
              if !v.isClosed || !scopeVisibleGuard scope (exprInfo v) then
                (false, env)
              else
                match inferTypeFuel env F [] D v with
                | some vTy =>
                  if isDefEqNoCache env F S vTy decl.ty then
                    (true, decl :: env)
                  else (false, env)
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

def SessionState.empty : SessionState :=
  { env := [], whnfCache := [], typeCache := [], specFailCache := [] }

inductive EvictPolicy where
  | all
  | whnfOnly
  | typeOnly
  | specOnly
  | keepEveryOther
deriving DecidableEq, Repr

def dropEveryOther {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: dropEveryOther rest

theorem dropEveryOther_sub {α : Type} (xs : List α) (x : α)
    (h : x ∈ dropEveryOther xs) : x ∈ xs := by
  induction xs using dropEveryOther.induct with
  | case1 => exact nomatch h
  | case2 a => exact h
  | case3 a b rest ih =>
    simp only [dropEveryOther, List.mem_cons] at h ⊢
    rcases h with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (ih hr))

def evictSession (s : SessionState) (policy : EvictPolicy) : SessionState :=
  match policy with
  | .all => { s with whnfCache := [], typeCache := [], specFailCache := [] }
  | .whnfOnly => { s with whnfCache := [] }
  | .typeOnly => { s with typeCache := [] }
  | .specOnly => { s with specFailCache := [] }
  | .keepEveryOther =>
    { s with
      whnfCache := dropEveryOther s.whnfCache
      typeCache := dropEveryOther s.typeCache
      specFailCache := dropEveryOther s.specFailCache }

def lookupTypeGuarded (scope : DeclScope) (tcache : List TypedCacheEntry) (e : SExpr) :
    Option SExpr :=
  match tcache with
  | [] => none
  | entry :: rest =>
    if entry.expr == e && scopeVisibleGuard scope entry.info then
      some entry.ty
    else
      lookupTypeGuarded scope rest e

def activeWhnfPairs (scope : DeclScope) (wcache : List WhnfCacheEntry) : List (SExpr × SExpr) :=
  (wcache.filter fun entry => scopeVisibleGuard scope entry.info).map fun entry =>
    (entry.expr, entry.reduced)

def checkDeclSession (s : SessionState) (F D S : Nat) (decl : Decl) : Bool × SessionState :=
  if containsConst s.env decl.name || !noDup decl.levelParams then
    (false, s)
  else
    let scope : DeclScope := { env := s.env, levelParams := decl.levelParams }
    if !decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty) then
      (false, s)
    else
      let wActive := activeWhnfPairs scope s.whnfCache
      let tyOfTyOpt :=
        match lookupTypeGuarded scope s.typeCache decl.ty with
        | some t => some t
        | none => inferTypeWithWhnfCache s.env F wActive [] D decl.ty
      match tyOfTyOpt with
      | some tyOfTy =>
        match whnfWithCache s.env F wActive tyOfTy with
        | some (.sort u) =>
          if decl.isTheorem && !u.isAlwaysZero then
            (false, s)
          else
            let tyEntry : TypedCacheEntry :=
              { expr := decl.ty, ty := tyOfTy, info := exprInfo decl.ty }
            let whnfEntry : WhnfCacheEntry :=
              { expr := tyOfTy, reduced := .sort u, info := exprInfo tyOfTy }
            match decl.val with
            | none =>
              (true,
                { env := decl :: s.env
                  whnfCache := whnfEntry :: s.whnfCache
                  typeCache := tyEntry :: s.typeCache
                  specFailCache := s.specFailCache })
            | some v =>
              if !v.isClosed || !scopeVisibleGuard scope (exprInfo v) then
                (false, s)
              else
                let vTyOpt :=
                  match lookupTypeGuarded scope s.typeCache v with
                  | some t => some t
                  | none => inferTypeWithWhnfCache s.env F wActive [] D v
                match vTyOpt with
                | some vTy =>
                  let (eqOk, spec') := isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty
                  if eqOk then
                    let valEntry : TypedCacheEntry :=
                      { expr := v, ty := vTy, info := exprInfo v }
                    (true,
                      { env := decl :: s.env
                        whnfCache := whnfEntry :: s.whnfCache
                        typeCache := valEntry :: tyEntry :: s.typeCache
                        specFailCache := spec' })
                  else
                    (false, s)
                | none => (false, s)
        | _ => (false, s)
      | none => (false, s)

def SessionInvariant (F D S : Nat) (s : SessionState) : Prop :=
  EnvClosed s.env ∧
  (∀ entry ∈ s.whnfCache,
    entry.info = exprInfo entry.expr ∧
    (∀ k ∈ entry.expr.usedConsts, containsConst s.env k = true) ∧
    whnfFuel s.env F entry.expr = some entry.reduced) ∧
  (∀ entry ∈ s.typeCache,
    EntryDerivedIn s.env F D entry) ∧
  SpecCacheValid s.env S s.specFailCache ∧
  SpecCacheClosed s.env s.specFailCache

theorem sessionInvariant_empty (F D S : Nat) : SessionInvariant F D S SessionState.empty := by
  refine ⟨envClosed_empty, ?_, ?_, ?_, ?_⟩
  · intro _ h; exact nomatch h
  · intro _ h; exact nomatch h
  · intro _ _ h; exact nomatch h
  · intro _ _ h; exact nomatch h

theorem evict_preserves_invariant (F D S : Nat) (s : SessionState) (policy : EvictPolicy)
    (hs : SessionInvariant F D S s) :
    SessionInvariant F D S (evictSession s policy) := by
  rcases hs with ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  cases policy with
  | all =>
    refine ⟨hclosed, ?_, ?_, ?_, ?_⟩
    · intro _ h; exact nomatch h
    · intro _ h; exact nomatch h
    · intro _ _ h; exact nomatch h
    · intro _ _ h; exact nomatch h
  | whnfOnly =>
    refine ⟨hclosed, ?_, htype, hspecV, hspecC⟩
    intro _ h; exact nomatch h
  | typeOnly =>
    refine ⟨hclosed, hwhnf, ?_, hspecV, hspecC⟩
    intro _ h; exact nomatch h
  | specOnly =>
    refine ⟨hclosed, hwhnf, htype, ?_, ?_⟩
    · intro _ _ h; exact nomatch h
    · intro _ _ h; exact nomatch h
  | keepEveryOther =>
    refine ⟨hclosed, ?_, ?_, ?_, ?_⟩
    · intro entry h; exact hwhnf entry (dropEveryOther_sub s.whnfCache entry h)
    · intro entry h; exact htype entry (dropEveryOther_sub s.typeCache entry h)
    · intro p q h; exact hspecV p q (dropEveryOther_sub s.specFailCache (p, q) h)
    · intro p q h; exact hspecC p q (dropEveryOther_sub s.specFailCache (p, q) h)

private theorem activeWhnfPairs_sound (env : Env) (F : Nat) (scope : DeclScope)
    (wcache : List WhnfCacheEntry)
    (hw : ∀ entry ∈ wcache, whnfFuel env F entry.expr = some entry.reduced) :
    WhnfCacheSound env F (activeWhnfPairs scope wcache) := by
  intro e r hmem
  simp only [activeWhnfPairs, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨entry, ⟨hent, _⟩, heq⟩
  cases heq
  exact hw entry hent

private theorem lookupTypeGuarded_sound (env : Env) (F D : Nat) (scope : DeclScope)
    (tcache : List TypedCacheEntry) (e ty : SExpr)
    (ht : ∀ entry ∈ tcache, EntryDerivedIn env F D entry)
    (hlu : lookupTypeGuarded scope tcache e = some ty) :
    inferTypeFuel env F [] D e = some ty := by
  induction tcache with
  | nil => cases hlu
  | cons entry rest ih =>
    simp only [lookupTypeGuarded] at hlu
    by_cases hcond : (entry.expr == e && scopeVisibleGuard scope entry.info) = true
    · simp only [hcond, ↓reduceIte] at hlu
      cases hlu
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hder := ht entry List.mem_cons_self
      rw [← hcond.1]
      exact hder.2.2
    · have hcondf : (entry.expr == e && scopeVisibleGuard scope entry.info) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcondf, Bool.false_eq_true, ↓reduceIte] at hlu
      exact ih (fun x hx => ht x (List.mem_cons_of_mem entry hx)) hlu

theorem rejected_decl_rollback (s : SessionState) (F D S : Nat) (decl : Decl)
    (hrej : (checkDeclSession s F D S decl).1 = false) :
    (checkDeclSession s F D S decl).2 = s := by
  unfold checkDeclSession at hrej ⊢
  by_cases h1 : (containsConst s.env decl.name || !noDup decl.levelParams) = true
  · simp only [h1, ↓reduceIte]
  · have h1f : (containsConst s.env decl.name || !noDup decl.levelParams) = false :=
      Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
    by_cases h2 : (!decl.ty.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo decl.ty)) = true
    · simp only [h2, ↓reduceIte]
    · have h2f : (!decl.ty.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo decl.ty)) = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
      cases hty : (match lookupTypeGuarded { env := s.env, levelParams := decl.levelParams } s.typeCache decl.ty with
        | some t => some t
        | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) [] D decl.ty) with
      | none => rfl
      | some tyOfTy =>
        rw [hty] at hrej
        dsimp only at hrej ⊢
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
            · have h3f : (decl.isTheorem && !u.isAlwaysZero) = false := Bool.eq_false_iff.mpr h3
              simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
              cases hval : decl.val with
              | none =>
                rw [hval] at hrej
                exact Bool.noConfusion hrej
              | some v =>
                rw [hval] at hrej
                dsimp only at hrej ⊢
                by_cases h4 : (!v.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo v)) = true
                · simp only [h4, ↓reduceIte]
                · have h4f : (!v.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo v)) = false :=
                    Bool.eq_false_iff.mpr h4
                  simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
                  cases hvty : (match lookupTypeGuarded { env := s.env, levelParams := decl.levelParams } s.typeCache v with
                    | some t => some t
                    | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) [] D v) with
                  | none => rfl
                  | some vTy =>
                    rw [hvty] at hrej
                    dsimp only at hrej ⊢
                    cases heq : (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).1 with
                    | true =>
                      simp only [heq, ↓reduceIte] at hrej
                      exact Bool.noConfusion hrej
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]

theorem session_step_equiv_fresh (F D S : Nat) (s : SessionState) (decl : Decl)
    (hs : SessionInvariant F D S s) :
    (checkDeclSession s F D S decl).1 = (checkDeclFresh s.env F D S decl).1 ∧
    (checkDeclSession s F D S decl).2.env = (checkDeclFresh s.env F D S decl).2 ∧
    SessionInvariant F D S (checkDeclSession s F D S decl).2 := by
  rcases hs with ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  have hinv : SessionInvariant F D S s := ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  unfold checkDeclSession checkDeclFresh
  by_cases hhdr : (containsConst s.env decl.name || !noDup decl.levelParams) = true
  · simp only [hhdr, ↓reduceIte]
    exact ⟨trivial, trivial, hinv⟩
  · have hhdrf : (containsConst s.env decl.name || !noDup decl.levelParams) = false :=
      Bool.eq_false_iff.mpr hhdr
    have hnotIn : containsConst s.env decl.name = false := by
      simp only [Bool.or_eq_false_iff] at hhdrf
      exact hhdrf.1
    simp only [hhdrf, Bool.false_eq_true, ↓reduceIte]
    let scope : DeclScope := { env := s.env, levelParams := decl.levelParams }
    by_cases htyScope : (!decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty)) = true
    · simp only [scope] at htyScope
      simp only [htyScope, ↓reduceIte]
      exact ⟨trivial, trivial, hinv⟩
    · have htyScopef : (!decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty)) = false :=
        Bool.eq_false_iff.mpr htyScope
      have htyConsts : ∀ k ∈ decl.ty.usedConsts, containsConst s.env k = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at htyScopef
        exact ((scope_visibility_guard_iff scope (exprInfo decl.ty)).mp htyScopef.2).2
      simp only [scope] at htyScopef
      simp only [htyScopef, Bool.false_eq_true, ↓reduceIte]
      have hwSound : WhnfCacheSound s.env F (activeWhnfPairs scope s.whnfCache) :=
        activeWhnfPairs_sound s.env F scope s.whnfCache (fun e he => (hwhnf e he).2.2)
      have htyEq :
          (match lookupTypeGuarded scope s.typeCache decl.ty with
          | some t => some t
          | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs scope s.whnfCache) [] D decl.ty) =
          inferTypeFuel s.env F [] D decl.ty := by
        cases hlu : lookupTypeGuarded scope s.typeCache decl.ty with
        | some t => exact (lookupTypeGuarded_sound s.env F D scope s.typeCache decl.ty t htype hlu).symm
        | none => exact typing_isolation_sound s.env F (activeWhnfPairs scope s.whnfCache) hwSound [] D decl.ty
      simp only [scope] at htyEq
      rw [htyEq]
      cases htyRes : inferTypeFuel s.env F [] D decl.ty with
      | none => exact ⟨rfl, rfl, hinv⟩
      | some tyOfTy =>
        dsimp only
        have htyOfTyConsts : ∀ k ∈ tyOfTy.usedConsts, containsConst s.env k = true :=
          inferTypeFuel_preserves_consts s.env hclosed F D [] decl.ty tyOfTy
            (fun _ h => nomatch h) htyConsts htyRes
        have hwhnfEq :
            whnfWithCache s.env F (activeWhnfPairs scope s.whnfCache) tyOfTy =
            whnfFuel s.env F tyOfTy :=
          whnfWithCache_eq s.env F (activeWhnfPairs scope s.whnfCache) hwSound tyOfTy
        simp only [scope] at hwhnfEq
        rw [hwhnfEq]
        cases hwhnfRes : whnfFuel s.env F tyOfTy with
        | none => exact ⟨rfl, rfl, hinv⟩
        | some sTy =>
          cases sTy with
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => exact ⟨rfl, rfl, hinv⟩
          | sort u =>
            dsimp only
            by_cases hthm : (decl.isTheorem && !u.isAlwaysZero) = true
            · simp only [hthm, ↓reduceIte]
              exact ⟨trivial, trivial, hinv⟩
            · have hthmf : (decl.isTheorem && !u.isAlwaysZero) = false :=
                Bool.eq_false_iff.mpr hthm
              simp only [hthmf, Bool.false_eq_true, ↓reduceIte]
              have hpre : EnvPrefix s.env (decl :: s.env) := envPrefix_cons hnotIn
              have liftC : ∀ k, containsConst s.env k = true → containsConst (decl :: s.env) k = true := by
                intro k hk
                simp only [containsConst] at hk ⊢
                cases hlu : lookupDecl s.env k with
                | none => simp [hlu] at hk
                | some d => rw [hpre k d hlu]; rfl
              cases hval : decl.val with
              | none =>
                have hdeclConsts : ∀ k ∈ decl.usedConsts, containsConst s.env k = true := by
                  intro k hk
                  simp only [Decl.usedConsts, hval, List.append_nil] at hk
                  exact htyConsts k hk
                have hclosed' : EnvClosed (decl :: s.env) :=
                  envClosed_cons hclosed hnotIn hdeclConsts
                refine ⟨rfl, rfl, hclosed', ?_, ?_, ?_⟩
                · intro entry hent
                  rcases List.mem_cons.mp hent with rfl | hrest
                  · refine ⟨rfl, fun k hk => liftC k (htyOfTyConsts k hk), ?_⟩
                    rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F tyOfTy htyOfTyConsts]
                    exact hwhnfRes
                  · obtain ⟨hm, hc, hr⟩ := hwhnf entry hrest
                    refine ⟨hm, fun k hk => liftC k (hc k hk), ?_⟩
                    rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F entry.expr hc]
                    exact hr
                · intro entry hent
                  rcases List.mem_cons.mp hent with rfl | hrest
                  · refine ⟨rfl, fun k hk => liftC k (htyConsts k hk), ?_⟩
                    rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D decl.ty htyConsts]
                    exact htyRes
                  · obtain ⟨hm, hc, hr⟩ := htype entry hrest
                    refine ⟨hm, fun k hk => liftC k (hc k hk), ?_⟩
                    rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D entry.expr hc]
                    exact hr
                · exact specCacheValid_mono_prefix s.env (decl :: s.env) S s.specFailCache
                    hclosed hclosed' hpre hspecV hspecC
              | some v =>
                dsimp only
                by_cases hvScope : (!v.isClosed || !scopeVisibleGuard scope (exprInfo v)) = true
                · simp only [scope] at hvScope
                  simp only [hvScope, ↓reduceIte]
                  exact ⟨trivial, trivial, hinv⟩
                · have hvScopef : (!v.isClosed || !scopeVisibleGuard scope (exprInfo v)) = false :=
                    Bool.eq_false_iff.mpr hvScope
                  have hvConsts : ∀ k ∈ v.usedConsts, containsConst s.env k = true := by
                    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hvScopef
                    exact ((scope_visibility_guard_iff scope (exprInfo v)).mp hvScopef.2).2
                  simp only [scope] at hvScopef
                  simp only [hvScopef, Bool.false_eq_true, ↓reduceIte]
                  have hvTyEq :
                      (match lookupTypeGuarded scope s.typeCache v with
                      | some t => some t
                      | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs scope s.whnfCache) [] D v) =
                      inferTypeFuel s.env F [] D v := by
                    cases hlu : lookupTypeGuarded scope s.typeCache v with
                    | some t => exact (lookupTypeGuarded_sound s.env F D scope s.typeCache v t htype hlu).symm
                    | none => exact typing_isolation_sound s.env F (activeWhnfPairs scope s.whnfCache) hwSound [] D v
                  simp only [scope] at hvTyEq
                  rw [hvTyEq]
                  cases hvRes : inferTypeFuel s.env F [] D v with
                  | none => exact ⟨rfl, rfl, hinv⟩
                  | some vTy =>
                    dsimp only
                    have hvTyConsts : ∀ k ∈ vTy.usedConsts, containsConst s.env k = true :=
                      inferTypeFuel_preserves_consts s.env hclosed F D [] v vTy
                        (fun _ h => nomatch h) hvConsts hvRes
                    have hsp := spec_cache_preserves_verdict s.env F S s.specFailCache vTy decl.ty hspecV
                    have hspecC' : SpecCacheClosed s.env
                        (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).2 := by
                      unfold isDefEqWithSpecCache
                      split
                      · exact hspecC
                      · split
                        · exact hspecC
                        · split
                          · split
                            · exact hspecC
                            · split
                              · exact hspecC
                              · intro p q hpq
                                rcases List.mem_cons.mp hpq with heq | hrest
                                · cases heq; exact ⟨hvTyConsts, htyConsts⟩
                                · exact hspecC p q hrest
                          · exact hspecC
                    rcases hsp with ⟨hspEq, hspValid⟩
                    rw [← hspEq]
                    cases heqOk : (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).1 with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ⟨trivial, trivial, hinv⟩
                    | true =>
                      simp only [↓reduceIte]
                      have hdeclConsts : ∀ k ∈ decl.usedConsts, containsConst s.env k = true := by
                        intro k hk
                        simp only [Decl.usedConsts, hval, List.mem_append] at hk
                        rcases hk with h1 | h2
                        · exact htyConsts k h1
                        · exact hvConsts k h2
                      have hclosed' : EnvClosed (decl :: s.env) :=
                        envClosed_cons hclosed hnotIn hdeclConsts
                      refine ⟨trivial, trivial, hclosed', ?_, ?_, ?_⟩
                      · intro entry hent
                        rcases List.mem_cons.mp hent with rfl | hrest
                        · refine ⟨rfl, fun k hk => liftC k (htyOfTyConsts k hk), ?_⟩
                          rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F tyOfTy htyOfTyConsts]
                          exact hwhnfRes
                        · obtain ⟨hm, hc, hr⟩ := hwhnf entry hrest
                          refine ⟨hm, fun k hk => liftC k (hc k hk), ?_⟩
                          rw [whnfFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F entry.expr hc]
                          exact hr
                      · intro entry hent
                        rcases List.mem_cons.mp hent with rfl | hrest
                        · refine ⟨rfl, fun k hk => liftC k (hvConsts k hk), ?_⟩
                          rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D v hvConsts]
                          exact hvRes
                        · rcases List.mem_cons.mp hrest with rfl | hrest2
                          · refine ⟨rfl, fun k hk => liftC k (htyConsts k hk), ?_⟩
                            rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D decl.ty htyConsts]
                            exact htyRes
                          · obtain ⟨hm, hc, hr⟩ := htype entry hrest2
                            refine ⟨hm, fun k hk => liftC k (hc k hk), ?_⟩
                            rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D entry.expr hc]
                            exact hr
                      · exact specCacheValid_mono_prefix s.env (decl :: s.env) S
                          (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).2
                          hclosed hclosed' hpre hspValid hspecC'

inductive SessionEvent where
  | checkDecl (decl : Decl)
  | evict (policy : EvictPolicy)
deriving DecidableEq, Repr

def runFresh (env : Env) (F D S : Nat) : List SessionEvent → List Bool × Env
  | [] => ([], env)
  | .checkDecl d :: rest =>
    let (ok, env') := checkDeclFresh env F D S d
    let (vs, finalEnv) := runFresh env' F D S rest
    (ok :: vs, finalEnv)
  | .evict _ :: rest => runFresh env F D S rest

def runSession (s : SessionState) (F D S : Nat) : List SessionEvent → List Bool × SessionState
  | [] => ([], s)
  | .checkDecl d :: rest =>
    let (ok, s') := checkDeclSession s F D S d
    let (vs, finalState) := runSession s' F D S rest
    (ok :: vs, finalState)
  | .evict policy :: rest =>
    runSession (evictSession s policy) F D S rest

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
      simp only [runSession, runFresh, ← hv, ← henv]
      exact ⟨congrArg _ hrestV, hrestEnv, hrestInv⟩
    | evict policy =>
      have hevInv := evict_preserves_invariant F D S s policy hs
      have hsameEnv : (evictSession s policy).env = s.env := by cases policy <;> rfl
      obtain ⟨hrestV, hrestEnv, hrestInv⟩ := ih (evictSession s policy) hevInv
      simp only [runSession, runFresh]
      rw [hsameEnv] at hrestV hrestEnv
      exact ⟨hrestV, hrestEnv, hrestInv⟩

theorem empty_session_equiv_fresh (F D S : Nat) (events : List SessionEvent) :
    (runSession SessionState.empty F D S events).1 = (runFresh [] F D S events).1 ∧
    (runSession SessionState.empty F D S events).2.env = (runFresh [] F D S events).2 := by
  have h := session_rollback_reset_equiv F D S SessionState.empty (sessionInvariant_empty F D S) events
  exact ⟨h.1, h.2.1⟩

def constIgnoringEnv : Env :=
  [{ name := 1
     levelParams := []
     ty := .forallE (.sort (.succ .zero)) (.sort (.succ .zero))
     val := some (.lam (.sort (.succ .zero)) (.sort .zero))
     hint := .regular 1
     isTheorem := false }]

def specWitnessLhs : SExpr := .app (.const 1 []) (.sort .zero)
def specWitnessRhs : SExpr := .app (.const 1 []) (.sort (.succ .zero))

theorem spec_failure_isolation_witness :
    specAttempt constIgnoringEnv 4 specWitnessLhs specWitnessRhs = false ∧
    let r1 := isDefEqWithSpecCache constIgnoringEnv 6 4 [] specWitnessLhs specWitnessRhs
    r1.1 = true ∧
    (specWitnessLhs, specWitnessRhs) ∈ r1.2 ∧
    (isDefEqWithSpecCache constIgnoringEnv 6 4 r1.2 specWitnessLhs specWitnessRhs).1 = true := by
  decide

private def row (domain : String) (verdict : Bool) (tokens : List String) : String :=
  "[" ++ domain.quote ++ "," ++ toString verdict ++ "," ++ (String.intercalate " " tokens).quote ++ "]"

private def lcg (s : Nat) : Nat :=
  (1664525 * s + 1013904223) % 4294967296

private def levelOfNat (n : Nat) : Level :=
  match n % 4 with
  | 0 => .zero
  | 1 => .succ .zero
  | 2 => .succ (.succ .zero)
  | _ => .succ (.succ (.succ .zero))

private def typingIsolationRows (seed : Nat) : List String :=
  let u := seed % 3
  let domLvl := levelOfNat u
  let bodyLvl := levelOfNat (u + 1)
  let badArg := SExpr.app (.sort domLvl) (.sort domLvl)
  let erasedBad := SExpr.app (.lam (.sort domLvl) (.sort bodyLvl)) badArg
  let wrongArg := SExpr.sort (.succ domLvl)
  let erasedWrong := SExpr.app (.lam (.sort domLvl) (.sort bodyLvl)) wrongArg
  let goodArg := SExpr.sort domLvl
  let goodApp := SExpr.app (.lam (.sort (.succ domLvl)) (.sort bodyLvl)) goodArg
  let wcache := [(erasedBad, SExpr.sort bodyLvl), (erasedWrong, SExpr.sort bodyLvl)]
  let v1 := (inferTypeWithWhnfCache [] 6 wcache [] 6 erasedBad).isSome
  let v2 := (inferTypeWithWhnfCache [] 6 wcache [] 6 erasedWrong).isSome
  let v3 := (inferTypeWithWhnfCache [] 6 wcache [] 6 goodApp).isSome
  [row "typing_isolation" v1 ["erased_ill_typed", toString u, toString ((u + 1) % 4)],
   row "typing_isolation" v2 ["erased_type_mismatch", toString u, toString ((u + 1) % 4)],
   row "typing_isolation" v3 ["well_typed_erased", toString u, toString ((u + 1) % 4)]]

private def scopeGuardRows (seed : Nat) : List String :=
  let u := seed % 5 + 1
  let v := u + 1
  let c1 := seed % 7 + 10
  let c2 := c1 + 1
  let baseDecl : Decl :=
    { name := c1
      levelParams := []
      ty := .sort (.succ .zero)
      val := some (.sort .zero)
      hint := .regular 1
      isTheorem := false }
  let env : Env := [baseDecl]
  let scope1 : DeclScope := { env := env, levelParams := [u] }
  let scopeRenamed : DeclScope := { env := env, levelParams := [v] }
  let scopeEmptyEnv : DeclScope := { env := [], levelParams := [u] }
  let mValid : CacheInfo := { usedLevels := [u], usedConsts := [c1] }
  let mMissingConst : CacheInfo := { usedLevels := [u], usedConsts := [c2] }
  [row "scope_guard" (scopeVisibleGuard scope1 mValid)
    ["valid", toString u, toString u, toString c1, toString c1],
   row "scope_guard" (scopeVisibleGuard scopeRenamed mValid)
    ["univ_mismatch", toString v, toString u, toString c1, toString c1],
   row "scope_guard" (scopeVisibleGuard scope1 mMissingConst)
    ["const_missing", toString u, toString u, toString c1, toString c2],
   row "scope_guard" (scopeVisibleGuard scopeEmptyEnv mValid)
    ["env_rolled_back", toString u, toString u, toString 0, toString c1]]

private def specIsolationRows (seed : Nat) : List String :=
  let h := seed % 4 + 1
  let ignoreDecl : Decl :=
    { name := 1
      levelParams := []
      ty := .forallE (.sort (.succ (.succ .zero))) (.sort (.succ .zero))
      val := some (.lam (.sort (.succ (.succ .zero))) (.sort .zero))
      hint := .regular h
      isTheorem := false }
  let idDecl : Decl :=
    { name := 2
      levelParams := []
      ty := .forallE (.sort (.succ (.succ .zero))) (.sort (.succ (.succ .zero)))
      val := some (.lam (.sort (.succ (.succ .zero))) (.bvar 0))
      hint := .regular h
      isTheorem := false }
  let env : Env := [idDecl, ignoreDecl]
  let lhsIgnore := SExpr.app (.const 1 []) (.sort .zero)
  let rhsIgnore := SExpr.app (.const 1 []) (.sort (.succ .zero))
  let r1 := isDefEqWithSpecCache env 8 4 [] lhsIgnore rhsIgnore
  let r2 := isDefEqWithSpecCache env 8 4 r1.2 lhsIgnore rhsIgnore
  let lhsId := SExpr.app (.const 2 []) (.sort .zero)
  let rhsIdDiff := SExpr.app (.const 2 []) (.sort (.succ .zero))
  let r3 := isDefEqWithSpecCache env 8 4 r2.2 lhsId rhsIdDiff
  let r4 := isDefEqWithSpecCache env 8 4 r3.2 lhsId rhsIdDiff
  let r5 := isDefEqWithSpecCache env 8 4 r4.2 lhsId lhsId
  [row "spec_isolation" (r1.1 && r2.1) ["ignore_arg_diff", toString h],
   row "spec_isolation" (r3.1 || r4.1) ["id_arg_diff", toString h],
   row "spec_isolation" r5.1 ["id_arg_same", toString h]]

private def boolDigit (b : Bool) : String :=
  if b then "1" else "0"

private def evictTag : EvictPolicy → String
  | .all => "evict_all"
  | .whnfOnly => "evict_whnf"
  | .typeOnly => "evict_type"
  | .specOnly => "evict_spec"
  | .keepEveryOther => "evict_half"

private def rollbackStreamRow (seed : Nat) (idx : Nat) : String :=
  let s := lcg (seed + idx * 17)
  let u := (s / 7 + idx) % 3 + 1
  let v := u + 1
  let baseId := 100 + idx * 10
  let evictPol : EvictPolicy :=
    match (s / 16 + idx) % 5 with
    | 0 => .all
    | 1 => .whnfOnly
    | 2 => .typeOnly
    | 3 => .specOnly
    | _ => .keepEveryOther
  let dValidBase : Decl :=
    { name := baseId
      levelParams := [u]
      ty := .sort (.succ (.param u))
      val := some (.sort (.param u))
      hint := .regular 1
      isTheorem := false }
  let dBadType : Decl :=
    { name := baseId + 1
      levelParams := [u]
      ty := .sort (.param u)
      val := some (.sort (.param u))
      hint := .regular 1
      isTheorem := false }
  let dUnknownConst : Decl :=
    { name := baseId + 2
      levelParams := []
      ty := .sort (.succ .zero)
      val := some (.const (baseId + 99) [])
      hint := .regular 1
      isTheorem := false }
  let dUnivMismatch : Decl :=
    { name := baseId + 3
      levelParams := [v]
      ty := .sort (.succ (.param u))
      val := some (.sort (.param u))
      hint := .regular 1
      isTheorem := false }
  let dReuseAfterReject : Decl :=
    { name := baseId + 1
      levelParams := [u]
      ty := .sort (.succ (.param u))
      val := some (.const baseId [.param u])
      hint := .regular 2
      isTheorem := false }
  let dDuplicate : Decl :=
    { name := baseId
      levelParams := [u]
      ty := .sort (.succ (.param u))
      val := some (.sort (.param u))
      hint := .regular 1
      isTheorem := false }
  let dBadThm : Decl :=
    { name := baseId + 4
      levelParams := []
      ty := .sort (.succ .zero)
      val := some (.sort .zero)
      hint := .irreducible
      isTheorem := true }
  let dValidAfterEvict : Decl :=
    { name := baseId + 5
      levelParams := [u]
      ty := .sort (.succ (.param u))
      val := some (.const (baseId + 1) [.param u])
      hint := .regular 3
      isTheorem := false }
  let events : List SessionEvent :=
    [.checkDecl dValidBase,
     .checkDecl dBadType,
     .checkDecl dUnknownConst,
     .evict evictPol,
     .checkDecl dUnivMismatch,
     .checkDecl dReuseAfterReject,
     .checkDecl dDuplicate,
     .evict .all,
     .checkDecl dBadThm,
     .checkDecl dValidAfterEvict]
  let sessRes := runSession SessionState.empty 10 8 4 events
  let freshRes := runFresh [] 10 8 4 events
  let equiv := decide (sessRes.1 = freshRes.1 && sessRes.2.env = freshRes.2)
  let bits := String.intercalate "" (sessRes.1.map boolDigit)
  row "rollback_stream" equiv [toString idx, toString u, toString v, evictTag evictPol, bits]

def vectors (seed : Nat) : List String :=
  (List.range 8).flatMap fun n =>
    let s := lcg (seed + n * 31)
    typingIsolationRows s ++
    scopeGuardRows s ++
    specIsolationRows s ++
    [rollbackStreamRow seed n]

def emit (seed : Nat) : IO Unit :=
  (vectors seed).forM IO.println

end Proofseam.KCheck.Session
