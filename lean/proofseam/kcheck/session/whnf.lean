import proofseam.kcheck.defeq
import proofseam.kcheck.jsoncodec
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

theorem envPrefix_cons {env : Env} {d : Decl} (hf : containsConst env d.name = false) : EnvPrefix env (d :: env) := by
  intro c d' h
  have hne : d.name ≠ c := fun heq => by subst heq; simp only [containsConst, h, Option.isSome_some] at hf; exact Bool.noConfusion hf
  simp only [lookupDecl, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, h]

private theorem envClosed_empty : EnvClosed [] := fun _ _ h => nomatch h

theorem envClosed_cons {env : Env} {d : Decl} (hc : EnvClosed env) (hf : containsConst env d.name = false) (hd : ∀ k ∈ d.usedConsts, containsConst env k = true) : EnvClosed (d :: env) := by
  have hpre : EnvPrefix env (d :: env) := envPrefix_cons hf
  intro c d' h k hk; simp only [lookupDecl] at h
  by_cases heq : d.name = c
  · simp only [heq, beq_self_eq_true, ↓reduceIte] at h; cases h
    have hk' := hd k hk; simp only [containsConst] at hk' ⊢
    cases hlu : lookupDecl env k with | none => simp [hlu] at hk' | some dk => rw [hpre k dk hlu]; rfl
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h
    have hk' := hc c d' h k hk; simp only [containsConst] at hk' ⊢
    cases hlu : lookupDecl env k with | none => simp [hlu] at hk' | some dk => rw [hpre k dk hlu]; rfl

theorem lookup_eq_of_consistent {e1 e2 : Env} {c : Nat} (hcon : ConsistentEnvs e1 e2) (h1 : containsConst e1 c = true) (h2 : containsConst e2 c = true) : lookupDecl e1 c = lookupDecl e2 c := by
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

theorem whnfFuel_preserves_consts (env : Env) (hc : EnvClosed env) (n : Nat) (e r : SExpr) (he : ∀ k ∈ e.usedConsts, containsConst env k = true) (hw : whnfFuel env n e = some r) : ∀ k ∈ r.usedConsts, containsConst env k = true := by
  induction n generalizing e r with
  | zero => cases hw
  | succ n ih =>
    cases e with
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at he; simp only [whnfFuel] at hw
      cases hwf : whnfFuel env n fn with
      | none => simp [hwf] at hw
      | some g =>
        rw [hwf] at hw; have hg := ih fn g (fun k hk => he k (Or.inl hk)) hwf
        cases g with
        | lam _ body =>
          exact ih (SExpr.instAt 0 arg body) r (fun k hk => (SExpr.mem_usedConsts_instAt body arg 0 k hk).elim (fun hb => hg k (by simp [SExpr.usedConsts, hb])) (fun ha => he k (Or.inr ha))) hw
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ =>
          cases hw; exact fun k hk => (List.mem_append.mp hk).elim (hg k) (fun h2 => he k (Or.inr h2))
    | const name lvls =>
      simp only [whnfFuel] at hw
      cases hlu : lookupDecl env name with
      | none => rw [hlu] at hw; cases hw; exact he
      | some d =>
        rw [hlu] at hw; dsimp only at hw; split at hw
        · cases hval : d.val with
          | none => rw [hval] at hw; cases hw; exact he
          | some v => rw [hval] at hw; exact ih _ r (fun k hk => by rw [SExpr.usedConsts_substLevels] at hk; exact hc name d hlu k (by simp [Decl.usedConsts, hval, hk])) hw
        · cases hw; exact he
    | bvar _ | sort _ | lam _ _ | forallE _ _ => simp only [whnfFuel] at hw; cases hw; exact he

theorem whnfFuel_congr_envs (e1 e2 : Env) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hcon : ConsistentEnvs e1 e2) (n : Nat) (e : SExpr) (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) (h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true) : whnfFuel e1 n e = whnfFuel e2 n e := by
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
          exact ih (SExpr.instAt 0 arg body)
            (fun k hk => (SExpr.mem_usedConsts_instAt body arg 0 k hk).elim (fun hb => hg1 k (by simp [SExpr.usedConsts, hb])) (fun ha => h1 k (Or.inr ha)))
            (fun k hk => (SExpr.mem_usedConsts_instAt body arg 0 k hk).elim (fun hb => hg2 k (by simp [SExpr.usedConsts, hb])) (fun ha => h2 k (Or.inr ha)))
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
            exact ih (SExpr.substLevels (d.levelParams.zip lvls) v)
              (fun k hk => by rw [SExpr.usedConsts_substLevels] at hk; exact hc1 name d hl1 k (by simp [Decl.usedConsts, hval, hk]))
              (fun k hk => by rw [SExpr.usedConsts_substLevels] at hk; exact hc2 name d hl2 k (by simp [Decl.usedConsts, hval, hk]))
        · rfl
    | bvar _ | sort _ | lam _ _ | forallE _ _ => rfl

theorem whnfFuel_mono_prefix (e1 e2 : Env) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2) (n : Nat) (e : SExpr) (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) : whnfFuel e2 n e = whnfFuel e1 n e := by
  have h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true := fun k hk => by
    have hk1 := h1 k hk; simp only [containsConst] at hk1 ⊢
    cases hlu : lookupDecl e1 k with | none => simp [hlu] at hk1 | some d => rw [hpre k d hlu]; rfl
  exact (whnfFuel_congr_envs e1 e2 hc1 hc2 (envPrefix_consistent hpre) n e h1 h2).symm

def isDefEqUnfolded (env : Env) : Nat → SExpr → SExpr → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    decide (a = b) || match whnfFuel env (n + 1) a, whnfFuel env (n + 1) b with
      | some (.sort u), some (.sort v) => decide (u.normalize = v.normalize) | some x, some y => decide (x = y) | _, _ => false

theorem isDefEqUnfolded_symm (env : Env) (n : Nat) (a b : SExpr) : isDefEqUnfolded env n a b = isDefEqUnfolded env n b a := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [isDefEqUnfolded]
    cases whnfFuel env (n + 1) a with
    | none => cases whnfFuel env (n + 1) b <;> simp [eq_comm]
    | some x => cases whnfFuel env (n + 1) b with | none => simp [eq_comm] | some y => cases x <;> cases y <;> simp [eq_comm]

theorem isDefEqUnfolded_congr_envs (e1 e2 : Env) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hcon : ConsistentEnvs e1 e2) (n : Nat) (a b : SExpr) (ha1 : ∀ k ∈ a.usedConsts, containsConst e1 k = true) (ha2 : ∀ k ∈ a.usedConsts, containsConst e2 k = true) (hb1 : ∀ k ∈ b.usedConsts, containsConst e1 k = true) (hb2 : ∀ k ∈ b.usedConsts, containsConst e2 k = true) : isDefEqUnfolded e1 n a b = isDefEqUnfolded e2 n a b := by
  cases n with | zero => rfl | succ n => simp only [isDefEqUnfolded, whnfFuel_congr_envs e1 e2 hc1 hc2 hcon (n + 1) a ha1 ha2, whnfFuel_congr_envs e1 e2 hc1 hc2 hcon (n + 1) b hb1 hb2]

def specArgs? (env : Env) (a b : SExpr) : Option (SExpr × SExpr) :=
  match a, b with
  | .app (.const c1 ls1) x, .app (.const c2 ls2) y =>
    if c1 == c2 && ls1.map Level.normalize == ls2.map Level.normalize then
      match lookupDecl env c1 with
      | some d => if isRegularHint d.hint && d.levelParams.length == ls1.length && d.val.isSome then some (x, y) else none
      | none => none
    else none
  | _, _ => none

def specAttempt (env : Env) (specBudget : Nat) (a b : SExpr) : Bool :=
  match specArgs? env a b with | some (x, y) => isDefEqUnfolded env specBudget x y | none => false

theorem specAttempt_symm (env : Env) (specBudget : Nat) (a b : SExpr) : specAttempt env specBudget a b = specAttempt env specBudget b a := by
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
        | _ => rfl
      | _ => rfl
    | _ => cases b with | app fb _ => cases fb <;> rfl | _ => rfl
  | _ => cases b with | app fb _ => cases fb <;> rfl | _ => rfl

end Proofseam.KCheck.Session
