import proofseam.kcheck.level

namespace Proofseam.KCheck

inductive Expr where
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | sort (lvl : Level)
  | app (fn arg : Expr)
  | lam (ty body : Expr)
  | forallE (ty body : Expr)
  | letE (ty val body : Expr)
  | mdata (inner : Expr)
deriving DecidableEq, Repr

namespace Expr

def hasLooseBVarGe (cutoff : Nat) : Expr → Bool
  | .bvar idx => decide (cutoff ≤ idx)
  | .fvar _ => false
  | .sort _ => false
  | .app fn arg => hasLooseBVarGe cutoff fn || hasLooseBVarGe cutoff arg
  | .lam ty body => hasLooseBVarGe cutoff ty || hasLooseBVarGe (cutoff + 1) body
  | .forallE ty body => hasLooseBVarGe cutoff ty || hasLooseBVarGe (cutoff + 1) body
  | .letE ty val body =>
    hasLooseBVarGe cutoff ty || hasLooseBVarGe cutoff val || hasLooseBVarGe (cutoff + 1) body
  | .mdata inner => hasLooseBVarGe cutoff inner

def hasFVar : Expr → Bool
  | .bvar _ => false
  | .fvar _ => true
  | .sort _ => false
  | .app fn arg => hasFVar fn || hasFVar arg
  | .lam ty body => hasFVar ty || hasFVar body
  | .forallE ty body => hasFVar ty || hasFVar body
  | .letE ty val body => hasFVar ty || hasFVar val || hasFVar body
  | .mdata inner => hasFVar inner

def liftLooseBVars (cutoff amount : Nat) : Expr → Expr
  | .bvar idx => if cutoff ≤ idx then .bvar (idx + amount) else .bvar idx
  | .fvar id => .fvar id
  | .sort lvl => .sort lvl
  | .app fn arg => .app (liftLooseBVars cutoff amount fn) (liftLooseBVars cutoff amount arg)
  | .lam ty body => .lam (liftLooseBVars cutoff amount ty) (liftLooseBVars (cutoff + 1) amount body)
  | .forallE ty body =>
    .forallE (liftLooseBVars cutoff amount ty) (liftLooseBVars (cutoff + 1) amount body)
  | .letE ty val body =>
    .letE
      (liftLooseBVars cutoff amount ty)
      (liftLooseBVars cutoff amount val)
      (liftLooseBVars (cutoff + 1) amount body)
  | .mdata inner => .mdata (liftLooseBVars cutoff amount inner)

def instantiateAt (offset : Nat) (val : Expr) : Expr → Expr
  | .bvar idx =>
    if idx < offset then .bvar idx
    else if idx = offset then liftLooseBVars 0 offset val
    else .bvar (idx - 1)
  | .fvar id => .fvar id
  | .sort lvl => .sort lvl
  | .app fn arg => .app (instantiateAt offset val fn) (instantiateAt offset val arg)
  | .lam ty body => .lam (instantiateAt offset val ty) (instantiateAt (offset + 1) val body)
  | .forallE ty body =>
    .forallE (instantiateAt offset val ty) (instantiateAt (offset + 1) val body)
  | .letE ty valE body =>
    .letE
      (instantiateAt offset val ty)
      (instantiateAt offset val valE)
      (instantiateAt (offset + 1) val body)
  | .mdata inner => .mdata (instantiateAt offset val inner)

def abstractAt (offset fv : Nat) : Expr → Expr
  | .bvar idx => if offset ≤ idx then .bvar (idx + 1) else .bvar idx
  | .fvar id => if id = fv then .bvar offset else .fvar id
  | .sort lvl => .sort lvl
  | .app fn arg => .app (abstractAt offset fv fn) (abstractAt offset fv arg)
  | .lam ty body => .lam (abstractAt offset fv ty) (abstractAt (offset + 1) fv body)
  | .forallE ty body => .forallE (abstractAt offset fv ty) (abstractAt (offset + 1) fv body)
  | .letE ty val body =>
    .letE (abstractAt offset fv ty) (abstractAt offset fv val) (abstractAt (offset + 1) fv body)
  | .mdata inner => .mdata (abstractAt offset fv inner)

def stripMData : Expr → Expr
  | .mdata inner => stripMData inner
  | other => other

theorem liftLooseBVars_zero (e : Expr) (c : Nat) :
    liftLooseBVars c 0 e = e := by
  induction e generalizing c with
  | bvar idx => exact ite_self _
  | fvar _ => rfl
  | sort _ => rfl
  | app fn arg ihf iha => show app _ _ = _; rw [ihf c, iha c]
  | lam ty body iht ihb => show lam _ _ = _; rw [iht c, ihb (c + 1)]
  | forallE ty body iht ihb => show forallE _ _ = _; rw [iht c, ihb (c + 1)]
  | letE ty val body iht ihv ihb => show letE _ _ _ = _; rw [iht c, ihv c, ihb (c + 1)]
  | mdata inner ih => exact congrArg mdata (ih c)

theorem liftLooseBVars_closed (e : Expr) (c a : Nat) (h : hasLooseBVarGe c e = false) :
    liftLooseBVars c a e = e := by
  induction e generalizing c with
  | bvar idx => exact ite_eq_right (of_decide_eq_false h)
  | fvar _ => rfl
  | sort _ => rfl
  | app fn arg ihf iha =>
    have h := Bool.or_eq_false_iff.mp h
    show app _ _ = _; rw [ihf c h.1, iha c h.2]
  | lam ty body iht ihb =>
    have h := Bool.or_eq_false_iff.mp h
    show lam _ _ = _; rw [iht c h.1, ihb (c + 1) h.2]
  | forallE ty body iht ihb =>
    have h := Bool.or_eq_false_iff.mp h
    show forallE _ _ = _; rw [iht c h.1, ihb (c + 1) h.2]
  | letE ty val body iht ihv ihb =>
    have h := Bool.or_eq_false_iff.mp h
    have h' := Bool.or_eq_false_iff.mp h.1
    show letE _ _ _ = _; rw [iht c h'.1, ihv c h'.2, ihb (c + 1) h.2]
  | mdata inner ih => exact congrArg mdata (ih c h)

theorem instantiateAt_closed (e val : Expr) (offset : Nat)
    (h : hasLooseBVarGe offset e = false) :
    instantiateAt offset val e = e := by
  induction e generalizing offset with
  | bvar idx => exact ite_eq_left (Nat.lt_of_not_le (of_decide_eq_false h))
  | fvar _ => rfl
  | sort _ => rfl
  | app fn arg ihf iha =>
    have h := Bool.or_eq_false_iff.mp h
    show app _ _ = _; rw [ihf offset h.1, iha offset h.2]
  | lam ty body iht ihb =>
    have h := Bool.or_eq_false_iff.mp h
    show lam _ _ = _; rw [iht offset h.1, ihb (offset + 1) h.2]
  | forallE ty body iht ihb =>
    have h := Bool.or_eq_false_iff.mp h
    show forallE _ _ = _; rw [iht offset h.1, ihb (offset + 1) h.2]
  | letE ty valE body iht ihv ihb =>
    have h := Bool.or_eq_false_iff.mp h
    have h' := Bool.or_eq_false_iff.mp h.1
    show letE _ _ _ = _; rw [iht offset h'.1, ihv offset h'.2, ihb (offset + 1) h.2]
  | mdata inner ih => exact congrArg mdata (ih offset h)

theorem abstractAt_no_fvar_closed (e : Expr) (offset fv : Nat)
    (hf : hasFVar e = false) (hb : hasLooseBVarGe offset e = false) :
    abstractAt offset fv e = e := by
  induction e generalizing offset with
  | bvar idx => exact ite_eq_right (of_decide_eq_false hb)
  | fvar _ =>
    exact Bool.noConfusion hf
  | sort _ => rfl
  | app fn arg ihf iha =>
    have hf := Bool.or_eq_false_iff.mp hf
    have hb := Bool.or_eq_false_iff.mp hb
    show app _ _ = _; rw [ihf offset hf.1 hb.1, iha offset hf.2 hb.2]
  | lam ty body iht ihb =>
    have hf := Bool.or_eq_false_iff.mp hf
    have hb := Bool.or_eq_false_iff.mp hb
    show lam _ _ = _; rw [iht offset hf.1 hb.1, ihb (offset + 1) hf.2 hb.2]
  | forallE ty body iht ihb =>
    have hf := Bool.or_eq_false_iff.mp hf
    have hb := Bool.or_eq_false_iff.mp hb
    show forallE _ _ = _; rw [iht offset hf.1 hb.1, ihb (offset + 1) hf.2 hb.2]
  | letE ty val body iht ihv ihb =>
    have hf := Bool.or_eq_false_iff.mp hf
    have hb := Bool.or_eq_false_iff.mp hb
    have hf' := Bool.or_eq_false_iff.mp hf.1
    have hb' := Bool.or_eq_false_iff.mp hb.1
    show letE _ _ _ = _; rw [iht offset hf'.1 hb'.1, ihv offset hf'.2 hb'.2, ihb (offset + 1) hf.2 hb.2]
  | mdata inner ih => exact congrArg mdata (ih offset hf hb)

theorem instantiateAt_abstractAt (e : Expr) (offset fv : Nat) :
    instantiateAt offset (.fvar fv) (abstractAt offset fv e) = e := by
  induction e generalizing offset with
  | bvar idx =>
    by_cases hle : offset ≤ idx
    · simp only [abstractAt, hle, ↓reduceIte, instantiateAt]
      have hnotlt : ¬(idx + 1 < offset) := by omega
      have hneq : idx + 1 ≠ offset := by omega
      simp only [hnotlt, hneq, ↓reduceIte, Nat.add_sub_cancel]
    · have hlt : idx < offset := Nat.lt_of_not_le hle
      simp only [abstractAt, hle, ↓reduceIte, instantiateAt, hlt]
  | fvar id =>
    by_cases heq : id = fv
    · subst heq
      simp only [abstractAt, ↓reduceIte, instantiateAt, Nat.lt_irrefl, liftLooseBVars]
    · simp only [abstractAt, heq, ↓reduceIte, instantiateAt]
  | sort _ => rfl
  | app fn arg ihf iha => show app _ _ = _; rw [ihf offset, iha offset]
  | lam ty body iht ihb => show lam _ _ = _; rw [iht offset, ihb (offset + 1)]
  | forallE ty body iht ihb => show forallE _ _ = _; rw [iht offset, ihb (offset + 1)]
  | letE ty val body iht ihv ihb =>
    show letE _ _ _ = _; rw [iht offset, ihv offset, ihb (offset + 1)]
  | mdata inner ih => exact congrArg mdata (ih offset)

theorem stripMData_idempotent (e : Expr) : stripMData (stripMData e) = stripMData e := by
  induction e with
  | mdata inner ih =>
    exact ih
  | _ => rfl

end Expr

def isMData : Expr → Bool
  | .mdata _ => true
  | _ => false

theorem stripMData_not_mdata (e : Expr) : isMData (Expr.stripMData e) = false := by
  induction e with
  | mdata _ ih => exact ih
  | _ => rfl

end Proofseam.KCheck
