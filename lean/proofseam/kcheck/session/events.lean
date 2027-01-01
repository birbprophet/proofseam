import proofseam.kcheck.session.invariant

namespace Proofseam.KCheck.Session

open Proofseam.KCheck
inductive SessionEvent where | checkDecl (decl : Decl) | evict (policy : EvictPolicy) deriving DecidableEq, Repr

def runFresh (env : Env) (F D S : Nat) : List SessionEvent → List Bool × Env
  | [] => ([], env)
  | .checkDecl d :: rest => let (ok, env') := checkDeclFresh env F D S d; let (vs, finalEnv) := runFresh env' F D S rest; (ok :: vs, finalEnv)
  | .evict _ :: rest => runFresh env F D S rest

def runSession (s : SessionState) (F D S : Nat) : List SessionEvent → List Bool × SessionState
  | [] => ([], s)
  | .checkDecl d :: rest => let (ok, s') := checkDeclSession s F D S d; let (vs, finalState) := runSession s' F D S rest; (ok :: vs, finalState)
  | .evict policy :: rest => runSession (evictSession s policy) F D S rest

theorem session_rollback_reset_equiv (F D S : Nat) (s : SessionState) (hs : SessionInvariant F D S s) (events : List SessionEvent) : (runSession s F D S events).1 = (runFresh s.env F D S events).1 ∧ (runSession s F D S events).2.env = (runFresh s.env F D S events).2 ∧ SessionInvariant F D S (runSession s F D S events).2 := by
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

theorem empty_session_equiv_fresh (F D S : Nat) (events : List SessionEvent) : (runSession SessionState.empty F D S events).1 = (runFresh [] F D S events).1 ∧ (runSession SessionState.empty F D S events).2.env = (runFresh [] F D S events).2 := by
  have h := session_rollback_reset_equiv F D S SessionState.empty (sessionInvariant_empty F D S) events
  exact ⟨h.1, h.2.1⟩

def constIgnoringEnv : Env :=
  [{ name := 1, levelParams := [], ty := .forallE (.sort (.succ .zero)) (.sort (.succ .zero)), val := some (.lam (.sort (.succ .zero)) (.sort .zero)), hint := .regular 1, isTheorem := false }]

def specWitnessLhs : SExpr := .app (.const 1 []) (.sort .zero)
def specWitnessRhs : SExpr := .app (.const 1 []) (.sort (.succ .zero))

theorem spec_failure_isolation_witness : specAttempt constIgnoringEnv 4 specWitnessLhs specWitnessRhs = false ∧ let r1 := isDefEqWithSpecCache constIgnoringEnv 6 4 [] specWitnessLhs specWitnessRhs; r1.1 = true ∧ (specWitnessLhs, specWitnessRhs) ∈ r1.2 ∧ (isDefEqWithSpecCache constIgnoringEnv 6 4 r1.2 specWitnessLhs specWitnessRhs).1 = true := by
  decide

def lookupArenaIdx : List SExpr → Nat → SExpr → Option Nat
  | [], _, _ => none
  | x :: xs, base, e => if e = x then some base else lookupArenaIdx xs (base + 1) e

private theorem lookupArenaIdx_ge (xs : List SExpr) (base : Nat) (e : SExpr) (i : Nat) (h : lookupArenaIdx xs base e = some i) : base ≤ i ∧ i < base + xs.length := by
  induction xs generalizing base with
  | nil => cases h
  | cons x rest ih =>
    simp only [lookupArenaIdx] at h; split at h
    · cases h; simp only [List.length_cons]; omega
    · obtain ⟨h1, h2⟩ := ih (base + 1) h; simp only [List.length_cons]; omega

private theorem lookupArenaIdx_inj (xs : List SExpr) (base : Nat) (e1 e2 : SExpr) (i : Nat) (h1 : lookupArenaIdx xs base e1 = some i) (h2 : lookupArenaIdx xs base e2 = some i) : e1 = e2 := by
  induction xs generalizing base with
  | nil => cases h1
  | cons x rest ih =>
    simp only [lookupArenaIdx] at h1 h2; split at h1
    · rename_i he1; cases h1; split at h2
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

theorem shared_unequal_witness : (finalUnequalKey 1 2 == specUnequalKey 1 2) = false ∧ let r1 := isDefEqWithSharedCache witnessArenaIds constIgnoringEnv 6 4 SharedDefEqCache.empty specWitnessLhs specWitnessRhs; r1.1 = true ∧ specUnequalKey 1 2 ∈ r1.2.unequal ∧ finalUnequalKey 1 2 ∈ r1.2.equal ∧ (isDefEqWithSharedCache witnessArenaIds constIgnoringEnv 6 4 { equal := [], unequal := r1.2.unequal } specWitnessLhs specWitnessRhs).1 = true := by
  decide

abbrev row := JsonCodec.jsonBoolRow

def lcg (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

def levelOfNat (n : Nat) : Level :=
  match n % 4 with | 0 => .zero | 1 => .succ .zero | 2 => .succ (.succ .zero) | _ => .succ (.succ (.succ .zero))

abbrev boolDigit := JsonCodec.boolDigit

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

end Proofseam.KCheck.Session
