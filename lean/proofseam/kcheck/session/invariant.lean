import proofseam.kcheck.session.typing

namespace Proofseam.KCheck.Session

open Proofseam.KCheck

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
                  if eqOk then (true, { env := decl :: s.env, whnfCache := whnfEntry :: s.whnfCache, typeCache := { expr := v, ty := vTy, info := exprInfo v } :: tyEntry :: s.typeCache, specFailCache := spec' })
                  else (false, s)
                | none => (false, s)
        | _ => (false, s)
      | none => (false, s)

def SessionInvariant (F D S : Nat) (s : SessionState) : Prop :=
  EnvClosed s.env ∧
  (∀ entry ∈ s.whnfCache, entry.info = exprInfo entry.expr ∧ (∀ k ∈ entry.expr.usedConsts, containsConst s.env k = true) ∧ whnfFuel s.env F entry.expr = some entry.reduced) ∧
  (∀ entry ∈ s.typeCache, EntryDerivedIn s.env F D entry) ∧ SpecCacheValid s.env S s.specFailCache ∧ SpecCacheClosed s.env s.specFailCache

theorem sessionInvariant_empty (F D S : Nat) : SessionInvariant F D S SessionState.empty :=
  ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem evict_preserves_invariant (F D S : Nat) (s : SessionState) (policy : EvictPolicy) (hs : SessionInvariant F D S s) : SessionInvariant F D S (evictSession s policy) := by
  rcases hs with ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  cases policy with
  | all => exact ⟨hclosed, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | whnfOnly => exact ⟨hclosed, (fun _ h => nomatch h), htype, hspecV, hspecC⟩
  | typeOnly => exact ⟨hclosed, hwhnf, (fun _ h => nomatch h), hspecV, hspecC⟩
  | specOnly => exact ⟨hclosed, hwhnf, htype, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | keepEveryOther => exact ⟨hclosed, (fun e h => hwhnf e (dropEveryOther_sub _ e h)), (fun e h => htype e (dropEveryOther_sub _ e h)), (fun p q h => hspecV p q (dropEveryOther_sub _ (p, q) h)), (fun p q h => hspecC p q (dropEveryOther_sub _ (p, q) h))⟩

private theorem activeWhnfPairs_sound (env : Env) (F : Nat) (scope : DeclScope) (wcache : List WhnfCacheEntry) (hw : ∀ entry ∈ wcache, whnfFuel env F entry.expr = some entry.reduced) : WhnfCacheSound env F (activeWhnfPairs scope wcache) := by
  intro e r hmem; simp only [activeWhnfPairs, List.mem_map, List.mem_filter] at hmem; rcases hmem with ⟨entry, ⟨hent, _⟩, heq⟩; cases heq; exact hw entry hent

private theorem lookupTypeGuarded_sound (env : Env) (F D : Nat) (scope : DeclScope) (tcache : List TypedCacheEntry) (e ty : SExpr) (ht : ∀ entry ∈ tcache, EntryDerivedIn env F D entry) (hlu : lookupTypeGuarded scope tcache e = some ty) : inferTypeFuel env F [] D e = some ty := by
  induction tcache with
  | nil => cases hlu
  | cons entry rest ih =>
    simp only [lookupTypeGuarded] at hlu
    by_cases hcond : (entry.expr == e && scopeVisibleGuard scope entry.info) = true
    · simp only [hcond, ↓reduceIte] at hlu; cases hlu; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rw [← hcond.1]; exact (ht entry List.mem_cons_self).2.2
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hlu; exact ih (fun x hx => ht x (List.mem_cons_of_mem entry hx)) hlu

theorem rejected_decl_rollback (s : SessionState) (F D S : Nat) (decl : Decl) (hrej : (checkDeclSession s F D S decl).1 = false) : (checkDeclSession s F D S decl).2 = s := by
  unfold checkDeclSession at hrej ⊢
  by_cases h1 : (containsConst s.env decl.name || !noDup decl.levelParams) = true
  · simp only [h1, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
    by_cases h2 : (!decl.ty.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo decl.ty)) = true
    · simp only [h2, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
      cases hty : (match lookupTypeGuarded { env := s.env, levelParams := decl.levelParams } s.typeCache decl.ty with
        | some t => some t | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) [] D decl.ty) with
      | none => rfl | some tyOfTy =>
        rw [hty] at hrej; dsimp only at hrej ⊢
        cases hw : whnfWithCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) tyOfTy with
        | none => rfl | some sTy =>
          rw [hw] at hrej
          cases sTy with
          | sort u =>
            dsimp only at hrej ⊢
            by_cases h3 : (decl.isTheorem && !u.isAlwaysZero) = true
            · simp only [h3, ↓reduceIte]
            · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
              cases hval : decl.val with | none => rw [hval] at hrej; exact Bool.noConfusion hrej | some v =>
                rw [hval] at hrej; dsimp only at hrej ⊢
                by_cases h4 : (!v.isClosed || !scopeVisibleGuard { env := s.env, levelParams := decl.levelParams } (exprInfo v)) = true
                · simp only [h4, ↓reduceIte]
                · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
                  cases hvty : (match lookupTypeGuarded { env := s.env, levelParams := decl.levelParams } s.typeCache v with
                    | some t => some t | none => inferTypeWithWhnfCache s.env F (activeWhnfPairs { env := s.env, levelParams := decl.levelParams } s.whnfCache) [] D v) with
                  | none => rfl | some vTy =>
                    rw [hvty] at hrej; dsimp only at hrej ⊢
                    cases heq : (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).1 with
                    | true => simp only [heq, ↓reduceIte] at hrej; exact Bool.noConfusion hrej | false => simp only [Bool.false_eq_true, ↓reduceIte]
          | _ => rfl

private theorem whnfCache_cons_lift {e1 e2 : Env} {F : Nat} {wcache : List WhnfCacheEntry} {ex red : SExpr} (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2) (hexC : ∀ k ∈ ex.usedConsts, containsConst e1 k = true) (hred : whnfFuel e1 F ex = some red) (hw : ∀ entry ∈ wcache, entry.info = exprInfo entry.expr ∧ (∀ k ∈ entry.expr.usedConsts, containsConst e1 k = true) ∧ whnfFuel e1 F entry.expr = some entry.reduced) : ∀ entry ∈ ({ expr := ex, reduced := red, info := exprInfo ex } : WhnfCacheEntry) :: wcache, entry.info = exprInfo entry.expr ∧ (∀ k ∈ entry.expr.usedConsts, containsConst e2 k = true) ∧ whnfFuel e2 F entry.expr = some entry.reduced := by
  intro entry hent; rcases List.mem_cons.mp hent with rfl | hrest
  · exact ⟨rfl, fun k hk => liftConst_of_prefix hpre k (hexC k hk), by rw [whnfFuel_mono_prefix e1 e2 hc1 hc2 hpre F ex hexC]; exact hred⟩
  · obtain ⟨hm, hc, hr⟩ := hw entry hrest; exact ⟨hm, fun k hk => liftConst_of_prefix hpre k (hc k hk), by rw [whnfFuel_mono_prefix e1 e2 hc1 hc2 hpre F entry.expr hc]; exact hr⟩

private theorem typeCache_cons_lift {e1 e2 : Env} {F D : Nat} {tcache : List TypedCacheEntry} {ex ty : SExpr} (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2) (hexC : ∀ k ∈ ex.usedConsts, containsConst e1 k = true) (hinfer : inferTypeFuel e1 F [] D ex = some ty) (ht : ∀ entry ∈ tcache, EntryDerivedIn e1 F D entry) : ∀ entry ∈ ({ expr := ex, ty := ty, info := exprInfo ex } : TypedCacheEntry) :: tcache, EntryDerivedIn e2 F D entry := by
  intro entry hent; rcases List.mem_cons.mp hent with rfl | hrest
  · exact ⟨rfl, fun k hk => liftConst_of_prefix hpre k (hexC k hk), by rw [inferTypeFuel_mono_prefix e1 e2 hc1 hc2 hpre F D ex hexC]; exact hinfer⟩
  · obtain ⟨hm, hc, hr⟩ := ht entry hrest; exact ⟨hm, fun k hk => liftConst_of_prefix hpre k (hc k hk), by rw [inferTypeFuel_mono_prefix e1 e2 hc1 hc2 hpre F D entry.expr hc]; exact hr⟩

private theorem lookupOrInfer_eq (env : Env) (F D : Nat) (scope : DeclScope) (wcache : List WhnfCacheEntry) (tcache : List TypedCacheEntry) (e : SExpr)
    (hw : ∀ entry ∈ wcache, whnfFuel env F entry.expr = some entry.reduced) (ht : ∀ entry ∈ tcache, EntryDerivedIn env F D entry) :
    (match lookupTypeGuarded scope tcache e with | some t => some t | none => inferTypeWithWhnfCache env F (activeWhnfPairs scope wcache) [] D e) =
      inferTypeFuel env F [] D e := by
  cases hlu : lookupTypeGuarded scope tcache e with
  | some t => exact (lookupTypeGuarded_sound env F D scope tcache e t ht hlu).symm
  | none => exact typing_isolation_sound env F (activeWhnfPairs scope wcache) (activeWhnfPairs_sound env F scope wcache hw) [] D e

theorem session_step_equiv_fresh (F D S : Nat) (s : SessionState) (decl : Decl) (hs : SessionInvariant F D S s) : (checkDeclSession s F D S decl).1 = (checkDeclFresh s.env F D S decl).1 ∧ (checkDeclSession s F D S decl).2.env = (checkDeclFresh s.env F D S decl).2 ∧ SessionInvariant F D S (checkDeclSession s F D S decl).2 := by
  rcases hs with ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩; have hinv : SessionInvariant F D S s := ⟨hclosed, hwhnf, htype, hspecV, hspecC⟩
  unfold checkDeclSession checkDeclFresh
  by_cases hhdr : (containsConst s.env decl.name || !noDup decl.levelParams) = true
  · simp only [hhdr, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
  · have hhdrf := Bool.eq_false_iff.mpr hhdr; have hnotIn : containsConst s.env decl.name = false := (Bool.or_eq_false_iff.mp hhdrf).1
    simp only [hhdrf, Bool.false_eq_true, ↓reduceIte]; let scope : DeclScope := { env := s.env, levelParams := decl.levelParams }
    by_cases htyScope : (!decl.ty.isClosed || !scopeVisibleGuard scope (exprInfo decl.ty)) = true
    · simp only [scope] at htyScope; simp only [htyScope, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
    · have htyScopef := Bool.eq_false_iff.mpr htyScope
      have htyConsts : ∀ k ∈ decl.ty.usedConsts, containsConst s.env k = true := by simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at htyScopef; exact ((scope_visibility_guard_iff scope (exprInfo decl.ty)).mp htyScopef.2).2
      simp only [scope] at htyScopef; simp only [htyScopef, Bool.false_eq_true, ↓reduceIte]
      have hwSound := activeWhnfPairs_sound s.env F scope s.whnfCache (fun e he => (hwhnf e he).2.2)
      have htyEq := lookupOrInfer_eq s.env F D scope s.whnfCache s.typeCache decl.ty (fun e he => (hwhnf e he).2.2) htype; simp only [scope] at htyEq; rw [htyEq]
      cases htyRes : inferTypeFuel s.env F [] D decl.ty with | none => exact ⟨rfl, rfl, hinv⟩ | some tyOfTy =>
        dsimp only; have htyOfTyConsts := inferTypeFuel_preserves_consts s.env hclosed F D [] decl.ty tyOfTy (fun _ h => nomatch h) htyConsts htyRes
        have hwhnfEq := whnfWithCache_eq s.env F (activeWhnfPairs scope s.whnfCache) hwSound tyOfTy; simp only [scope] at hwhnfEq; rw [hwhnfEq]
        cases hwhnfRes : whnfFuel s.env F tyOfTy with | none => exact ⟨rfl, rfl, hinv⟩ | some sTy =>
          cases sTy with
          | sort u =>
            dsimp only
            by_cases hthm : (decl.isTheorem && !u.isAlwaysZero) = true
            · simp only [hthm, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
            · simp only [Bool.eq_false_iff.mpr hthm, Bool.false_eq_true, ↓reduceIte]; have hpre := envPrefix_cons hnotIn
              cases hval : decl.val with
              | none =>
                have hclosed' := envClosed_cons hclosed hnotIn (fun k hk => by simp only [Decl.usedConsts, hval, List.append_nil] at hk; exact htyConsts k hk)
                exact ⟨rfl, rfl, hclosed', whnfCache_cons_lift hclosed hclosed' hpre htyOfTyConsts hwhnfRes hwhnf, typeCache_cons_lift hclosed hclosed' hpre htyConsts htyRes htype, specCacheValid_mono_prefix s.env (decl :: s.env) S s.specFailCache hclosed hclosed' hpre hspecV hspecC⟩
              | some v =>
                dsimp only
                by_cases hvScope : (!v.isClosed || !scopeVisibleGuard scope (exprInfo v)) = true
                · simp only [scope] at hvScope; simp only [hvScope, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
                · have hvScopef := Bool.eq_false_iff.mpr hvScope
                  have hvConsts : ∀ k ∈ v.usedConsts, containsConst s.env k = true := by simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hvScopef; exact ((scope_visibility_guard_iff scope (exprInfo v)).mp hvScopef.2).2
                  simp only [scope] at hvScopef; simp only [hvScopef, Bool.false_eq_true, ↓reduceIte]
                  have hvTyEq := lookupOrInfer_eq s.env F D scope s.whnfCache s.typeCache v (fun e he => (hwhnf e he).2.2) htype; simp only [scope] at hvTyEq; rw [hvTyEq]
                  cases hvRes : inferTypeFuel s.env F [] D v with | none => exact ⟨rfl, rfl, hinv⟩ | some vTy =>
                    dsimp only; have hvTyConsts := inferTypeFuel_preserves_consts s.env hclosed F D [] v vTy (fun _ h => nomatch h) hvConsts hvRes
                    obtain ⟨hspEq, hspValid⟩ := spec_cache_preserves_verdict s.env F S s.specFailCache vTy decl.ty hspecV
                    have hspecC' : SpecCacheClosed s.env (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).2 := by
                      unfold isDefEqWithSpecCache; split; exact hspecC; split; exact hspecC; split
                      · split; exact hspecC; split; exact hspecC; exact fun p q hpq => (List.mem_cons.mp hpq).elim (fun heq => by cases heq; exact ⟨hvTyConsts, htyConsts⟩) (hspecC p q)
                      · exact hspecC
                    rw [← hspEq]
                    cases heqOk : (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).1 with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial, hinv⟩
                    | true =>
                      simp only [↓reduceIte]
                      have hclosed' := envClosed_cons hclosed hnotIn (fun k hk => by simp only [Decl.usedConsts, hval, List.mem_append] at hk; exact hk.elim (htyConsts k) (hvConsts k))
                      have htc1 := typeCache_cons_lift hclosed hclosed' hpre htyConsts htyRes htype
                      exact ⟨trivial, trivial, hclosed', whnfCache_cons_lift hclosed hclosed' hpre htyOfTyConsts hwhnfRes hwhnf,
                        fun entry hent => (List.mem_cons.mp hent).elim (fun h => by cases h; exact ⟨rfl, fun k hk => liftConst_of_prefix hpre k (hvConsts k hk), by rw [inferTypeFuel_mono_prefix s.env (decl :: s.env) hclosed hclosed' hpre F D v hvConsts]; exact hvRes⟩) (htc1 entry),
                        specCacheValid_mono_prefix s.env (decl :: s.env) S (isDefEqWithSpecCache s.env F S s.specFailCache vTy decl.ty).2 hclosed hclosed' hpre hspValid hspecC'⟩
          | _ => exact ⟨rfl, rfl, hinv⟩

end Proofseam.KCheck.Session
