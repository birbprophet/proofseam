import proofseam.kcheck.session.events

namespace Proofseam.KCheck.Session

open Proofseam.KCheck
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

private theorem typingIsolation_case_eval (kind : TypingCaseKind) (u : Nat) (hu : u < 3) : whnfFuel [] 6 (typingIsolationTerm kind u) = some (.sort (levelOfNat (u + 1))) ∧ (inferTypeFuel [] 6 [] 6 (typingIsolationTerm kind u)).isSome = (kind == .wellTypedErased) := by
  have huCases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases huCases with rfl | rfl | rfl <;> cases kind <;> decide

private theorem typingIsolation_one_sound (kind : TypingCaseKind) (u : Nat) (hu : u < 3) : SessionVectorSound (.typingIsolation kind u ((u + 1) % 4) (inferTypeWithWhnfCache [] 6 (typingIsolationWCache u) [] 6 (typingIsolationTerm kind u)).isSome) := by
  have hwc := typingIsolationWCache_sound u
  obtain ⟨hwhnf, hinf⟩ := typingIsolation_case_eval kind u hu
  have hiso := typing_isolation_sound [] 6 (typingIsolationWCache u) hwc [] 6 (typingIsolationTerm kind u)
  exact ⟨rfl, hwc, hwhnf, rfl, by rw [hiso], by rw [hiso, hinf]⟩

theorem typingIsolationVectors_sound (seed : Nat) : ∀ v ∈ typingIsolationVectors seed, SessionVectorSound v := by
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
  · exact fun _ _ h => nomatch h
  · exact scopeOriginEnv_closed envConst

private theorem scopeEntry_derived (u c1 : Nat) : EntryDerivedIn (scopeOriginEnv c1) 6 6 (scopeCacheEntry u c1) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk
    simp only [scopeCacheEntry, SExpr.usedConsts, List.append_nil, List.nil_append, List.mem_singleton] at hk
    subst hk; simp only [containsConst, scopeOriginEnv, lookupDecl, scopeBaseDecl, beq_self_eq_true, ↓reduceIte, Option.isSome_some]
  · simp only [inferTypeFuel, inferTypeWithWhnfCache, scopeCacheEntry, scopeOriginEnv, lookupDecl, scopeBaseDecl,
      beq_self_eq_true, ↓reduceIte, List.length_nil, SExpr.substLevels, levelSubst, whnfWithCache, lookupWhnf, whnfFuel,
      isDefEqUnfolded, SExpr.instAt, decide_true, Bool.true_or]

private theorem scopeGuard_reuse_sound (kind : ScopeCaseKind) (declU usedU envConst c1 : Nat) (hnotMissing : kind ≠ .constMissing) (hcon : ConsistentEnvs (scopeOriginEnv c1) (scopeTarget envConst declU).env) : SessionVectorSound (.scopeGuard kind declU usedU envConst c1 (scopeVisibleGuard (scopeTarget envConst declU) (scopeCacheEntry usedU c1).info)) :=
  ⟨rfl, scope_visibility_guard_iff _ _,
   fun _ => (reuse_sound_iff_guarded (scopeOriginEnv c1) (scopeTarget envConst declU) 6 6
     (scopeCacheEntry usedU c1) (scopeOriginEnv_closed c1) (scopeTarget_closed envConst declU)
     hcon (scopeEntry_derived usedU c1)).symm,
   fun h => False.elim (hnotMissing h)⟩

theorem scopeGuardVectors_sound (seed : Nat) : ∀ v ∈ scopeGuardVectors seed, SessionVectorSound v := by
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

private theorem specIsolation_eval (h : Nat) (hh : 1 ≤ h ∧ h ≤ 4) : specAttempt (specIsolationEnv h) 4 (specIsolationPair .ignoreArgDiff).1 (specIsolationPair .ignoreArgDiff).2 = false ∧ isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair .ignoreArgDiff).1 (specIsolationPair .ignoreArgDiff).2 = true ∧ isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair .idArgDiff).1 (specIsolationPair .idArgDiff).2 = false ∧ isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair .idArgSame).1 (specIsolationPair .idArgSame).2 = true := by
  have hhCases : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hhCases with rfl | rfl | rfl | rfl <;> decide

private theorem specIsolation_one_sound (kind : SpecCaseKind) (h : Nat) (verdict : Bool) (hverd : verdict = isDefEqNoCache (specIsolationEnv h) 8 4 (specIsolationPair kind).1 (specIsolationPair kind).2) (hign : kind = .ignoreArgDiff → specAttempt (specIsolationEnv h) 4 (specIsolationPair kind).1 (specIsolationPair kind).2 = false ∧ verdict = true) : SessionVectorSound (.specIsolation kind h verdict) := by
  have hsp := (spec_cache_preserves_verdict (specIsolationEnv h) 8 4 [] (specIsolationPair kind).1 (specIsolationPair kind).2 (fun _ _ hm => nomatch hm)).1
  have hsh := (shared_unequal_cache_preserves_verdict specIsolationArenaIds (specIsolationEnv h) 8 4 SharedDefEqCache.empty
    (specIsolationPair kind).1 (specIsolationPair kind).2 (sharedDefEqCacheValid_empty _ _ _ _)).1
  refine ⟨hverd, hverd.trans hsp.symm, hverd.trans hsh.symm, fun htrue => ?_, hign⟩
  exact spec_cache_sound_wrt_convertible (specIsolationEnv h) 8 4 [] _ _ ((hverd.trans hsp.symm).symm.trans htrue)

theorem specIsolationVectors_sound (seed : Nat) : ∀ v ∈ specIsolationVectors seed, SessionVectorSound v := by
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

theorem rollbackStreamVector_sound (seed idx : Nat) : SessionVectorSound (rollbackStreamVector seed idx) := by
  have heq := empty_session_equiv_fresh 10 8 4 (rollbackStreamEvents seed idx)
  refine ⟨rfl, rfl, rfl, by simp only [heq.1, heq.2, Bool.and_self, decide_true], rfl, heq.1, heq.2,
    by simp only [rollbackStreamEvents, List.mem_cons, true_or, or_true],
    by simp only [rollbackStreamEvents, List.mem_cons, true_or, or_true]⟩

theorem structuredVectors_sound (seed : Nat) : ∀ v ∈ structuredVectors seed, SessionVectorSound v := by
  intro v hv
  simp only [structuredVectors, List.mem_flatMap, List.mem_append, List.mem_singleton] at hv
  rcases hv with ⟨n, _, ((hv | hv) | hv) | rfl⟩
  · exact typingIsolationVectors_sound (lcg (seed + n * 31)) v hv
  · exact scopeGuardVectors_sound (lcg (seed + n * 31)) v hv
  · exact specIsolationVectors_sound (lcg (seed + n * 31)) v hv
  · exact rollbackStreamVector_sound seed n

end Proofseam.KCheck.Session
