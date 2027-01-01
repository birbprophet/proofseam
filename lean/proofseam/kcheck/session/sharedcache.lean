import proofseam.kcheck.session.defeq

namespace Proofseam.KCheck.Session

open Proofseam.KCheck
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
  if fuel = 0 then (false, cache) else if a = b then (true, cache)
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
          else if isDefEqUnfolded env specBudget x y then (true, { cache with equal := finalKey :: cache.equal })
          else
            let unequalWithSpec := specKey :: cache.unequal; let res := isDefEqUnfolded env fuel a b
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
    SharedDefEqCacheValid ids env fuel specBudget SharedDefEqCache.empty := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem shared_final_hit_eq (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) (a b : SExpr) (ia ib : Nat) (ha : ids.idOf a = some ia) (hb : ids.idOf b = some ib) (p q : SExpr) (ip iq : Nat) (hp : ids.idOf p = some ip) (hq : ids.idOf q = some iq) (hkey : finalUnequalKey ia ib = finalUnequalKey ip iq) : isDefEqNoCache env fuel specBudget a b = isDefEqNoCache env fuel specBudget p q := by
  rcases (finalUnequalKey_eq_iff ia ib ip iq (ids.bound a ia ha) (ids.bound b ib hb) (ids.bound p ip hp) (ids.bound q iq hq)).mp hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ids.inj a p ia ha hp, ids.inj b q ib hb hq]
  · rw [ids.inj a q ia ha hq, ids.inj b p ib hb hp, isDefEqNoCache_symm]

private theorem shared_spec_hit_eq (ids : ArenaIds) (env : Env) (specBudget : Nat) (a b : SExpr) (ia ib : Nat) (ha : ids.idOf a = some ia) (hb : ids.idOf b = some ib) (p q : SExpr) (ip iq : Nat) (hp : ids.idOf p = some ip) (hq : ids.idOf q = some iq) (hkey : specUnequalKey ia ib = specUnequalKey ip iq) : specAttempt env specBudget a b = specAttempt env specBudget p q := by
  rcases (specUnequalKey_eq_iff ia ib ip iq (ids.bound a ia ha) (ids.bound b ib hb) (ids.bound p ip hp) (ids.bound q iq hq)).mp hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ids.inj a p ia ha hp, ids.inj b q ib hb hq]
  · rw [ids.inj a q ia ha hq, ids.inj b p ib hb hp, specAttempt_symm]

private theorem recordFinal_valid (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) (equal unequal : List Nat) (a b : SExpr) (ia ib : Nat) (ha : ids.idOf a = some ia) (hb : ids.idOf b = some ib) (hneId : ia ≠ ib) (heqV : ∀ k ∈ equal, ∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = finalUnequalKey ip iq ∧ isDefEqNoCache env fuel specBudget p q = true) (huneqV : ∀ k ∈ unequal, (∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = finalUnequalKey ip iq ∧ isDefEqNoCache env fuel specBudget p q = false) ∨ (∃ p q ip iq, ids.idOf p = some ip ∧ ids.idOf q = some iq ∧ ip ≠ iq ∧ k = specUnequalKey ip iq ∧ specAttempt env specBudget p q = false)) (hnoCache : isDefEqNoCache env fuel specBudget a b = isDefEqUnfolded env fuel a b) : let res := isDefEqUnfolded env fuel a b; let finalKey := finalUnequalKey ia ib; res = isDefEqNoCache env fuel specBudget a b ∧ SharedDefEqCacheValid ids env fuel specBudget (if res then { equal := finalKey :: equal, unequal := unequal } else { equal := equal, unequal := finalKey :: unequal }) := by
  dsimp only
  cases hres : isDefEqUnfolded env fuel a b with
  | true => simp only [↓reduceIte, hnoCache, hres]; exact ⟨trivial, fun k hk => (List.mem_cons.mp hk).elim (fun rfl => ⟨a, b, ia, ib, ha, hb, hneId, rfl, hnoCache.trans hres⟩) (heqV k), huneqV⟩
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hnoCache, hres]; exact ⟨trivial, heqV, fun k hk => (List.mem_cons.mp hk).elim (fun rfl => Or.inl ⟨a, b, ia, ib, ha, hb, hneId, rfl, hnoCache.trans hres⟩) (huneqV k)⟩

theorem shared_unequal_cache_preserves_verdict (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) (cache : SharedDefEqCache) (a b : SExpr) (hv : SharedDefEqCacheValid ids env fuel specBudget cache) : (isDefEqWithSharedCache ids env fuel specBudget cache a b).1 = isDefEqNoCache env fuel specBudget a b ∧ SharedDefEqCacheValid ids env fuel specBudget (isDefEqWithSharedCache ids env fuel specBudget cache a b).2 := by
  rcases hv with ⟨heqV, huneqV⟩; have hvFull : SharedDefEqCacheValid ids env fuel specBudget cache := ⟨heqV, huneqV⟩
  unfold isDefEqWithSharedCache
  by_cases hf : fuel = 0
  · subst hf; simp only [↓reduceIte, isDefEqNoCache]; exact ⟨trivial, hvFull⟩
  · simp only [hf, ↓reduceIte]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, isDefEqNoCache, hf]; exact ⟨trivial, hvFull⟩
    · simp only [hab, ↓reduceIte]
      cases ha : ids.idOf a with | none => exact ⟨rfl, hvFull⟩ | some ia =>
        cases hb : ids.idOf b with | none => exact ⟨rfl, hvFull⟩ | some ib =>
          dsimp only; have hneId : ia ≠ ib := fun h => hab (ids.inj a b ia ha (h ▸ hb))
          have hiaB := ids.bound a ia ha; have hibB := ids.bound b ib hb
          by_cases hhitEq : cache.equal.contains (finalUnequalKey ia ib) = true
          · simp only [hhitEq, ↓reduceIte]
            obtain ⟨p, q, ip, iq, hp, hq, _, hkey, htrue⟩ := heqV _ (by simpa [List.contains_eq_mem] using hhitEq)
            rw [shared_final_hit_eq ids env fuel specBudget a b ia ib ha hb p q ip iq hp hq hkey, htrue]; exact ⟨rfl, hvFull⟩
          · simp only [Bool.eq_false_iff.mpr hhitEq, Bool.false_eq_true, ↓reduceIte]
            by_cases hhitUneq : cache.unequal.contains (finalUnequalKey ia ib) = true
            · simp only [hhitUneq, ↓reduceIte]
              rcases huneqV _ (by simpa [List.contains_eq_mem] using hhitUneq) with ⟨p, q, ip, iq, hp, hq, _, hkey, hfalse⟩ | ⟨p, q, ip, iq, hp, hq, _, hkey, _⟩
              · rw [shared_final_hit_eq ids env fuel specBudget a b ia ib ha hb p q ip iq hp hq hkey, hfalse]; exact ⟨rfl, hvFull⟩
              · exact False.elim ((beq_eq_false_iff_ne.mp (final_spec_key_disjoint ia ib ip iq hiaB hibB (ids.bound p ip hp) (ids.bound q iq hq) hneId)) hkey)
            · simp only [Bool.eq_false_iff.mpr hhitUneq, Bool.false_eq_true, ↓reduceIte]
              cases hsp : specArgs? env a b with
              | none => exact recordFinal_valid ids env fuel specBudget cache.equal cache.unequal a b ia ib ha hb hneId heqV huneqV (by simp only [isDefEqNoCache, hf, hab, specAttempt, hsp, Bool.false_eq_true, ↓reduceIte])
              | some xy =>
                rcases xy with ⟨x, y⟩; dsimp only
                by_cases hhitSpec : cache.unequal.contains (specUnequalKey ia ib) = true
                · simp only [hhitSpec, ↓reduceIte]
                  have hspecFail : specAttempt env specBudget a b = false := by
                    rcases huneqV _ (by simpa [List.contains_eq_mem] using hhitSpec) with ⟨p, q, ip, iq, hp, hq, _, hkey, _⟩ | ⟨p, q, ip, iq, hp, hq, _, hkey, hfail⟩
                    · exact False.elim ((beq_eq_false_iff_ne.mp (spec_final_key_disjoint ip iq ia ib (ids.bound p ip hp) (ids.bound q iq hq) hiaB hibB hneId)) hkey.symm)
                    · rw [shared_spec_hit_eq ids env specBudget a b ia ib ha hb p q ip iq hp hq hkey]; exact hfail
                  exact recordFinal_valid ids env fuel specBudget cache.equal cache.unequal a b ia ib ha hb hneId heqV huneqV (by simp only [isDefEqNoCache, hf, hab, hspecFail, Bool.false_eq_true, ↓reduceIte])
                · simp only [Bool.eq_false_iff.mpr hhitSpec, Bool.false_eq_true, ↓reduceIte]
                  by_cases hxy : isDefEqUnfolded env specBudget x y = true
                  · simp only [hxy, ↓reduceIte]
                    have hnoCache : isDefEqNoCache env fuel specBudget a b = true := by simp only [isDefEqNoCache, hf, hab, specAttempt, hsp, hxy, ↓reduceIte]
                    rw [hnoCache]; exact ⟨rfl, fun k hk => (List.mem_cons.mp hk).elim (fun rfl => ⟨a, b, ia, ib, ha, hb, hneId, rfl, hnoCache⟩) (heqV k), huneqV⟩
                  · have hxyF := Bool.eq_false_iff.mpr hxy; have hspecFail : specAttempt env specBudget a b = false := by simp only [specAttempt, hsp, hxyF]
                    simp only [hxyF, Bool.false_eq_true, ↓reduceIte]
                    exact recordFinal_valid ids env fuel specBudget cache.equal (specUnequalKey ia ib :: cache.unequal) a b ia ib ha hb hneId heqV
                      (fun k hk => (List.mem_cons.mp hk).elim (fun rfl => Or.inr ⟨a, b, ia, ib, ha, hb, hneId, rfl, hspecFail⟩) (huneqV k))
                      (by simp only [isDefEqNoCache, hf, hab, hspecFail, Bool.false_eq_true, ↓reduceIte])

theorem shared_unequal_refines_spec_cache (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) (shared : SharedDefEqCache) (spec : List (SExpr × SExpr)) (a b : SExpr) (hsh : SharedDefEqCacheValid ids env fuel specBudget shared) (hsp : SpecCacheValid env specBudget spec) : (isDefEqWithSharedCache ids env fuel specBudget shared a b).1 = (isDefEqWithSpecCache env fuel specBudget spec a b).1 := by
  rw [(shared_unequal_cache_preserves_verdict ids env fuel specBudget shared a b hsh).1, (spec_cache_preserves_verdict env fuel specBudget spec a b hsp).1]

theorem shared_spec_write_never_poisons_verdict (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) (cache : SharedDefEqCache) (a b c d : SExpr) (ic id' : Nat) (hv : SharedDefEqCacheValid ids env fuel specBudget cache) (hc : ids.idOf c = some ic) (hd : ids.idOf d = some id') (hcd : c ≠ d) (hfail : specAttempt env specBudget c d = false) : (isDefEqWithSharedCache ids env fuel specBudget { cache with unequal := specUnequalKey ic id' :: cache.unequal } a b).1 = isDefEqNoCache env fuel specBudget a b :=
  (shared_unequal_cache_preserves_verdict ids env fuel specBudget { cache with unequal := specUnequalKey ic id' :: cache.unequal } a b
    ⟨hv.1, fun k hk => (List.mem_cons.mp hk).elim (fun rfl => Or.inr ⟨c, d, ic, id', hc, hd, fun h => hcd (ids.inj c d ic hc (h ▸ hd)), rfl, hfail⟩) (hv.2 k)⟩).1

theorem shared_unequal_sound_wrt_convertible (ids : ArenaIds) (env : Env) (fuel specBudget : Nat) (cache : SharedDefEqCache) (a b : SExpr) (hv : SharedDefEqCacheValid ids env fuel specBudget cache) (h : (isDefEqWithSharedCache ids env fuel specBudget cache a b).1 = true) : SConvertible env a b := by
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

theorem whnfWithCache_eq (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) (hs : WhnfCacheSound env F wcache) (e : SExpr) : whnfWithCache env F wcache e = whnfFuel env F e := by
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

end Proofseam.KCheck.Session
