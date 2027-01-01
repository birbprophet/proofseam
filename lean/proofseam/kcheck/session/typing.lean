import proofseam.kcheck.session.sharedcache

namespace Proofseam.KCheck.Session

open Proofseam.KCheck
def inferTypeFuel (env : Env) (F : Nat) (ctx : List SExpr) (depth : Nat) (e : SExpr) : Option SExpr :=
  inferTypeWithWhnfCache env F [] ctx depth e

theorem typing_isolation_sound (env : Env) (F : Nat) (wcache : List (SExpr × SExpr)) (hs : WhnfCacheSound env F wcache) (ctx : List SExpr) (depth : Nat) (e : SExpr) : inferTypeWithWhnfCache env F wcache ctx depth e = inferTypeFuel env F ctx depth e := by
  unfold inferTypeFuel
  induction depth generalizing ctx e with
  | zero => rfl
  | succ d ih =>
    cases e with
    | bvar _ | sort _ | const _ _ => rfl
    | lam dom body | forallE dom body => simp only [inferTypeWithWhnfCache, ih ctx dom, ih (dom :: ctx) body, whnfWithCache_eq env F wcache hs, whnfWithCache_eq env F [] (fun _ _ h => nomatch h)]
    | app fn arg => simp only [inferTypeWithWhnfCache, ih ctx fn, ih ctx arg, whnfWithCache_eq env F wcache hs, whnfWithCache_eq env F [] (fun _ _ h => nomatch h)]

theorem erased_arg_typing_isolation (env : Env) (F depth : Nat) (wcache : List (SExpr × SExpr)) (hs : WhnfCacheSound env F wcache) (dom body badArg : SExpr) (herased : body.hasLooseBVarGe 0 = false) (hbad : inferTypeFuel env F [] depth badArg = none) : whnfFuel env (F + 2) (.app (.lam dom body) badArg) = whnfFuel env (F + 1) body ∧ inferTypeWithWhnfCache env F wcache [] (depth + 1) (.app (.lam dom body) badArg) = none := by
  refine ⟨by simp only [whnfFuel, SExpr.instAt_closed body badArg 0 herased], ?_⟩
  rw [typing_isolation_sound env F wcache hs [] (depth + 1) (.app (.lam dom body) badArg)]
  simp only [inferTypeFuel, inferTypeWithWhnfCache]
  cases inferTypeWithWhnfCache env F [] [] depth (.lam dom body) with
  | none => rfl
  | some fnTy => dsimp only; cases whnfWithCache env F [] fnTy with | none => rfl | some fw => cases fw with | forallE _ _ => unfold inferTypeFuel at hbad; dsimp only; rw [hbad] | _ => rfl

def erasedIllTypedTerm : SExpr := .app (.lam (.sort .zero) (.sort .zero)) (.app (.sort .zero) (.sort .zero))

theorem typing_isolation_counterexample_witness : whnfFuel [] 4 erasedIllTypedTerm = some (.sort .zero) ∧ inferTypeFuel [] 4 [] 4 (.sort .zero) = some (.sort (.succ .zero)) ∧ inferTypeWithWhnfCache [] 4 [(erasedIllTypedTerm, .sort .zero)] [] 4 erasedIllTypedTerm = none := by
  decide

private theorem ctx_cons_closed (env : Env) (dom : SExpr) (ctx : List SExpr)
    (hctx : ∀ t ∈ ctx, ∀ k ∈ t.usedConsts, containsConst env k = true)
    (hdom : ∀ k ∈ dom.usedConsts, containsConst env k = true) :
    ∀ t ∈ dom :: ctx, ∀ k ∈ t.usedConsts, containsConst env k = true := fun t ht => by
  rcases List.mem_cons.mp ht with rfl | hr; exact hdom; exact hctx t hr

theorem liftConst_of_prefix {e1 e2 : Env} (hpre : EnvPrefix e1 e2) (k : Nat) (hk : containsConst e1 k = true) : containsConst e2 k = true := by
  simp only [containsConst] at hk ⊢
  cases hlu : lookupDecl e1 k with | none => simp [hlu] at hk | some d => rw [hpre k d hlu]; rfl

theorem inferTypeFuel_preserves_consts (env : Env) (hc : EnvClosed env) (F depth : Nat) (ctx : List SExpr) (e ty : SExpr) (hctx : ∀ t ∈ ctx, ∀ k ∈ t.usedConsts, containsConst env k = true) (he : ∀ k ∈ e.usedConsts, containsConst env k = true) (hinfer : inferTypeFuel env F ctx depth e = some ty) : ∀ k ∈ ty.usedConsts, containsConst env k = true := by
  unfold inferTypeFuel at hinfer
  induction depth generalizing ctx e ty with
  | zero => cases hinfer
  | succ d ih =>
    cases e with
    | bvar idx =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hget : ctx[idx]? with | none => simp [hget] at hinfer | some t => rw [hget] at hinfer; cases hinfer; exact fun k hk => hctx t (List.mem_of_getElem? hget) k (SExpr.mem_usedConsts_liftBVars t 0 (idx + 1) k hk)
    | sort _ => simp only [inferTypeWithWhnfCache] at hinfer; cases hinfer; intro k hk; simp [SExpr.usedConsts] at hk
    | const name lvls =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hlu : lookupDecl env name with | none => simp [hlu] at hinfer | some decl =>
        rw [hlu] at hinfer; dsimp only at hinfer; split at hinfer
        · cases hinfer; intro k hk; rw [SExpr.usedConsts_substLevels] at hk; exact hc name decl hlu k (by simp [Decl.usedConsts, hk])
        · cases hinfer
    | lam dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at he; simp only [inferTypeWithWhnfCache] at hinfer
      cases hdt : inferTypeWithWhnfCache env F [] ctx d dom with | none => simp [hdt] at hinfer | some domTy =>
        rw [hdt] at hinfer; dsimp only at hinfer
        cases hdw : whnfWithCache env F [] domTy with | none => simp [hdw] at hinfer | some s =>
          rw [hdw] at hinfer
          cases s with
          | sort _ =>
            cases hbt : inferTypeWithWhnfCache env F [] (dom :: ctx) d body with | none => simp [hbt] at hinfer | some bodyTy =>
              rw [hbt] at hinfer; cases hinfer
              have hbtC := ih (dom :: ctx) body bodyTy (ctx_cons_closed env dom ctx hctx (fun k hk => he k (Or.inl hk))) (fun k hk => he k (Or.inr hk)) hbt
              exact fun k hk => (List.mem_append.mp hk).elim (fun h1 => he k (Or.inl h1)) (hbtC k)
          | _ => cases hinfer
    | forallE dom body =>
      simp only [inferTypeWithWhnfCache] at hinfer
      cases hdt : inferTypeWithWhnfCache env F [] ctx d dom with | none => simp [hdt] at hinfer | some domTy =>
        rw [hdt] at hinfer; dsimp only at hinfer
        cases hdw : whnfWithCache env F [] domTy with | none => simp [hdw] at hinfer | some s1 =>
          rw [hdw] at hinfer
          cases s1 with
          | sort _ =>
            cases hbt : inferTypeWithWhnfCache env F [] (dom :: ctx) d body with | none => simp [hbt] at hinfer | some bodyTy =>
              rw [hbt] at hinfer; dsimp only at hinfer
              cases hbw : whnfWithCache env F [] bodyTy with | none => simp [hbw] at hinfer | some s2 => rw [hbw] at hinfer; cases s2 with | sort _ => cases hinfer; intro k hk; simp [SExpr.usedConsts] at hk | _ => cases hinfer
          | _ => cases hinfer
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at he; simp only [inferTypeWithWhnfCache] at hinfer
      cases hft : inferTypeWithWhnfCache env F [] ctx d fn with | none => simp [hft] at hinfer | some fnTy =>
        rw [hft] at hinfer; dsimp only at hinfer; have hftC := ih ctx fn fnTy hctx (fun k hk => he k (Or.inl hk)) hft
        cases hfw : whnfWithCache env F [] fnTy with | none => simp [hfw] at hinfer | some fw =>
          rw [hfw] at hinfer; have hfwC := whnfFuel_preserves_consts env hc F fnTy fw hftC (by simpa [whnfWithCache, lookupWhnf] using hfw)
          cases fw with
          | forallE dom cod =>
            cases hat : inferTypeWithWhnfCache env F [] ctx d arg with | none => simp [hat] at hinfer | some argTy =>
              rw [hat] at hinfer; dsimp only at hinfer; split at hinfer
              · cases hinfer; exact fun k hk => (SExpr.mem_usedConsts_instAt cod arg 0 k hk).elim (fun h1 => hfwC k (by simp [SExpr.usedConsts, h1])) (fun h2 => he k (Or.inr h2))
              · cases hinfer
          | _ => cases hinfer

theorem inferTypeFuel_congr_envs (e1 e2 : Env) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hcon : ConsistentEnvs e1 e2) (F depth : Nat) (ctx : List SExpr) (e : SExpr) (hctx1 : ∀ t ∈ ctx, ∀ k ∈ t.usedConsts, containsConst e1 k = true) (hctx2 : ∀ t ∈ ctx, ∀ k ∈ t.usedConsts, containsConst e2 k = true) (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) (h2 : ∀ k ∈ e.usedConsts, containsConst e2 k = true) : inferTypeFuel e1 F ctx depth e = inferTypeFuel e2 F ctx depth e := by
  unfold inferTypeFuel
  induction depth generalizing ctx e with
  | zero => rfl
  | succ d ih =>
    cases e with
    | bvar _ | sort _ => rfl
    | const name _ => simp only [inferTypeWithWhnfCache, lookup_eq_of_consistent hcon (h1 name (by simp [SExpr.usedConsts])) (h2 name (by simp [SExpr.usedConsts]))]
    | lam dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hdEq := ih ctx dom hctx1 hctx2 (fun k hk => h1 k (Or.inl hk)) (fun k hk => h2 k (Or.inl hk))
      have hbEq := ih (dom :: ctx) body (ctx_cons_closed e1 dom ctx hctx1 (fun k hk => h1 k (Or.inl hk))) (ctx_cons_closed e2 dom ctx hctx2 (fun k hk => h2 k (Or.inl hk))) (fun k hk => h1 k (Or.inr hk)) (fun k hk => h2 k (Or.inr hk))
      simp only [inferTypeWithWhnfCache, hdEq, hbEq]
      cases hdt2 : inferTypeWithWhnfCache e2 F [] ctx d dom with | none => rfl | some domTy =>
        simp only [whnfWithCache, lookupWhnf, whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F domTy
          (inferTypeFuel_preserves_consts e1 hc1 F d ctx dom domTy hctx1 (fun k hk => h1 k (Or.inl hk)) (hdEq.trans hdt2))
          (inferTypeFuel_preserves_consts e2 hc2 F d ctx dom domTy hctx2 (fun k hk => h2 k (Or.inl hk)) hdt2)]
    | forallE dom body =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hctx1' := ctx_cons_closed e1 dom ctx hctx1 (fun k hk => h1 k (Or.inl hk)); have hctx2' := ctx_cons_closed e2 dom ctx hctx2 (fun k hk => h2 k (Or.inl hk))
      have hdEq := ih ctx dom hctx1 hctx2 (fun k hk => h1 k (Or.inl hk)) (fun k hk => h2 k (Or.inl hk))
      have hbEq := ih (dom :: ctx) body hctx1' hctx2' (fun k hk => h1 k (Or.inr hk)) (fun k hk => h2 k (Or.inr hk))
      simp only [inferTypeWithWhnfCache, hdEq, hbEq]
      cases hdt2 : inferTypeWithWhnfCache e2 F [] ctx d dom with | none => rfl | some domTy =>
        simp only [whnfWithCache, lookupWhnf, whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F domTy
          (inferTypeFuel_preserves_consts e1 hc1 F d ctx dom domTy hctx1 (fun k hk => h1 k (Or.inl hk)) (hdEq.trans hdt2))
          (inferTypeFuel_preserves_consts e2 hc2 F d ctx dom domTy hctx2 (fun k hk => h2 k (Or.inl hk)) hdt2)]
        cases whnfFuel e2 F domTy with | none => rfl | some s =>
          cases s with
          | sort _ =>
            dsimp only
            cases hbt2 : inferTypeWithWhnfCache e2 F [] (dom :: ctx) d body with | none => rfl | some bodyTy =>
              dsimp only; rw [whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F bodyTy
                (inferTypeFuel_preserves_consts e1 hc1 F d (dom :: ctx) body bodyTy hctx1' (fun k hk => h1 k (Or.inr hk)) (hbEq.trans hbt2))
                (inferTypeFuel_preserves_consts e2 hc2 F d (dom :: ctx) body bodyTy hctx2' (fun k hk => h2 k (Or.inr hk)) hbt2)]
          | _ => rfl
    | app fn arg =>
      simp only [SExpr.usedConsts, List.mem_append] at h1 h2
      have hfnEq := ih ctx fn hctx1 hctx2 (fun k hk => h1 k (Or.inl hk)) (fun k hk => h2 k (Or.inl hk))
      have hargEq := ih ctx arg hctx1 hctx2 (fun k hk => h1 k (Or.inr hk)) (fun k hk => h2 k (Or.inr hk))
      simp only [inferTypeWithWhnfCache, hfnEq, hargEq]
      cases hft2 : inferTypeWithWhnfCache e2 F [] ctx d fn with | none => rfl | some fnTy =>
        have hft1C := inferTypeFuel_preserves_consts e1 hc1 F d ctx fn fnTy hctx1 (fun k hk => h1 k (Or.inl hk)) (hfnEq.trans hft2)
        have hft2C := inferTypeFuel_preserves_consts e2 hc2 F d ctx fn fnTy hctx2 (fun k hk => h2 k (Or.inl hk)) hft2
        have hfwEq := whnfFuel_congr_envs e1 e2 hc1 hc2 hcon F fnTy hft1C hft2C; simp only [whnfWithCache, lookupWhnf, hfwEq]
        cases hfw2 : whnfFuel e2 F fnTy with | none => rfl | some fw =>
          cases fw with
          | forallE dom cod =>
            dsimp only
            have hfw1C := whnfFuel_preserves_consts e1 hc1 F fnTy (.forallE dom cod) hft1C (hfwEq.trans hfw2)
            have hfw2C := whnfFuel_preserves_consts e2 hc2 F fnTy (.forallE dom cod) hft2C hfw2
            cases hat2 : inferTypeWithWhnfCache e2 F [] ctx d arg with | none => rfl | some argTy =>
              dsimp only; rw [isDefEqUnfolded_congr_envs e1 e2 hc1 hc2 hcon F argTy dom
                (inferTypeFuel_preserves_consts e1 hc1 F d ctx arg argTy hctx1 (fun k hk => h1 k (Or.inr hk)) (hargEq.trans hat2))
                (inferTypeFuel_preserves_consts e2 hc2 F d ctx arg argTy hctx2 (fun k hk => h2 k (Or.inr hk)) hat2)
                (fun k hk => hfw1C k (by simp [SExpr.usedConsts, hk])) (fun k hk => hfw2C k (by simp [SExpr.usedConsts, hk]))]
          | _ => rfl

theorem inferTypeFuel_mono_prefix (e1 e2 : Env) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2) (F depth : Nat) (e : SExpr) (h1 : ∀ k ∈ e.usedConsts, containsConst e1 k = true) : inferTypeFuel e2 F [] depth e = inferTypeFuel e1 F [] depth e :=
  (inferTypeFuel_congr_envs e1 e2 hc1 hc2 (envPrefix_consistent hpre) F depth [] e
    (fun _ h => nomatch h) (fun _ h => nomatch h) h1 (fun k hk => liftConst_of_prefix hpre k (h1 k hk))).symm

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

theorem scope_visibility_guard_iff (scope : DeclScope) (info : CacheInfo) : scopeVisibleGuard scope info = true ↔ (∀ u ∈ info.usedLevels, u ∈ scope.levelParams) ∧ (∀ c ∈ info.usedConsts, containsConst scope.env c = true) := by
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

theorem reuse_sound_iff_guarded (originEnv : Env) (scope : DeclScope) (F D : Nat) (entry : TypedCacheEntry) (hcOrig : EnvClosed originEnv) (hcScope : EnvClosed scope.env) (hcon : ConsistentEnvs originEnv scope.env) (hderived : EntryDerivedIn originEnv F D entry) : ReusableSoundly scope F D entry ↔ scopeVisibleGuard scope entry.info = true := by
  rcases hderived with ⟨hinfo, horigConsts, hinferOrig⟩; rw [hinfo, scope_visibility_guard_iff]
  exact ⟨fun ⟨h, _⟩ => h, fun ⟨hl, hc⟩ => ⟨⟨hl, hc⟩, by rw [← inferTypeFuel_congr_envs originEnv scope.env hcOrig hcScope hcon F D [] entry.expr (fun _ h => nomatch h) (fun _ h => nomatch h) horigConsts hc]; exact hinferOrig⟩⟩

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
  | .whnfOnly => { s with whnfCache := [] } | .typeOnly => { s with typeCache := [] } | .specOnly => { s with specFailCache := [] }
  | .keepEveryOther => { s with whnfCache := dropEveryOther s.whnfCache, typeCache := dropEveryOther s.typeCache, specFailCache := dropEveryOther s.specFailCache }

def lookupTypeGuarded (scope : DeclScope) (tcache : List TypedCacheEntry) (e : SExpr) : Option SExpr :=
  match tcache with | [] => none | entry :: rest => if entry.expr == e && scopeVisibleGuard scope entry.info then some entry.ty else lookupTypeGuarded scope rest e

def activeWhnfPairs (scope : DeclScope) (wcache : List WhnfCacheEntry) : List (SExpr × SExpr) :=
  (wcache.filter fun entry => scopeVisibleGuard scope entry.info).map fun entry => (entry.expr, entry.reduced)

end Proofseam.KCheck.Session
