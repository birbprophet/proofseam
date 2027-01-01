import proofseam.kcheck.session.whnf

namespace Proofseam.KCheck.Session

open Proofseam.KCheck
def isDefEqNoCache (env : Env) (fuel specBudget : Nat) (a b : SExpr) : Bool :=
  if fuel = 0 then false else if a = b then true else if specAttempt env specBudget a b then true else isDefEqUnfolded env fuel a b

def pairInCache (cache : List (SExpr × SExpr)) (a b : SExpr) : Bool := cache.contains (a, b) || cache.contains (b, a)

def isDefEqWithSpecCache (env : Env) (fuel specBudget : Nat) (cache : List (SExpr × SExpr)) (a b : SExpr) : Bool × List (SExpr × SExpr) :=
  if fuel = 0 then (false, cache) else if a = b then (true, cache)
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

theorem spec_cache_preserves_verdict (env : Env) (fuel specBudget : Nat) (cache : List (SExpr × SExpr)) (a b : SExpr) (hv : SpecCacheValid env specBudget cache) : (isDefEqWithSpecCache env fuel specBudget cache a b).1 = isDefEqNoCache env fuel specBudget a b ∧ SpecCacheValid env specBudget (isDefEqWithSpecCache env fuel specBudget cache a b).2 := by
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
          · have hxyf := Bool.eq_false_iff.mpr hxy; simp only [hxyf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, fun p q hpq => (List.mem_cons.mp hpq).elim (fun heq => by cases heq; simp only [specAttempt, hsp, hxyf]) (hv p q)⟩

theorem spec_failure_never_poisons_fallback (env : Env) (fuel specBudget : Nat) (cache : List (SExpr × SExpr)) (a b : SExpr) (hfuel : fuel ≠ 0) (hfallback : isDefEqUnfolded env fuel a b = true) : (isDefEqWithSpecCache env fuel specBudget cache a b).1 = true := by
  unfold isDefEqWithSpecCache; simp only [hfuel, ↓reduceIte]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
  · simp only [hab, ↓reduceIte]
    cases specArgs? env a b with
    | none => exact hfallback
    | some xy =>
      by_cases hmem : pairInCache cache a b = true
      · simp only [hmem, ↓reduceIte, hfallback]
      · simp only [Bool.eq_false_iff.mpr hmem, Bool.false_eq_true, ↓reduceIte]; cases isDefEqUnfolded env specBudget xy.1 xy.2 <;> simp [hfallback]

theorem spec_cache_only_short_circuits_speculation (env : Env) (fuel specBudget : Nat) (cache : List (SExpr × SExpr)) (a b : SExpr) (hfuel : fuel ≠ 0) (hab : a ≠ b) (hmem : pairInCache cache a b = true) : (isDefEqWithSpecCache env fuel specBudget cache a b).1 = isDefEqUnfolded env fuel a b := by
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
      | none => simp [hwf] at hw
      | some g =>
        rw [hwf] at hw; have hfg := ih fn g hwf
        cases g with
        | lam dom body => exact .trans (.appCongr hfg (.refl arg)) (.trans (.beta dom body arg) (ih _ r hw))
        | _ => cases hw; exact .appCongr hfg (.refl arg)
    | const name lvls =>
      simp only [whnfFuel] at hw
      cases hlu : lookupDecl env name with
      | none => rw [hlu] at hw; cases hw; exact .refl _
      | some d =>
        rw [hlu] at hw; dsimp only at hw
        by_cases hcond : (d.hint != .irreducible && d.levelParams.length == lvls.length) = true
        · simp only [hcond, ↓reduceIte] at hw; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
          cases hval : d.val with | none => rw [hval] at hw; cases hw; exact .refl _ | some v => rw [hval] at hw; exact .trans (.delta hlu hcond.1 hcond.2 hval) (ih _ r hw)
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hw; cases hw; exact .refl _
    | _ => simp only [whnfFuel] at hw; cases hw; exact .refl _

theorem isDefEqUnfolded_sound (env : Env) (n : Nat) (a b : SExpr) (h : isDefEqUnfolded env n a b = true) : SConvertible env a b := by
  cases n with
  | zero => exact Bool.noConfusion h
  | succ n =>
    simp only [isDefEqUnfolded, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hred
    · exact .refl _
    · cases ha : whnfFuel env (n + 1) a with
      | none => simp [ha] at hred
      | some x =>
        rw [ha] at hred
        cases hb : whnfFuel env (n + 1) b with
        | none => rw [hb] at hred; cases x <;> exact Bool.noConfusion hred
        | some y =>
          rw [hb] at hred; have hax := whnfFuel_sound env (n + 1) a x ha; have hby := whnfFuel_sound env (n + 1) b y hb
          cases x with
          | sort u => cases y with | sort v => exact .trans hax (.trans (.sortNorm (of_decide_eq_true hred)) (.symm hby)) | _ => exact nomatch (of_decide_eq_true hred)
          | _ => have hxy := of_decide_eq_true hred; subst hxy; exact .trans hax (.symm hby)

private theorem specArgs?_eq_some (env : Env) (a b x y : SExpr) (h : specArgs? env a b = some (x, y)) : ∃ c ls1 ls2, a = .app (.const c ls1) x ∧ b = .app (.const c ls2) y ∧ ls1.map Level.normalize = ls2.map Level.normalize := by
  cases a with
  | app fa xa =>
    cases fa with
    | const c1 ls1 =>
      cases b with
      | app fb xb =>
        cases fb with
        | const c2 ls2 =>
          simp only [specArgs?] at h; split at h
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hlu : lookupDecl env c1 with
            | none => simp [hlu] at h
            | some d =>
              rw [hlu] at h; dsimp only at h; split at h
              · cases h; rcases hc with ⟨rfl, hl⟩; exact ⟨c1, ls1, ls2, rfl, rfl, hl⟩
              · cases h
          · cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem spec_cache_sound_wrt_convertible (env : Env) (fuel specBudget : Nat) (cache : List (SExpr × SExpr)) (a b : SExpr) (h : (isDefEqWithSpecCache env fuel specBudget cache a b).1 = true) : SConvertible env a b := by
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
            obtain ⟨c, ls1, ls2, rfl, rfl, hl⟩ := specArgs?_eq_some env a b x y hsp
            exact .appCongr (.constNorm hl) (isDefEqUnfolded_sound env specBudget x y hxy)

theorem specCacheValid_mono_prefix (e1 e2 : Env) (specBudget : Nat) (cache : List (SExpr × SExpr)) (hc1 : EnvClosed e1) (hc2 : EnvClosed e2) (hpre : EnvPrefix e1 e2) (hv : SpecCacheValid e1 specBudget cache) (hcl : SpecCacheClosed e1 cache) : SpecCacheValid e2 specBudget cache ∧ SpecCacheClosed e2 cache := by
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
            cases hlu : lookupDecl e1 c1 with | none => rfl | some d =>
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

theorem isDefEqNoCache_symm (env : Env) (fuel specBudget : Nat) (a b : SExpr) : isDefEqNoCache env fuel specBudget a b = isDefEqNoCache env fuel specBudget b a := by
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

theorem pairKey_injective (a1 b1 a2 b2 : Nat) (hb1 : b1 < idBound) (hb2 : b2 < idBound) (heq : pairKey a1 b1 = pairKey a2 b2) : a1 = a2 ∧ b1 = b2 := by
  simp only [pairKey, idBound] at heq hb1 hb2; omega
theorem finalUnequalKey_symm (a b : Nat) : finalUnequalKey a b = finalUnequalKey b a := by unfold finalUnequalKey; rw [Nat.min_comm, Nat.max_comm]
theorem specUnequalKey_symm (a b : Nat) : specUnequalKey a b = specUnequalKey b a := by unfold specUnequalKey; rw [Nat.min_comm, Nat.max_comm]
theorem finalUnequalKey_eq_iff (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) : finalUnequalKey a b = finalUnequalKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1 ▸ h.2 ▸ rfl) (fun h => h.1 ▸ h.2 ▸ finalUnequalKey_symm a b)⟩
  have hk := pairKey_injective _ _ _ _ (Nat.max_lt.mpr ⟨ha, hb⟩) (Nat.max_lt.mpr ⟨hc, hd⟩) h; omega
theorem specUnequalKey_eq_iff (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) : specUnequalKey a b = specUnequalKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1 ▸ h.2 ▸ rfl) (fun h => h.1 ▸ h.2 ▸ specUnequalKey_symm a b)⟩
  have hk := pairKey_injective _ _ _ _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left a b) (Nat.le_max_left a b)) (Nat.max_lt.mpr ⟨ha, hb⟩)) (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left c d) (Nat.le_max_left c d)) (Nat.max_lt.mpr ⟨hc, hd⟩)) h; omega
theorem final_spec_key_disjoint (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : a ≠ b) : (finalUnequalKey a b == specUnequalKey c d) = false := by
  rw [beq_eq_false_iff_ne]; simp only [finalUnequalKey, specUnequalKey, pairKey, idBound] at ha hb hc hd ⊢; omega
theorem spec_final_key_disjoint (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : c ≠ d) : (finalUnequalKey a b == specUnequalKey c d) = false := by
  rw [beq_eq_false_iff_ne]; simp only [finalUnequalKey, specUnequalKey, pairKey, idBound] at ha hb hc hd ⊢; omega
theorem isFinalKey_finalUnequalKey (a b : Nat) (ha : a < idBound) (hb : b < idBound) (hne : a ≠ b) : isFinalKey (finalUnequalKey a b) = true := by
  unfold isFinalKey; rw [decide_eq_true_eq]; simp only [finalUnequalKey, pairKey, idBound] at ha hb ⊢; omega
theorem isSpecKey_specUnequalKey (a b : Nat) (ha : a < idBound) (hb : b < idBound) (hne : a ≠ b) : isSpecKey (specUnequalKey a b) = true := by
  unfold isSpecKey; rw [decide_eq_true_eq]; simp only [specUnequalKey, pairKey, idBound] at ha hb ⊢; omega
theorem final_spec_partition_disjoint (k : Nat) (h : isFinalKey k = true) : isSpecKey k = false := by
  unfold isFinalKey at h; rw [decide_eq_true_eq] at h; unfold isSpecKey; rw [decide_eq_false_iff_not]; omega
theorem spec_write_never_poisons_final_lookup (unequal : List Nat) (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : a ≠ b) : (specUnequalKey c d :: unequal).contains (finalUnequalKey a b) = unequal.contains (finalUnequalKey a b) := by
  simp only [List.contains_cons, final_spec_key_disjoint a b c d ha hb hc hd hne, Bool.false_or]
theorem final_write_never_poisons_spec_lookup (unequal : List Nat) (a b c d : Nat) (ha : a < idBound) (hb : b < idBound) (hc : c < idBound) (hd : d < idBound) (hne : c ≠ d) : (finalUnequalKey a b :: unequal).contains (specUnequalKey c d) = unequal.contains (specUnequalKey c d) := by
  have hne' : (specUnequalKey c d == finalUnequalKey a b) = false := beq_false_of_ne (Ne.symm (beq_eq_false_iff_ne.mp (spec_final_key_disjoint a b c d ha hb hc hd hne)))
  simp only [List.contains_cons, hne', Bool.false_or]

end Proofseam.KCheck.Session
