import proofseam.kcheck.session.soundness

namespace Proofseam.KCheck.Session

open Proofseam.KCheck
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
  JsonCodec.decodeBoolRowChars cs >>= fun (domain, verdict, tokens) =>
    if domain == "typing_isolation".toList then match tokens with
      | [tK, tU, tV] => parseTypingKindChars tK >>= fun k => JsonCodec.parseNatChars tU >>= fun u => JsonCodec.parseNatChars tV >>= fun v => some (.typingIsolation verdict k u v) | _ => none
    else if domain == "scope_guard".toList then match tokens with
      | [tK, tDU, tUU, tEC, tUC] => parseScopeKindChars tK >>= fun k => JsonCodec.parseNatChars tDU >>= fun du => JsonCodec.parseNatChars tUU >>= fun uu => JsonCodec.parseNatChars tEC >>= fun ec => JsonCodec.parseNatChars tUC >>= fun uc => some (.scopeGuard verdict k du uu ec uc) | _ => none
    else if domain == "spec_isolation".toList then match tokens with
      | [tK, tH] => parseSpecKindChars tK >>= fun k => JsonCodec.parseNatChars tH >>= fun h => some (.specIsolation verdict k h) | _ => none
    else if domain == "rollback_stream".toList then match tokens with
      | [tI, tU, tV, tP, tB] => JsonCodec.parseNatChars tI >>= fun i => JsonCodec.parseNatChars tU >>= fun u => JsonCodec.parseNatChars tV >>= fun v => parseEvictTagChars tP >>= fun p => JsonCodec.parseBitsChars tB >>= fun bs => some (.rollbackStream verdict i u v p bs) | _ => none
    else none

def decodeRow (line : String) : Option DecodedRow := decodeRowChars line.toList

private theorem parseTypingKind_roundtrip (k : TypingCaseKind) : parseTypingKindChars (typingCaseTag k).toList = some k := by cases k <;> decide
private theorem parseScopeKind_roundtrip (k : ScopeCaseKind) : parseScopeKindChars (scopeCaseTag k).toList = some k := by cases k <;> decide
private theorem parseSpecKind_roundtrip (k : SpecCaseKind) : parseSpecKindChars (specCaseTag k).toList = some k := by cases k <;> decide
private theorem parseEvictTag_roundtrip (p : EvictPolicy) : parseEvictTagChars (evictTag p).toList = some p := by cases p <;> decide

theorem decodeRow_renderVector_typingIsolation (k : TypingCaseKind) (u v : Nat) (verdict : Bool) : decodeRow (renderVector (.typingIsolation k u v verdict)) = some (.typingIsolation verdict k u v) := by
  have hk : JsonCodec.isCleanToken (typingCaseTag k) = true := by cases k <;> decide
  unfold renderVector decodeRow decodeRowChars
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "typing_isolation" verdict _ (by simp only [List.all_cons, List.all_nil, Bool.and_true, hk, JsonCodec.isCleanToken_toString])]
  refine JsonCodec.optionBind_eq rfl ?_; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact JsonCodec.optionBind_eq (parseTypingKind_roundtrip k) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString u) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString v) rfl))

theorem decodeRow_renderVector_scopeGuard (k : ScopeCaseKind) (du uu ec uc : Nat) (verdict : Bool) : decodeRow (renderVector (.scopeGuard k du uu ec uc verdict)) = some (.scopeGuard verdict k du uu ec uc) := by
  have hk : JsonCodec.isCleanToken (scopeCaseTag k) = true := by cases k <;> decide
  unfold renderVector decodeRow decodeRowChars
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "scope_guard" verdict _ (by simp only [List.all_cons, List.all_nil, Bool.and_true, hk, JsonCodec.isCleanToken_toString])]
  refine JsonCodec.optionBind_eq rfl ?_; simp only [show ("scope_guard".toList == "typing_isolation".toList) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact JsonCodec.optionBind_eq (parseScopeKind_roundtrip k) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString du) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString uu) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString ec) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString uc) rfl))))

theorem decodeRow_renderVector_specIsolation (k : SpecCaseKind) (h : Nat) (verdict : Bool) : decodeRow (renderVector (.specIsolation k h verdict)) = some (.specIsolation verdict k h) := by
  have hk : JsonCodec.isCleanToken (specCaseTag k) = true := by cases k <;> decide
  unfold renderVector decodeRow decodeRowChars
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "spec_isolation" verdict _ (by simp only [List.all_cons, List.all_nil, Bool.and_true, hk, JsonCodec.isCleanToken_toString])]
  refine JsonCodec.optionBind_eq rfl ?_; simp only [show ("spec_isolation".toList == "typing_isolation".toList) = false by decide, show ("spec_isolation".toList == "scope_guard".toList) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact JsonCodec.optionBind_eq (parseSpecKind_roundtrip k) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString h) rfl)

theorem decodeRow_renderVector_rollbackStream (seed idx u v : Nat) (pol : EvictPolicy) (bs : List Bool) (eqv : Bool) (hne : bs ≠ []) : decodeRow (renderVector (.rollbackStream seed idx u v pol bs eqv)) = some (.rollbackStream eqv idx u v pol bs) := by
  have hp : JsonCodec.isCleanToken (evictTag pol) = true := by cases pol <;> decide
  have hb : JsonCodec.isCleanToken (String.intercalate "" (bs.map boolDigit)) = true := JsonCodec.isCleanToken_bits bs hne
  unfold renderVector decodeRow decodeRowChars
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "rollback_stream" eqv _ (by simp only [List.all_cons, List.all_nil, Bool.and_true, JsonCodec.isCleanToken_toString, hp, hb])]
  refine JsonCodec.optionBind_eq rfl ?_; simp only [show ("rollback_stream".toList == "typing_isolation".toList) = false by decide, show ("rollback_stream".toList == "scope_guard".toList) = false by decide, show ("rollback_stream".toList == "spec_isolation".toList) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  exact JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString idx) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString u) (JsonCodec.optionBind_eq (JsonCodec.parseNatChars_toString v) (JsonCodec.optionBind_eq (parseEvictTag_roundtrip pol) (JsonCodec.optionBind_eq (JsonCodec.parseBitsChars_bits bs) rfl))))

private theorem runSession_checkDecl_ne_nil (s : SessionState) (F D S : Nat) (d : Decl) (rest : List SessionEvent) : (runSession s F D S (.checkDecl d :: rest)).1 ≠ [] := by unfold runSession; exact List.cons_ne_nil _ _
private theorem rollbackStream_verdicts_ne_nil (seed idx : Nat) : (runSession SessionState.empty 10 8 4 (rollbackStreamEvents seed idx)).1 ≠ [] := by unfold rollbackStreamEvents; exact runSession_checkDecl_ne_nil _ _ _ _ _ _

private theorem structuredVectors_rollback_wf (seed : Nat) (v : SessionVector) (hv : v ∈ structuredVectors seed) : ∀ s i u w pol bs eqv, v = .rollbackStream s i u w pol bs eqv → s = seed ∧ bs ≠ [] := by
  intro s i u w pol bs eqv heq; subst heq; simp only [structuredVectors, List.mem_flatMap, List.mem_append, List.mem_singleton] at hv
  rcases hv with ⟨n, _, ((h1 | h2) | h3) | h4⟩
  · simp only [typingIsolationVectors, List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with h | h | h <;> cases h
  · simp only [scopeGuardVectors, List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with h | h | h | h <;> cases h
  · simp only [specIsolationVectors, List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h | h | h <;> cases h
  · simp only [rollbackStreamVector, SessionVector.rollbackStream.injEq] at h4; exact ⟨h4.1, h4.2.2.2.2.2.1 ▸ rollbackStream_verdicts_ne_nil seed n⟩

theorem encodeCase_sound (seed : Nat) (v : SessionVector) (hv : v ∈ structuredVectors seed) : ∃ d : DecodedRow, decodeRow (renderVector v) = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed := by
  have hs := structuredVectors_sound seed v hv
  cases v with
  | typingIsolation k u w verd => exact ⟨.typingIsolation verd k u w, decodeRow_renderVector_typingIsolation k u w verd, rfl, ⟨rfl, rfl, rfl, rfl⟩, hs⟩
  | scopeGuard k du uu ec uc verd => exact ⟨.scopeGuard verd k du uu ec uc, decodeRow_renderVector_scopeGuard k du uu ec uc verd, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hs⟩
  | specIsolation k h verd => exact ⟨.specIsolation verd k h, decodeRow_renderVector_specIsolation k h verd, rfl, ⟨rfl, rfl, rfl⟩, hs⟩
  | rollbackStream s i u w pol bs eqv =>
    obtain ⟨hsEq, hne⟩ := structuredVectors_rollback_wf seed _ hv s i u w pol bs eqv rfl; subst hsEq
    exact ⟨.rollbackStream eqv i u w pol bs, decodeRow_renderVector_rollbackStream s i u w pol bs eqv hne, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hs⟩

theorem emitVectors_sound (seed : Nat) (line : String) (hline : line ∈ vectors seed) : ∃ v ∈ structuredVectors seed, ∃ d : DecodedRow, renderVector v = line ∧ decodeRow line = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed := by
  simp only [vectors, List.mem_map] at hline; rcases hline with ⟨v, hv, rfl⟩
  obtain ⟨d, hdec, hver, hm, hs⟩ := encodeCase_sound seed v hv; exact ⟨v, hv, d, rfl, hdec, hver, hm, hs⟩

theorem emitVectors_sound_iff (seed : Nat) (line : String) : line ∈ vectors seed ↔ ∃ v ∈ structuredVectors seed, ∃ d : DecodedRow, renderVector v = line ∧ decodeRow line = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed :=
  ⟨emitVectors_sound seed line, fun ⟨v, hv, _, hrend, _⟩ => List.mem_map.mpr ⟨v, hv, hrend⟩⟩

theorem vectors_sound (seed : Nat) : ∀ line ∈ vectors seed, ∃ v ∈ structuredVectors seed, ∃ d : DecodedRow, renderVector v = line ∧ decodeRow line = some d ∧ d.verdict = v.verdict ∧ d.MatchesVector v ∧ d.Sound seed :=
  fun line hline => emitVectors_sound seed line hline

theorem structuredVectors_length (seed : Nat) : (structuredVectors seed).length = 88 := by
  simp only [structuredVectors, List.length_flatMap, List.length_append, typingIsolationVectors, scopeGuardVectors, specIsolationVectors, List.length_cons, List.length_nil]; decide

end Proofseam.KCheck.Session
