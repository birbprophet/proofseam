import proofseam.kcheck.arena.codec

namespace Proofseam.KCheck.Arena
def decodeRow (row : String) : Option DecodedRow := decodeRowChars row.toList

theorem parseNat_repr (n : Nat) : parseNat n.repr = some n := JsonCodec.parseNat_repr n

theorem parseNat_toString (n : Nat) : parseNat (toString n) = some n := JsonCodec.parseNat_toString n

private theorem isCleanToken_exportRec (r : ExportRecord) : (exportRecTokens r).all JsonCodec.isCleanToken = true := by
  cases r with
  | nameStr _ _ e => cases e <;> (simp only [exportRecTokens, List.all_cons, List.all_nil, Bool.and_true, JsonCodec.isCleanToken_toString]; decide)
  | exprConst _ _ _ => have hc : JsonCodec.isCleanToken "ec" = true := (by decide); simp [exportRecTokens, hc, JsonCodec.isCleanToken_repr]
  | _ => simp only [exportRecTokens, List.all_cons, List.all_nil, Bool.and_true, JsonCodec.isCleanToken_toString]; decide

private theorem isCleanToken_arenaOp (op : ArenaOp) : (arenaOpTokens op).all JsonCodec.isCleanToken = true := by
  cases op <;> (simp only [arenaOpTokens, List.all_cons, List.all_nil, Bool.and_true, JsonCodec.isCleanToken_toString]; decide)

private theorem parseExportRec_append (r : ExportRecord) (rest : List (List Char)) :
    parseExportRec ((exportRecTokens r).map String.toList ++ rest) = some (r, rest) := by
  have hb := @JsonCodec.optionBind_eq
  have hn := JsonCodec.parseNatChars_toString
  cases r with
  | nameStr _ _ e => cases e <;> exact hb (hn _) (hb (hn _) rfl)
  | exprConst _ _ us => exact hb (hn _) (hb (hn _) (hb (JsonCodec.parseNatList_append us rest) rfl))
  | levelMax | levelIMax | exprApp | exprProj => exact hb (hn _) (hb (hn _) (hb (hn _) rfl))
  | exprLam | exprForall => exact hb (hn _) (hb (hn _) (hb (hn _) (hb (hn _) rfl)))
  | exprLet => exact hb (hn _) (hb (hn _) (hb (hn _) (hb (hn _) (hb (hn _) rfl))))
  | _ => exact hb (hn _) (hb (hn _) rfl)

private theorem parseExportRecs_append (rs : List ExportRecord) (rest : List (List Char)) :
    parseExportRecs rs.length ((rs.flatMap exportRecTokens).map String.toList ++ rest) = some (rs, rest) := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, List.flatMap_cons, List.map_append, List.append_assoc, parseExportRecs, parseExportRec_append, JsonCodec.some_bind, ih]

private theorem parseArenaOp_append (op : ArenaOp) (rest : List (List Char)) :
    parseArenaOp ((arenaOpTokens op).map String.toList ++ rest) = some (op, rest) := by
  have hb := @JsonCodec.optionBind_eq
  cases op with
  | evict => rfl
  | expBVar | sesBVar | rollback => exact hb (JsonCodec.parseNatChars_toString _) rfl
  | _ => exact hb (JsonCodec.parseNatChars_toString _) (hb (JsonCodec.parseNatChars_toString _) rfl)

private theorem parseArenaOps_append (ops : List ArenaOp) (rest : List (List Char)) :
    parseArenaOps ops.length ((ops.flatMap arenaOpTokens).map String.toList ++ rest) = some (ops, rest) := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, List.flatMap_cons, List.map_append, List.append_assoc, parseArenaOps, parseArenaOp_append, JsonCodec.some_bind, ih]

private theorem parseOrderingChars_orderingToken (ord : Ordering) :
    parseOrderingChars (orderingToken ord).toList = some ord := by
  cases ord <;> rfl

theorem decodeRow_encodeCase_dag (maxIds : Nat) (recs : List ExportRecord) :
    decodeRow (encodeCase (.dag maxIds recs)) =
      match runExport (ExportState.init maxIds) recs with
      | some st => some (.dag true maxIds (st.namesLen - 1) (st.levelsLen - 1) st.exprsLen recs)
      | none => some (.dag false maxIds 0 0 0 recs) := by
  have hrecs_clean : (recs.flatMap exportRecTokens).all JsonCodec.isCleanToken = true := by simp [List.all_flatMap, isCleanToken_exportRec]
  have hc0 : JsonCodec.isCleanToken "0" = true := by decide
  have hrecs := parseExportRecs_append recs []; rw [List.append_nil] at hrecs
  have hbind := @JsonCodec.optionBind_eq
  unfold encodeCase decodeRow decodeRowChars; dsimp only
  cases hrun : runExport (ExportState.init maxIds) recs with
  | none =>
    rw [show caseVerdict (.dag maxIds recs) = false by simp [caseVerdict, hrun]]
    rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "dag" false _ (by simp [JsonCodec.isCleanToken_repr, hc0, hrecs_clean])]
    refine hbind rfl (hbind (JsonCodec.parseNatChars_toString maxIds) (hbind (JsonCodec.parseNatChars_toString 0) (hbind (JsonCodec.parseNatChars_toString 0) (hbind (JsonCodec.parseNatChars_toString 0) (hbind (JsonCodec.parseNatChars_toString recs.length) ?_))))); dsimp only; rw [hrecs]
  | some st =>
    rw [show caseVerdict (.dag maxIds recs) = true by simp [caseVerdict, hrun]]
    rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "dag" true _ (by simp [JsonCodec.isCleanToken_repr, hrecs_clean])]
    refine hbind rfl (hbind (JsonCodec.parseNatChars_toString maxIds) (hbind (JsonCodec.parseNatChars_toString _) (hbind (JsonCodec.parseNatChars_toString _) (hbind (JsonCodec.parseNatChars_toString _) (hbind (JsonCodec.parseNatChars_toString recs.length) ?_))))); dsimp only; rw [hrecs]

theorem decodeRow_encodeCase_natLimb (raw : List Nat) :
    decodeRow (encodeCase (.natLimb raw)) = some (.natLimb (caseVerdict (.natLimb raw)) raw (trimLimbs raw)) := by
  unfold encodeCase decodeRow decodeRowChars
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "nat_limb" _ _ (by simp [JsonCodec.isCleanToken_natList])]
  have ht := JsonCodec.parseNatList_append (trimLimbs raw) []; rw [List.append_nil] at ht
  have hbind := @JsonCodec.optionBind_eq
  have hr := JsonCodec.parseNatList_append raw ((natListTokens (trimLimbs raw)).map String.toList); rw [← List.map_append] at hr
  refine hbind rfl (hbind hr ?_); dsimp only; rw [ht]

theorem decodeRow_encodeCase_natCmp (a b : List Nat) :
    decodeRow (encodeCase (.natCmp a b)) =
      some (.natCmp (caseVerdict (.natCmp a b)) (cmpLimbs (trimLimbs a) (trimLimbs b)) a b) := by
  unfold encodeCase decodeRow decodeRowChars
  have ho : JsonCodec.isCleanToken (orderingToken (cmpLimbs (trimLimbs a) (trimLimbs b))) = true := by
    cases cmpLimbs (trimLimbs a) (trimLimbs b) <;> decide
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "nat_cmp" _ _ (by simp [ho, JsonCodec.isCleanToken_natList])]
  have hb := JsonCodec.parseNatList_append b []; rw [List.append_nil] at hb
  have hbind := @JsonCodec.optionBind_eq
  have ha := JsonCodec.parseNatList_append a ((natListTokens b).map String.toList); rw [← List.map_append] at ha
  refine hbind rfl (hbind (parseOrderingChars_orderingToken _) (hbind ha ?_)); dsimp only; rw [hb]

theorem decodeRow_encodeCase_natAdd (a b : List Nat) :
    decodeRow (encodeCase (.natAdd a b)) = some (.natAdd (caseVerdict (.natAdd a b)) a b (addLimbs limbBase a b)) := by
  unfold encodeCase decodeRow decodeRowChars
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "nat_add" _ _ (by simp [JsonCodec.isCleanToken_natList])]
  have hs := JsonCodec.parseNatList_append (addLimbs limbBase a b) []; rw [List.append_nil] at hs
  have hbind := @JsonCodec.optionBind_eq
  have ha := JsonCodec.parseNatList_append a ((natListTokens b ++ natListTokens (addLimbs limbBase a b)).map String.toList); rw [← List.map_append, ← List.append_assoc] at ha
  have hb := JsonCodec.parseNatList_append b ((natListTokens (addLimbs limbBase a b)).map String.toList); rw [← List.map_append] at hb
  refine hbind rfl (hbind ha (hbind hb ?_)); dsimp only; rw [hs]

theorem decodeRow_encodeCase_natDec (digits : List Nat) :
    decodeRow (encodeCase (.natDec digits)) = some (.natDec (caseVerdict (.natDec digits)) digits) := by
  unfold encodeCase decodeRow decodeRowChars
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "nat_dec" _ _ (JsonCodec.isCleanToken_natList digits)]
  have hd := JsonCodec.parseNatList_append digits []; rw [List.append_nil] at hd
  rw [show ("nat_dec").toList = ['n', 'a', 't', '_', 'd', 'e', 'c'] from rfl, JsonCodec.some_bind]; dsimp only; rw [hd]; rfl

theorem decodeRow_encodeCase_arena (ec sc : Nat) (ops : List ArenaOp) :
    decodeRow (encodeCase (.arena ec sc ops)) =
      let (fa, outs) := evalArenaTrace (DualArena.empty ec sc) ops
      some (.arena (caseVerdict (.arena ec sc ops)) ec sc fa.exportNodes.length fa.sessionNodes.length outs ops) := by
  have hfl := JsonCodec.isCleanToken_flagTokens (evalArenaTrace (DualArena.empty ec sc) ops).2
  have hops_clean : (ops.flatMap arenaOpTokens).all JsonCodec.isCleanToken = true := by simp [List.all_flatMap, isCleanToken_arenaOp]
  unfold encodeCase decodeRow decodeRowChars; dsimp only
  rw [JsonCodec.decodeBoolRowChars_jsonBoolRow "arena" _ _ (by simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, JsonCodec.isCleanToken_toString, hfl, hops_clean])]
  have hflags := JsonCodec.parseFlags_append (evalArenaTrace (DualArena.empty ec sc) ops).2 ((ops.flatMap arenaOpTokens).map String.toList); rw [evalArenaTrace_outcomes_length, ← List.map_map, ← List.map_append] at hflags
  have hops := parseArenaOps_append ops []; rw [List.append_nil] at hops
  have hbind := @JsonCodec.optionBind_eq
  refine hbind rfl (hbind (JsonCodec.parseNatChars_toString ec) (hbind (JsonCodec.parseNatChars_toString sc) (hbind (JsonCodec.parseNatChars_toString _) (hbind (JsonCodec.parseNatChars_toString _) (hbind (JsonCodec.parseNatChars_toString ops.length) (hbind hflags ?_)))))); dsimp only; rw [hops]

theorem encodeCase_sound (c : VectorCase) :
    ∃ d : DecodedRow, decodeRow (encodeCase c) = some d ∧ d.verdict = caseVerdict c ∧ d.MatchesCase c ∧ d.Sound := by
  cases c with
  | dag maxIds recs =>
    have hdec := decodeRow_encodeCase_dag maxIds recs
    cases hrun : runExport (ExportState.init maxIds) recs with
    | none =>
      rw [hrun] at hdec
      exact ⟨.dag false maxIds 0 0 0 recs, hdec, by simp [DecodedRow.verdict, caseVerdict, hrun], ⟨rfl, rfl⟩,
        by simp [DecodedRow.Sound, hrun]⟩
    | some st =>
      rw [hrun] at hdec
      have hdag := (runExport_preserves_invariants (ExportState.init maxIds) st recs
        (Nat.le_refl 1) (Nat.le_refl 1) (Nat.zero_le maxIds) hrun).2.2.2.2
      refine ⟨.dag true maxIds (st.namesLen - 1) (st.levelsLen - 1) st.exprsLen recs, hdec,
        by simp [DecodedRow.verdict, caseVerdict, hrun], ⟨rfl, rfl⟩, ?_⟩
      dsimp only [DecodedRow.Sound]; rw [hrun]; exact ⟨rfl, rfl, rfl, rfl, rfl, hdag⟩
  | natLimb raw =>
    exact ⟨.natLimb (caseVerdict (.natLimb raw)) raw (trimLimbs raw), decodeRow_encodeCase_natLimb raw, rfl, rfl,
      ⟨rfl, rfl, evalLimbs_trimLimbs limbBase raw, trimLimbs_no_trailing_zero raw, natLimb_verdict_sound raw⟩⟩
  | natCmp a b =>
    refine ⟨.natCmp (caseVerdict (.natCmp a b)) (cmpLimbs (trimLimbs a) (trimLimbs b)) a b,
      decodeRow_encodeCase_natCmp a b, rfl, ⟨rfl, rfl⟩, rfl, rfl, fun ha hb => ?_⟩
    have hv := natCmp_verdict_true a b ha hb
    exact ⟨hv, by simpa [caseVerdict] using hv⟩
  | natAdd a b =>
    have hadd := addLimbs_sound limbBase a b limbBase_ge_two
    exact ⟨.natAdd (caseVerdict (.natAdd a b)) a b (addLimbs limbBase a b), decodeRow_encodeCase_natAdd a b,
      rfl, ⟨rfl, rfl⟩, ⟨natAdd_verdict_true a b, rfl, hadd.2, hadd.1⟩⟩
  | natDec digits =>
    refine ⟨.natDec (caseVerdict (.natDec digits)) digits, decodeRow_encodeCase_natDec digits, rfl, rfl, rfl, fun hv => ?_⟩
    have hne := isCanonicalDecimal_nonempty digits hv
    exact ⟨hne.1, hne.2, evalDecimal_eq_evalLimbs_reverse digits⟩
  | arena ec sc ops =>
    have hwf := evalArenaTrace_sound (DualArena.empty ec sc) ops (DualArena.empty_wf ec sc)
    have h1 := hwf.1.1; have h2 := hwf.1.2.1; rw [hwf.2.1] at h1; rw [hwf.2.2.1] at h2
    exact ⟨.arena (caseVerdict (.arena ec sc ops)) ec sc
      (evalArenaTrace (DualArena.empty ec sc) ops).1.exportNodes.length
      (evalArenaTrace (DualArena.empty ec sc) ops).1.sessionNodes.length
      (evalArenaTrace (DualArena.empty ec sc) ops).2 ops,
      decodeRow_encodeCase_arena ec sc ops, rfl, ⟨rfl, rfl, rfl⟩,
      ⟨arena_verdict_true ec sc ops, rfl, rfl, rfl, h1, h2, hwf.1⟩⟩

end Proofseam.KCheck.Arena
