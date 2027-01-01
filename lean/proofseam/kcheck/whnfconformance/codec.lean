import proofseam.kcheck.whnfconformance.cases

namespace Proofseam.KCheck.WhnfConformance
def levelTokens : Level → List String
  | .zero => ["zero"]
  | .param i => ["param", toString i]
  | .succ a => "succ" :: levelTokens a
  | .max a b => "max" :: levelTokens a ++ levelTokens b
  | .imax a b => "imax" :: levelTokens a ++ levelTokens b

def exprTokens : Expr → List String
  | .bvar i => ["b", toString i]
  | .fvar i => ["f", toString i]
  | .sort l => "sort" :: levelTokens l
  | .app a b => "app" :: exprTokens a ++ exprTokens b
  | .lam a b => "lam" :: exprTokens a ++ exprTokens b
  | .forallE a b => "pi" :: exprTokens a ++ exprTokens b
  | .letE a b c => "let" :: exprTokens a ++ exprTokens b ++ exprTokens c
  | .mdata a => "meta" :: exprTokens a

def hintTokens : ReducibilityHint → List String
  | .irreducible => ["irred"]
  | .regular h => ["reg", toString h]
  | .abbrevHint => ["abbrev"]

def bindingTokens (b : DeltaBinding) : List String :=
  toString b.id :: hintTokens b.hint ++ exprTokens b.value

def tableTokens (t : DeltaTable) : List String :=
  hintTokens t.threshold ++ (toString t.bindings.length :: t.bindings.flatMap bindingTokens)

abbrev quoteChars := JsonCodec.quoteChars

abbrev jsonQuote := JsonCodec.jsonQuote

abbrev jsonRow := JsonCodec.jsonTaggedRow

structure RowRecord where
  domain : String
  verdict : String
  tag : String
  tokens : List String
deriving DecidableEq, Repr

def RowRecord.render (r : RowRecord) : String :=
  jsonRow r.domain r.verdict r.tag r.tokens

def whnfRecord (c : WhnfCase) : RowRecord :=
  match evalWhnf c with
  | .reduced r =>
    { domain := "whnf"
      verdict := "ok"
      tag := c.tag
      tokens := tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr ++ exprTokens r) }
  | .exhausted =>
    { domain := "whnf"
      verdict := "exhausted"
      tag := c.tag
      tokens := tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr) }

def defEqRecord (c : DefEqCase) : RowRecord :=
  { domain := "defeq"
    verdict := if evalDefEq c then "true" else "false"
    tag := c.tag
    tokens := tableTokens c.table ++ (toString c.fuel :: exprTokens c.lhs ++ exprTokens c.rhs) }

def hintRecord (c : HintOrderCase) : RowRecord :=
  { domain := "hint"
    verdict := if evalHintBeats c then "true" else "false"
    tag := c.tag
    tokens := hintTokens c.lhs ++ hintTokens c.rhs }

def exhaustRecord (c : ExhaustCase) : RowRecord :=
  match evalExhaust c with
  | .boundary r =>
    { domain := "exhaust"
      verdict := "boundary"
      tag := c.tag
      tokens := tableTokens c.table ++
        (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr ++ exprTokens r) }
  | .invalid =>
    { domain := "exhaust"
      verdict := "invalid"
      tag := c.tag
      tokens := tableTokens c.table ++
        (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr) }

def whnfRow (c : WhnfCase) : String :=
  (whnfRecord c).render

def defEqRow (c : DefEqCase) : String :=
  (defEqRecord c).render

def hintRow (c : HintOrderCase) : String :=
  (hintRecord c).render

def exhaustRow (c : ExhaustCase) : String :=
  (exhaustRecord c).render

def vectorRecords (seed : Nat) : List RowRecord :=
  (whnfCases seed).map whnfRecord ++
    (defEqCases seed).map defEqRecord ++
    (hintCases seed).map hintRecord ++
    (exhaustCases seed).map exhaustRecord

def vectors (seed : Nat) : List String :=
  (vectorRecords seed).map RowRecord.render

theorem vectors_eq_rows (seed : Nat) :
    vectors seed =
      (whnfCases seed).map whnfRow ++
        (defEqCases seed).map defEqRow ++
        (hintCases seed).map hintRow ++
        (exhaustCases seed).map exhaustRow := by
  simp only [vectors, vectorRecords, List.map_append, List.map_map]
  rfl

theorem vectors_length (seed : Nat) :
    (vectors seed).length =
      (whnfCases seed).length + (defEqCases seed).length +
        (hintCases seed).length + (exhaustCases seed).length := by
  rw [vectors_eq_rows]
  simp [Nat.add_assoc]

theorem whnfRecord_domain (c : WhnfCase) : (whnfRecord c).domain = "whnf" := by
  unfold whnfRecord
  cases evalWhnf c <;> rfl

theorem whnfRecord_ok_iff (c : WhnfCase) :
    (whnfRecord c).verdict = "ok" ↔ ∃ r, whnfFuel c.table.toEnv c.fuel c.expr = some r := by
  unfold whnfRecord evalWhnf
  cases whnfFuel c.table.toEnv c.fuel c.expr with
  | none => simp
  | some r => simp

theorem whnfRecord_exhausted_iff (c : WhnfCase) :
    (whnfRecord c).verdict = "exhausted" ↔ whnfFuel c.table.toEnv c.fuel c.expr = none := by
  unfold whnfRecord evalWhnf
  cases whnfFuel c.table.toEnv c.fuel c.expr with
  | none => simp
  | some r => simp

theorem whnfRecord_ok_sound (c : WhnfCase) (h : (whnfRecord c).verdict = "ok") :
    ∃ r,
      whnfFuel c.table.toEnv c.fuel c.expr = some r ∧
      Convertible c.table.toEnv c.expr r ∧
      IsWhnf c.table.toEnv r ∧
      whnfRecord c =
        { domain := "whnf"
          verdict := "ok"
          tag := c.tag
          tokens := tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr ++ exprTokens r) } ∧
      whnfRow c = jsonRow "whnf" "ok" c.tag
        (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr ++ exprTokens r)) := by
  obtain ⟨r, hr⟩ := (whnfRecord_ok_iff c).mp h
  refine ⟨r, hr, whnfFuel_sound _ _ _ _ hr, whnfFuel_isWhnf _ _ _ _ hr, ?_, ?_⟩
  · simp [whnfRecord, evalWhnf, hr]
  · simp [whnfRow, RowRecord.render, whnfRecord, evalWhnf, hr]

theorem whnfRow_of_reduced (c : WhnfCase) (r : Expr)
    (hr : whnfFuel c.table.toEnv c.fuel c.expr = some r) :
    whnfRow c = jsonRow "whnf" "ok" c.tag
      (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr ++ exprTokens r)) ∧
    Convertible c.table.toEnv c.expr r ∧
    IsWhnf c.table.toEnv r := by
  refine ⟨?_, whnfFuel_sound _ _ _ _ hr, whnfFuel_isWhnf _ _ _ _ hr⟩
  simp [whnfRow, RowRecord.render, whnfRecord, evalWhnf, hr]

theorem whnfRow_exhausted_iff (c : WhnfCase) :
    whnfRow c = jsonRow "whnf" "exhausted" c.tag
      (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr)) ↔
      whnfFuel c.table.toEnv c.fuel c.expr = none := by
  unfold whnfRow RowRecord.render whnfRecord evalWhnf
  cases h : whnfFuel c.table.toEnv c.fuel c.expr with
  | none =>
    simp
  | some r =>
    simp only [reduceCtorEq, iff_false]
    exact JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "whnf" "ok" "exhausted" c.tag c.tag _ _ (by decide +kernel)

theorem whnfRow_ok_sound (c : WhnfCase) (toks : List String)
    (h : whnfRow c = jsonRow "whnf" "ok" c.tag toks) :
    ∃ r,
      whnfFuel c.table.toEnv c.fuel c.expr = some r ∧
      Convertible c.table.toEnv c.expr r ∧
      IsWhnf c.table.toEnv r ∧
      String.intercalate " " toks =
        String.intercalate " "
          (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr ++ exprTokens r)) := by
  unfold whnfRow RowRecord.render whnfRecord evalWhnf at h
  cases hr : whnfFuel c.table.toEnv c.fuel c.expr with
  | none =>
    simp only [hr] at h
    exact absurd h (JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "whnf" "exhausted" "ok" c.tag c.tag _ _ (by decide +kernel))
  | some r =>
    simp only [hr] at h
    exact ⟨r, rfl, whnfFuel_sound _ _ _ _ hr, whnfFuel_isWhnf _ _ _ _ hr,
      (JsonCodec.jsonTaggedRow_payload_inj h).symm⟩

theorem defEqRecord_domain (c : DefEqCase) : (defEqRecord c).domain = "defeq" := rfl

theorem defEqRecord_true_iff (c : DefEqCase) :
    (defEqRecord c).verdict = "true" ↔ isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = true := by
  unfold defEqRecord evalDefEq
  cases isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs <;> simp

theorem defEqRecord_false_iff (c : DefEqCase) :
    (defEqRecord c).verdict = "false" ↔ isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = false := by
  unfold defEqRecord evalDefEq
  cases isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs <;> simp

theorem defEqRow_true_iff (c : DefEqCase) :
    defEqRow c = jsonRow "defeq" "true" c.tag
      (tableTokens c.table ++ (toString c.fuel :: exprTokens c.lhs ++ exprTokens c.rhs)) ↔
      isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = true := by
  unfold defEqRow RowRecord.render defEqRecord evalDefEq
  cases h : isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs with
  | true =>
    simp
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    exact JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "defeq" "false" "true" c.tag c.tag _ _ (by decide +kernel)

theorem defEqRow_false_iff (c : DefEqCase) :
    defEqRow c = jsonRow "defeq" "false" c.tag
      (tableTokens c.table ++ (toString c.fuel :: exprTokens c.lhs ++ exprTokens c.rhs)) ↔
      isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = false := by
  unfold defEqRow RowRecord.render defEqRecord evalDefEq
  cases h : isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs with
  | false =>
    simp
  | true =>
    simp only [Bool.true_eq_false, iff_false]
    exact JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "defeq" "true" "false" c.tag c.tag _ _ (by decide +kernel)

theorem defEqRecord_true_sound (c : DefEqCase) (h : (defEqRecord c).verdict = "true") :
    isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = true ∧
      Convertible c.table.toEnv c.lhs c.rhs := by
  have ht := (defEqRecord_true_iff c).mp h
  exact ⟨ht, isDefEqFuel_sound _ _ _ _ ht⟩

theorem defEqRow_true_sound (c : DefEqCase)
    (h : defEqRow c = jsonRow "defeq" "true" c.tag
      (tableTokens c.table ++ (toString c.fuel :: exprTokens c.lhs ++ exprTokens c.rhs))) :
    isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = true ∧
      Convertible c.table.toEnv c.lhs c.rhs := by
  have ht := (defEqRow_true_iff c).mp h
  exact ⟨ht, isDefEqFuel_sound _ _ _ _ ht⟩

theorem hintRecord_domain (c : HintOrderCase) : (hintRecord c).domain = "hint" := rfl

theorem hintRecord_true_iff (c : HintOrderCase) :
    (hintRecord c).verdict = "true" ↔ c.lhs.gt c.rhs = true := by
  unfold hintRecord evalHintBeats
  cases c.lhs.gt c.rhs <;> simp

theorem hintRecord_false_iff (c : HintOrderCase) :
    (hintRecord c).verdict = "false" ↔ c.lhs.gt c.rhs = false := by
  unfold hintRecord evalHintBeats
  cases c.lhs.gt c.rhs <;> simp

theorem hintRow_true_iff (c : HintOrderCase) :
    hintRow c = jsonRow "hint" "true" c.tag (hintTokens c.lhs ++ hintTokens c.rhs) ↔
      c.lhs.gt c.rhs = true := by
  unfold hintRow RowRecord.render hintRecord evalHintBeats
  cases h : c.lhs.gt c.rhs with
  | true =>
    simp
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    exact JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "hint" "false" "true" c.tag c.tag _ _ (by decide +kernel)

theorem hintRow_false_iff (c : HintOrderCase) :
    hintRow c = jsonRow "hint" "false" c.tag (hintTokens c.lhs ++ hintTokens c.rhs) ↔
      c.lhs.gt c.rhs = false := by
  unfold hintRow RowRecord.render hintRecord evalHintBeats
  cases h : c.lhs.gt c.rhs with
  | false =>
    simp
  | true =>
    simp only [Bool.true_eq_false, iff_false]
    exact JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "hint" "true" "false" c.tag c.tag _ _ (by decide +kernel)

theorem hintRow_true_asymm (c : HintOrderCase)
    (h : hintRow c = jsonRow "hint" "true" c.tag (hintTokens c.lhs ++ hintTokens c.rhs)) :
    hintRow { tag := c.tag, lhs := c.rhs, rhs := c.lhs } =
      jsonRow "hint" "false" c.tag (hintTokens c.rhs ++ hintTokens c.lhs) :=
  (hintRow_false_iff { tag := c.tag, lhs := c.rhs, rhs := c.lhs }).mpr
    (ReducibilityHint.gt_asymm c.lhs c.rhs ((hintRow_true_iff c).mp h))

theorem exhaustRecord_domain (c : ExhaustCase) : (exhaustRecord c).domain = "exhaust" := by
  unfold exhaustRecord
  cases evalExhaust c <;> rfl

theorem exhaustRecord_boundary_iff (c : ExhaustCase) :
    (exhaustRecord c).verdict = "boundary" ↔
      whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
        ∃ r, whnfFuel c.table.toEnv c.highFuel c.expr = some r := by
  unfold exhaustRecord evalExhaust
  cases whnfFuel c.table.toEnv c.lowFuel c.expr with
  | some _ => simp
  | none =>
    cases whnfFuel c.table.toEnv c.highFuel c.expr with
    | none => simp
    | some r => simp

theorem exhaustRecord_invalid_iff (c : ExhaustCase) :
    (exhaustRecord c).verdict = "invalid" ↔
      (∃ r, whnfFuel c.table.toEnv c.lowFuel c.expr = some r) ∨
        whnfFuel c.table.toEnv c.highFuel c.expr = none := by
  unfold exhaustRecord evalExhaust
  cases whnfFuel c.table.toEnv c.lowFuel c.expr with
  | some r => simp
  | none =>
    cases whnfFuel c.table.toEnv c.highFuel c.expr with
    | none => simp
    | some r => simp

theorem exhaustRecord_boundary_sound (c : ExhaustCase) (h : (exhaustRecord c).verdict = "boundary") :
    whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
      ∃ r,
        whnfFuel c.table.toEnv c.highFuel c.expr = some r ∧
        Convertible c.table.toEnv c.expr r ∧
        IsWhnf c.table.toEnv r ∧
        exhaustRecord c =
          { domain := "exhaust"
            verdict := "boundary"
            tag := c.tag
            tokens := tableTokens c.table ++
              (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr ++ exprTokens r) } ∧
        exhaustRow c = jsonRow "exhaust" "boundary" c.tag
          (tableTokens c.table ++
            (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr ++ exprTokens r)) := by
  obtain ⟨hlo, r, hhi⟩ := (exhaustRecord_boundary_iff c).mp h
  refine ⟨hlo, r, hhi, whnfFuel_sound _ _ _ _ hhi, whnfFuel_isWhnf _ _ _ _ hhi, ?_, ?_⟩
  · simp [exhaustRecord, evalExhaust, hlo, hhi]
  · simp [exhaustRow, RowRecord.render, exhaustRecord, evalExhaust, hlo, hhi]

end Proofseam.KCheck.WhnfConformance
