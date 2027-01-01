import proofseam.kcheck.whnfconformance.codec

namespace Proofseam.KCheck.WhnfConformance
theorem exhaustRow_of_boundary (c : ExhaustCase) (r : Expr)
    (hlo : whnfFuel c.table.toEnv c.lowFuel c.expr = none)
    (hhi : whnfFuel c.table.toEnv c.highFuel c.expr = some r) :
    exhaustRow c = jsonRow "exhaust" "boundary" c.tag
      (tableTokens c.table ++
        (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr ++ exprTokens r)) ∧
    Convertible c.table.toEnv c.expr r ∧
    IsWhnf c.table.toEnv r := by
  refine ⟨?_, whnfFuel_sound _ _ _ _ hhi, whnfFuel_isWhnf _ _ _ _ hhi⟩
  simp [exhaustRow, RowRecord.render, exhaustRecord, evalExhaust, hlo, hhi]

theorem exhaustRow_invalid_iff (c : ExhaustCase) :
    exhaustRow c = jsonRow "exhaust" "invalid" c.tag
      (tableTokens c.table ++ (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr)) ↔
      (∃ r, whnfFuel c.table.toEnv c.lowFuel c.expr = some r) ∨
        whnfFuel c.table.toEnv c.highFuel c.expr = none := by
  unfold exhaustRow RowRecord.render exhaustRecord evalExhaust
  cases hlo : whnfFuel c.table.toEnv c.lowFuel c.expr with
  | some r =>
    simp
  | none =>
    cases hhi : whnfFuel c.table.toEnv c.highFuel c.expr with
    | none =>
      simp
    | some r =>
      simp only [reduceCtorEq, exists_false, or_self, iff_false]
      exact JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "exhaust" "boundary" "invalid" c.tag c.tag _ _ (by decide +kernel)

theorem exhaustRow_invalid_of_low_ok (c : ExhaustCase) (r : Expr)
    (hlo : whnfFuel c.table.toEnv c.lowFuel c.expr = some r) :
    exhaustRow c = jsonRow "exhaust" "invalid" c.tag
      (tableTokens c.table ++ (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr)) :=
  (exhaustRow_invalid_iff c).mpr (Or.inl ⟨r, hlo⟩)

theorem exhaustRow_boundary_sound (c : ExhaustCase) (toks : List String)
    (h : exhaustRow c = jsonRow "exhaust" "boundary" c.tag toks) :
    whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
      ∃ r,
        whnfFuel c.table.toEnv c.highFuel c.expr = some r ∧
        Convertible c.table.toEnv c.expr r ∧
        IsWhnf c.table.toEnv r ∧
        String.intercalate " " toks =
          String.intercalate " "
            (tableTokens c.table ++
              (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr ++ exprTokens r)) := by
  unfold exhaustRow RowRecord.render exhaustRecord evalExhaust at h
  cases hlo : whnfFuel c.table.toEnv c.lowFuel c.expr with
  | some _ =>
    simp only [hlo] at h
    exact absurd h (JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "exhaust" "invalid" "boundary" c.tag c.tag _ _ (by decide +kernel))
  | none =>
    cases hhi : whnfFuel c.table.toEnv c.highFuel c.expr with
    | none =>
      simp only [hlo, hhi] at h
      exact absurd h (JsonCodec.jsonTaggedRow_ne_of_verdict_prefix "exhaust" "invalid" "boundary" c.tag c.tag _ _ (by decide +kernel))
    | some r =>
      simp only [hlo, hhi] at h
      exact ⟨rfl, r, rfl, whnfFuel_sound _ _ _ _ hhi, whnfFuel_isWhnf _ _ _ _ hhi,
        (JsonCodec.jsonTaggedRow_payload_inj h).symm⟩

theorem vectors_sound (seed : Nat) (row : String) (h : row ∈ vectors seed) :
    (∃ c ∈ whnfCases seed,
      (∃ r, whnfFuel c.table.toEnv c.fuel c.expr = some r ∧
        Convertible c.table.toEnv c.expr r ∧
        IsWhnf c.table.toEnv r ∧
        row = jsonRow "whnf" "ok" c.tag
          (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr ++ exprTokens r))) ∨
      (whnfFuel c.table.toEnv c.fuel c.expr = none ∧
        row = jsonRow "whnf" "exhausted" c.tag
          (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr)))) ∨
    (∃ c ∈ defEqCases seed,
      (isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = true ∧
        Convertible c.table.toEnv c.lhs c.rhs ∧
        row = jsonRow "defeq" "true" c.tag
          (tableTokens c.table ++ (toString c.fuel :: exprTokens c.lhs ++ exprTokens c.rhs))) ∨
      (isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs = false ∧
        row = jsonRow "defeq" "false" c.tag
          (tableTokens c.table ++ (toString c.fuel :: exprTokens c.lhs ++ exprTokens c.rhs)))) ∨
    (∃ c ∈ hintCases seed,
      (c.lhs.gt c.rhs = true ∧
        row = jsonRow "hint" "true" c.tag (hintTokens c.lhs ++ hintTokens c.rhs)) ∨
      (c.lhs.gt c.rhs = false ∧
        row = jsonRow "hint" "false" c.tag (hintTokens c.lhs ++ hintTokens c.rhs))) ∨
    (∃ c ∈ exhaustCases seed,
      (whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
        ∃ r, whnfFuel c.table.toEnv c.highFuel c.expr = some r ∧
          Convertible c.table.toEnv c.expr r ∧
          IsWhnf c.table.toEnv r ∧
          row = jsonRow "exhaust" "boundary" c.tag
            (tableTokens c.table ++
              (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr ++ exprTokens r))) ∨
      (((∃ r, whnfFuel c.table.toEnv c.lowFuel c.expr = some r) ∨
          whnfFuel c.table.toEnv c.highFuel c.expr = none) ∧
        row = jsonRow "exhaust" "invalid" c.tag
          (tableTokens c.table ++
            (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr)))) := by
  rw [vectors_eq_rows] at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with (((⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩)
  · left
    refine ⟨c, hc, ?_⟩
    cases hr : whnfFuel c.table.toEnv c.fuel c.expr with
    | some r =>
      obtain ⟨hrow, hconv, hwhnf⟩ := whnfRow_of_reduced c r hr
      exact Or.inl ⟨r, rfl, hconv, hwhnf, hrow⟩
    | none =>
      exact Or.inr ⟨rfl, (whnfRow_exhausted_iff c).mpr hr⟩
  · right; left
    refine ⟨c, hc, ?_⟩
    cases hd : isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs with
    | true =>
      exact Or.inl ⟨rfl, isDefEqFuel_sound _ _ _ _ hd, (defEqRow_true_iff c).mpr hd⟩
    | false =>
      exact Or.inr ⟨rfl, (defEqRow_false_iff c).mpr hd⟩
  · right; right; left
    refine ⟨c, hc, ?_⟩
    cases hh : c.lhs.gt c.rhs with
    | true =>
      exact Or.inl ⟨rfl, (hintRow_true_iff c).mpr hh⟩
    | false =>
      exact Or.inr ⟨rfl, (hintRow_false_iff c).mpr hh⟩
  · right; right; right
    refine ⟨c, hc, ?_⟩
    cases hlo : whnfFuel c.table.toEnv c.lowFuel c.expr with
    | some r =>
      exact Or.inr ⟨Or.inl ⟨r, rfl⟩, exhaustRow_invalid_of_low_ok c r hlo⟩
    | none =>
      cases hhi : whnfFuel c.table.toEnv c.highFuel c.expr with
      | none =>
        exact Or.inr ⟨Or.inr rfl, (exhaustRow_invalid_iff c).mpr (Or.inr hhi)⟩
      | some r =>
        obtain ⟨hrow, hconv, hwhnf⟩ := exhaustRow_of_boundary c r hlo hhi
        exact Or.inl ⟨rfl, r, rfl, hconv, hwhnf, hrow⟩

theorem emitted_exhaust_all_boundary :
    ((exhaustCases 174).map exhaustRecord).all (fun r => r.verdict == "boundary") = true := by
  have h : (exhaustCases 174).all evalExhaustBoundary = true := by decide
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  exact beq_iff_eq.mpr
    ((exhaustRecord_boundary_iff c).mpr ((evalExhaustBoundary_iff c).mp (List.all_eq_true.mp h c hc)))

theorem emitted_exhaust_174_sound (c : ExhaustCase) (hc : c ∈ exhaustCases 174) :
    whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
      ∃ r,
        whnfFuel c.table.toEnv c.highFuel c.expr = some r ∧
        Convertible c.table.toEnv c.expr r ∧
        IsWhnf c.table.toEnv r ∧
        exhaustRow c = jsonRow "exhaust" "boundary" c.tag
          (tableTokens c.table ++
            (toString c.lowFuel :: toString c.highFuel :: exprTokens c.expr ++ exprTokens r)) := by
  have hall := List.all_eq_true.mp emitted_exhaust_all_boundary
  have hmem : exhaustRecord c ∈ (exhaustCases 174).map exhaustRecord := List.mem_map_of_mem hc
  have hverd : (exhaustRecord c).verdict = "boundary" := beq_iff_eq.mp (hall (exhaustRecord c) hmem)
  obtain ⟨hlo, r, hhi, hconv, hwhnf, _, hrow⟩ := exhaustRecord_boundary_sound c hverd
  exact ⟨hlo, r, hhi, hconv, hwhnf, hrow⟩

theorem emitted_defEq_has_both_verdicts :
    ((defEqCases 174).map defEqRecord).any (fun r => r.verdict == "true") = true ∧
      ((defEqCases 174).map defEqRecord).any (fun r => r.verdict == "false") = true := by
  have htrue : (defEqCases 174).any evalDefEq = true := by decide
  have hfalse : (defEqCases 174).any (fun c => !evalDefEq c) = true := by decide
  constructor
  · obtain ⟨c, hc, ht⟩ := List.any_eq_true.mp htrue
    exact List.any_eq_true.mpr
      ⟨defEqRecord c, List.mem_map_of_mem hc, beq_iff_eq.mpr ((defEqRecord_true_iff c).mpr ht)⟩
  · obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp hfalse
    exact List.any_eq_true.mpr
      ⟨defEqRecord c, List.mem_map_of_mem hc,
        beq_iff_eq.mpr ((defEqRecord_false_iff c).mpr ((Bool.not_eq_true' _).mp hf))⟩

theorem emitted_hint_has_both_verdicts :
    ((hintCases 174).map hintRecord).any (fun r => r.verdict == "true") = true ∧
      ((hintCases 174).map hintRecord).any (fun r => r.verdict == "false") = true := by
  have htrue : (hintCases 174).any evalHintBeats = true := by decide
  have hfalse : (hintCases 174).any (fun c => !evalHintBeats c) = true := by decide
  constructor
  · obtain ⟨c, hc, ht⟩ := List.any_eq_true.mp htrue
    exact List.any_eq_true.mpr
      ⟨hintRecord c, List.mem_map_of_mem hc, beq_iff_eq.mpr ((hintRecord_true_iff c).mpr ht)⟩
  · obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp hfalse
    exact List.any_eq_true.mpr
      ⟨hintRecord c, List.mem_map_of_mem hc,
        beq_iff_eq.mpr ((hintRecord_false_iff c).mpr ((Bool.not_eq_true' _).mp hf))⟩

theorem emitted_whnf_has_reduced_and_exhausted :
    ((whnfCases 174).map whnfRecord).any (fun r => r.verdict == "ok") = true ∧
      ((whnfCases 174).map whnfRecord).any (fun r => r.verdict == "exhausted") = true := by
  have hok : (whnfCases 174).any (fun c => match evalWhnf c with | .reduced _ => true | .exhausted => false) = true := by
    decide
  have hexh : (whnfCases 174).any (fun c => match evalWhnf c with | .reduced _ => false | .exhausted => true) = true := by
    decide
  constructor
  · obtain ⟨c, hc, hred⟩ := List.any_eq_true.mp hok
    cases hr : evalWhnf c with
    | exhausted => simp [hr] at hred
    | reduced r =>
      exact List.any_eq_true.mpr
        ⟨whnfRecord c, List.mem_map_of_mem hc,
          beq_iff_eq.mpr ((whnfRecord_ok_iff c).mpr ⟨r, (evalWhnf_reduced_iff c r).mp hr⟩)⟩
  · obtain ⟨c, hc, hnone⟩ := List.any_eq_true.mp hexh
    cases hr : evalWhnf c with
    | reduced _ => simp [hr] at hnone
    | exhausted =>
      exact List.any_eq_true.mpr
        ⟨whnfRecord c, List.mem_map_of_mem hc,
          beq_iff_eq.mpr ((whnfRecord_exhausted_iff c).mpr ((evalWhnf_exhausted_iff c).mp hr))⟩

def redexCases (seed : Nat) : List WhnfCase :=
  let a := Expr.fvar 1
  let b := Expr.fvar 2
  let c := Expr.fvar 3
  let f := Expr.fvar 4
  let h2 := Expr.fvar 8
  let tId := mkTable .irreducible [{ id := 20, hint := .abbrevHint, value := idLam }]
  let fixed := [
    (emptyTable, .app (.lam ty0 (.app idLam (.bvar 0))) a),
    (emptyTable, .app (.lam ty0 (.app (.mdata idLam) (.bvar 0))) a),
    (tId, .app (.lam ty0 (.app idLam (.app (.fvar 20) (.bvar 0)))) a),
    (emptyTable, .app (.app (.app (.lam ty0 (.app (.lam ty0 h2) (.bvar 0))) a) b) c),
    (emptyTable, .app (.app (.lam ty0 (.app (.lam ty0 (.lam ty0 (.app (.app h2 (.bvar 1)) (.bvar 0)))) (.bvar 0))) a) b),
    (emptyTable, .app (.app (.lam ty1 (.lam ty0 (.app (.lam ty0 (.app (.bvar 2) (.bvar 0))) (.app (.bvar 1) (.bvar 0))))) f) a),
    (emptyTable, .app (.lam ty0 (.app (.lam ty0 (.lam ty0 (.app (.app h2 (.bvar 1)) (.bvar 2)))) (.bvar 0))) (.bvar 3))
  ]
  let seeded := (List.range 16).map fun n =>
    let s1 := step (seed + n * 17 + 1)
    let x := Expr.fvar (100 + n * 4 + s1 % 2)
    let y := Expr.fvar (102 + n * 4 + step s1 % 2)
    let f := Expr.fvar (200 + n)
    let h := Expr.fvar (300 + n)
    let inner := if s1 % 2 = 0 then h else .lam ty0 (.app (.app h (.bvar 0)) (.bvar 1))
    (emptyTable, .app (.app (.app (.lam ty0 (.app (.lam ty0 inner) (.app f (.bvar 0)))) x) y) (.app f x))
  (fixed ++ seeded).map fun (table, expr) => { tag := "redex", table, fuel := 12, expr }

def redexVectors (seed : Nat) : List String :=
  (redexCases seed).map whnfRow

def boundaryVectors (seed : Nat) : List String :=
  vectors seed ++ redexVectors seed

theorem redexVectors_sound (seed : Nat) (row : String) (h : row ∈ redexVectors seed) :
    ∃ c ∈ redexCases seed,
      (∃ r, whnfFuel c.table.toEnv c.fuel c.expr = some r ∧
        Convertible c.table.toEnv c.expr r ∧
        IsWhnf c.table.toEnv r ∧
        row = jsonRow "whnf" "ok" c.tag
          (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr ++ exprTokens r))) ∨
      (whnfFuel c.table.toEnv c.fuel c.expr = none ∧
        row = jsonRow "whnf" "exhausted" c.tag
          (tableTokens c.table ++ (toString c.fuel :: exprTokens c.expr))) := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  refine ⟨c, hc, ?_⟩
  cases hr : whnfFuel c.table.toEnv c.fuel c.expr with
  | some r =>
    obtain ⟨hrow, hconv, hwhnf⟩ := whnfRow_of_reduced c r hr
    exact Or.inl ⟨r, rfl, hconv, hwhnf, hrow⟩
  | none => exact Or.inr ⟨rfl, (whnfRow_exhausted_iff c).mpr hr⟩

end Proofseam.KCheck.WhnfConformance
