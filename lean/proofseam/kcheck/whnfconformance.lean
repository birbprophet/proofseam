import proofseam.kcheck.whnf

namespace Proofseam.KCheck.WhnfConformance

structure DeltaBinding where
  id : Nat
  hint : ReducibilityHint
  value : Expr
deriving DecidableEq, Repr

structure DeltaTable where
  threshold : ReducibilityHint
  bindings : List DeltaBinding
deriving DecidableEq, Repr

def lookupBinding (id : Nat) : List DeltaBinding → Option (ReducibilityHint × Expr)
  | [] => none
  | b :: bs => if b.id = id then some (b.hint, b.value) else lookupBinding id bs

def DeltaTable.toEnv (t : DeltaTable) : DeltaEnv where
  lookup id := lookupBinding id t.bindings
  threshold := t.threshold

def DeltaTable.unfold? (t : DeltaTable) (id : Nat) : Option Expr :=
  t.toEnv.unfold? id

inductive WhnfOutcome where
  | reduced (value : Expr)
  | exhausted
deriving DecidableEq, Repr

inductive ExhaustOutcome where
  | boundary (value : Expr)
  | invalid
deriving DecidableEq, Repr

structure WhnfCase where
  tag : String
  table : DeltaTable
  fuel : Nat
  expr : Expr
deriving DecidableEq, Repr

structure DefEqCase where
  tag : String
  table : DeltaTable
  fuel : Nat
  lhs : Expr
  rhs : Expr
deriving DecidableEq, Repr

structure HintOrderCase where
  tag : String
  lhs : ReducibilityHint
  rhs : ReducibilityHint
deriving DecidableEq, Repr

structure ExhaustCase where
  tag : String
  table : DeltaTable
  lowFuel : Nat
  highFuel : Nat
  expr : Expr
deriving DecidableEq, Repr

def evalWhnf (c : WhnfCase) : WhnfOutcome :=
  match whnfFuel c.table.toEnv c.fuel c.expr with
  | some r => .reduced r
  | none => .exhausted

def evalDefEq (c : DefEqCase) : Bool :=
  isDefEqFuel c.table.toEnv c.fuel c.lhs c.rhs

def evalHintBeats (c : HintOrderCase) : Bool :=
  c.lhs.gt c.rhs

def evalExhaust (c : ExhaustCase) : ExhaustOutcome :=
  match whnfFuel c.table.toEnv c.lowFuel c.expr, whnfFuel c.table.toEnv c.highFuel c.expr with
  | none, some r => .boundary r
  | _, _ => .invalid

def evalExhaustBoundary (c : ExhaustCase) : Bool :=
  match evalExhaust c with
  | .boundary _ => true
  | .invalid => false

theorem lookupBinding_nil (id : Nat) : lookupBinding id [] = none := rfl

theorem deltaTable_unfold_some_iff (t : DeltaTable) (id : Nat) (v : Expr) :
    t.unfold? id = some v ↔
      ∃ h, lookupBinding id t.bindings = some (h, v) ∧ h.gt t.threshold = true := by
  unfold DeltaTable.unfold? DeltaEnv.unfold? DeltaTable.toEnv
  simp only [Option.bind_eq_bind]
  cases hlk : lookupBinding id t.bindings with
  | none =>
    simp
  | some p =>
    rcases p with ⟨h, val⟩
    simp only [Option.bind_some]
    cases hgt : h.gt t.threshold with
    | false =>
      simp [hgt]
    | true =>
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro heq
        subst heq
        exact ⟨h, rfl, hgt⟩
      · rintro ⟨h', heq, _⟩
        cases heq
        rfl

theorem deltaTable_unfold_none_of_not_gt (t : DeltaTable) (id : Nat)
    (h : ReducibilityHint) (v : Expr)
    (hl : lookupBinding id t.bindings = some (h, v))
    (hng : h.gt t.threshold = false) :
    t.unfold? id = none := by
  unfold DeltaTable.unfold? DeltaEnv.unfold? DeltaTable.toEnv
  simp [hl, hng]

theorem evalWhnf_reduced_iff (c : WhnfCase) (r : Expr) :
    evalWhnf c = .reduced r ↔ whnfFuel c.table.toEnv c.fuel c.expr = some r := by
  unfold evalWhnf
  cases whnfFuel c.table.toEnv c.fuel c.expr <;> simp

theorem evalWhnf_exhausted_iff (c : WhnfCase) :
    evalWhnf c = .exhausted ↔ whnfFuel c.table.toEnv c.fuel c.expr = none := by
  unfold evalWhnf
  cases whnfFuel c.table.toEnv c.fuel c.expr <;> simp

theorem evalWhnf_sound (c : WhnfCase) (r : Expr) (h : evalWhnf c = .reduced r) :
    Convertible c.table.toEnv c.expr r ∧ IsWhnf c.table.toEnv r := by
  have hw := (evalWhnf_reduced_iff c r).mp h
  exact ⟨whnfFuel_sound _ _ _ _ hw, whnfFuel_isWhnf _ _ _ _ hw⟩

theorem evalWhnf_unique (c : WhnfCase) (r r' : Expr)
    (h : evalWhnf c = .reduced r)
    (hc : Convertible c.table.toEnv c.expr r')
    (hw : IsWhnf c.table.toEnv r') :
    r = r' := by
  have hs := evalWhnf_sound c r h
  exact (Convertible.trans (.symm hs.1) hc).whnf_unique hs.2 hw

theorem evalWhnf_fuel_zero (tag : String) (t : DeltaTable) (e : Expr) :
    evalWhnf { tag, table := t, fuel := 0, expr := e } = .exhausted := rfl

theorem evalWhnf_stripMData (tag : String) (t : DeltaTable) (n : Nat) (e : Expr) :
    evalWhnf { tag, table := t, fuel := n, expr := e.stripMData } =
      evalWhnf { tag, table := t, fuel := n, expr := e } := by
  unfold evalWhnf
  rw [whnfFuel_stripMData]

theorem evalWhnf_fixes_whnf (c : WhnfCase)
    (h : IsWhnf c.table.toEnv c.expr) (hfuel : spineLength c.expr < c.fuel) :
    evalWhnf c = .reduced c.expr :=
  (evalWhnf_reduced_iff c c.expr).mpr (whnfFuel_fixes_whnf _ _ _ h hfuel)

theorem evalDefEq_sound (c : DefEqCase) (h : evalDefEq c = true) :
    Convertible c.table.toEnv c.lhs c.rhs :=
  isDefEqFuel_sound _ _ _ _ h

theorem evalDefEq_refl (tag : String) (t : DeltaTable) (n : Nat) (e : Expr) :
    evalDefEq { tag, table := t, fuel := n + 1, lhs := e, rhs := e } = true :=
  isDefEqFuel_refl t.toEnv n e

theorem evalDefEq_symm (c : DefEqCase) :
    evalDefEq { c with lhs := c.rhs, rhs := c.lhs } = evalDefEq c :=
  isDefEqFuel_symm c.table.toEnv c.fuel c.rhs c.lhs

theorem evalDefEq_fuel_zero (tag : String) (t : DeltaTable) (a b : Expr) :
    evalDefEq { tag, table := t, fuel := 0, lhs := a, rhs := b } = false := rfl

theorem evalDefEq_stripMData_left (tag : String) (t : DeltaTable) (n : Nat) (a b : Expr) :
    evalDefEq { tag, table := t, fuel := n, lhs := a.stripMData, rhs := b } =
      evalDefEq { tag, table := t, fuel := n, lhs := a, rhs := b } := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [evalDefEq, isDefEqFuel, Expr.stripMData_idempotent, whnfFuel_stripMData]

theorem evalDefEq_whnf_eq (c : DefEqCase) (x y : Expr)
    (h : evalDefEq c = true)
    (hx : Convertible c.table.toEnv c.lhs x)
    (hy : Convertible c.table.toEnv c.rhs y)
    (hwx : IsWhnf c.table.toEnv x)
    (hwy : IsWhnf c.table.toEnv y) :
    x = y :=
  (Convertible.trans (.symm hx) (.trans (evalDefEq_sound c h) hy)).whnf_unique hwx hwy

theorem evalHintBeats_irrefl (tag : String) (h : ReducibilityHint) :
    evalHintBeats { tag, lhs := h, rhs := h } = false :=
  ReducibilityHint.gt_irrefl h

theorem evalHintBeats_asymm (tag : String) (a b : ReducibilityHint)
    (h : evalHintBeats { tag, lhs := a, rhs := b } = true) :
    evalHintBeats { tag, lhs := b, rhs := a } = false :=
  ReducibilityHint.gt_asymm a b h

theorem evalHintBeats_trans (tag : String) (a b c : ReducibilityHint)
    (hab : evalHintBeats { tag, lhs := a, rhs := b } = true)
    (hbc : evalHintBeats { tag, lhs := b, rhs := c } = true) :
    evalHintBeats { tag, lhs := a, rhs := c } = true :=
  ReducibilityHint.gt_trans a b c hab hbc

theorem evalExhaust_boundary_iff (c : ExhaustCase) (r : Expr) :
    evalExhaust c = .boundary r ↔
      whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
        whnfFuel c.table.toEnv c.highFuel c.expr = some r := by
  unfold evalExhaust
  cases hlo : whnfFuel c.table.toEnv c.lowFuel c.expr with
  | some _ => simp
  | none =>
    cases hhi : whnfFuel c.table.toEnv c.highFuel c.expr with
    | none => simp
    | some v => simp [eq_comm]

theorem evalExhaust_invalid_iff (c : ExhaustCase) :
    evalExhaust c = .invalid ↔
      (∃ r, whnfFuel c.table.toEnv c.lowFuel c.expr = some r) ∨
        whnfFuel c.table.toEnv c.highFuel c.expr = none := by
  unfold evalExhaust
  cases hlo : whnfFuel c.table.toEnv c.lowFuel c.expr with
  | some r => simp
  | none =>
    cases hhi : whnfFuel c.table.toEnv c.highFuel c.expr with
    | none => simp
    | some v => simp

theorem evalExhaustBoundary_iff (c : ExhaustCase) :
    evalExhaustBoundary c = true ↔
      whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
        ∃ r, whnfFuel c.table.toEnv c.highFuel c.expr = some r := by
  unfold evalExhaustBoundary evalExhaust
  cases hlo : whnfFuel c.table.toEnv c.lowFuel c.expr with
  | some _ => simp
  | none =>
    cases hhi : whnfFuel c.table.toEnv c.highFuel c.expr with
    | none => simp
    | some v => simp

theorem evalExhaustBoundary_sound (c : ExhaustCase) (h : evalExhaustBoundary c = true) :
    whnfFuel c.table.toEnv c.lowFuel c.expr = none ∧
      ∃ r, whnfFuel c.table.toEnv c.highFuel c.expr = some r ∧
        Convertible c.table.toEnv c.expr r ∧ IsWhnf c.table.toEnv r := by
  obtain ⟨hlo, r, hhi⟩ := (evalExhaustBoundary_iff c).mp h
  exact ⟨hlo, r, hhi, whnfFuel_sound _ _ _ _ hhi, whnfFuel_isWhnf _ _ _ _ hhi⟩

private def ty0 : Expr := .sort (.succ .zero)

private def ty1 : Expr := .forallE ty0 ty0

private def idLam : Expr := .lam ty0 (.bvar 0)

private def kLam : Expr := .lam ty0 (.lam ty0 (.bvar 1))

private def kiLam : Expr := .lam ty0 (.lam ty0 (.bvar 0))

private def appLam : Expr := .lam ty1 (.lam ty0 (.app (.bvar 1) (.bvar 0)))

private def twiceLam : Expr := .lam ty1 (.lam ty0 (.app (.bvar 1) (.app (.bvar 1) (.bvar 0))))

private def emptyTable : DeltaTable := { threshold := .irreducible, bindings := [] }

private def mkTable (threshold : ReducibilityHint) (bindings : List DeltaBinding) : DeltaTable :=
  { threshold, bindings }

private def wrapMData : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => .mdata (wrapMData n e)

private def betaChain (k : Nat) (base : Expr) : Expr :=
  match k with
  | 0 => base
  | n + 1 => .app idLam (betaChain n base)

private def deltaChainBindings (len : Nat) (startId : Nat) (hint : ReducibilityHint)
    (leaf : Expr) : List DeltaBinding :=
  match len with
  | 0 => []
  | n + 1 =>
    let next := if n = 0 then leaf else .fvar (startId + 1)
    { id := startId, hint, value := next } :: deltaChainBindings n (startId + 1) hint leaf

private def letChain (k : Nat) (seed : Expr) : Expr :=
  match k with
  | 0 => seed
  | n + 1 => .letE ty0 (letChain n seed) (.bvar 0)

private def spineApp (head arg : Expr) : Nat → Expr
  | 0 => head
  | n + 1 => .app (spineApp head arg n) arg

private def step (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

private def fixedWhnfCases : List WhnfCase :=
  let a := Expr.fvar 1
  let b := Expr.fvar 2
  let c := Expr.fvar 3
  let f := Expr.fvar 4
  let g := Expr.fvar 5
  let h2 := Expr.fvar 8
  let tIrred := mkTable .irreducible [
    { id := 20, hint := .abbrevHint, value := idLam },
    { id := 21, hint := .regular 3, value := kLam },
    { id := 22, hint := .regular 1, value := .fvar 20 },
    { id := 23, hint := .irreducible, value := a }
  ]
  let tReg1 := mkTable (.regular 1) [
    { id := 20, hint := .abbrevHint, value := idLam },
    { id := 21, hint := .regular 3, value := kLam },
    { id := 22, hint := .regular 1, value := a },
    { id := 23, hint := .regular 0, value := b }
  ]
  let tReg3 := mkTable (.regular 3) [
    { id := 20, hint := .abbrevHint, value := idLam },
    { id := 21, hint := .regular 3, value := kLam },
    { id := 22, hint := .regular 5, value := .fvar 21 }
  ]
  let tAbbrev := mkTable .abbrevHint [
    { id := 20, hint := .abbrevHint, value := a },
    { id := 21, hint := .regular 9, value := b }
  ]
  let tChain := mkTable .irreducible [
    { id := 30, hint := .regular 4, value := .fvar 31 },
    { id := 31, hint := .regular 3, value := .fvar 32 },
    { id := 32, hint := .regular 2, value := .letE ty0 a (.app idLam (.bvar 0)) }
  ]
  [
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app idLam a },
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app (.app kLam a) b },
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app (.app kiLam a) b },
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app (.app appLam f) a },
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app (.app twiceLam f) a },
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app (.app (.lam ty0 (.lam ty0 (.app (.app h2 (.bvar 1)) (.bvar 0)))) a) b },
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app (.lam ty0 (.lam ty0 (.bvar 1))) (.bvar 0) },
    { tag := "beta", table := emptyTable, fuel := 8, expr := .app (.app (.app (.lam ty0 idLam) a) f) b },
    { tag := "beta", table := emptyTable, fuel := 12, expr := .app (.app (.lam ty1 (.lam ty0 (.app (.bvar 1) (.bvar 0)))) idLam) a },
    { tag := "beta", table := emptyTable, fuel := 12, expr := .app (.app twiceLam idLam) a },
    { tag := "zeta", table := emptyTable, fuel := 8, expr := .letE ty0 a (.bvar 0) },
    { tag := "zeta", table := emptyTable, fuel := 8, expr := .letE ty0 a b },
    { tag := "zeta", table := emptyTable, fuel := 8, expr := .letE ty0 a (.letE ty0 (.app f (.bvar 0)) (.app g (.bvar 0))) },
    { tag := "zeta", table := emptyTable, fuel := 8, expr := .letE ty0 a (.letE ty0 b (.bvar 0)) },
    { tag := "zeta", table := emptyTable, fuel := 8, expr := .letE ty0 a (.letE ty0 b (.bvar 1)) },
    { tag := "zeta", table := emptyTable, fuel := 8, expr := .app (.letE ty1 idLam (.bvar 0)) a },
    { tag := "zeta", table := emptyTable, fuel := 8, expr := .letE ty0 a (.app (.app h2 (.bvar 0)) b) },
    { tag := "zeta", table := emptyTable, fuel := 10, expr := .letE ty0 (.letE ty0 a (.bvar 0)) (.app f (.bvar 0)) },
    { tag := "delta", table := tIrred, fuel := 8, expr := .fvar 20 },
    { tag := "delta", table := tIrred, fuel := 8, expr := .app (.fvar 20) a },
    { tag := "delta", table := tIrred, fuel := 8, expr := .app (.app (.fvar 21) a) b },
    { tag := "delta", table := tIrred, fuel := 8, expr := .app (.fvar 22) a },
    { tag := "delta", table := tIrred, fuel := 8, expr := .fvar 23 },
    { tag := "delta", table := tReg1, fuel := 8, expr := .app (.fvar 20) a },
    { tag := "delta", table := tReg1, fuel := 8, expr := .app (.app (.fvar 21) a) b },
    { tag := "delta", table := tReg1, fuel := 8, expr := .fvar 22 },
    { tag := "delta", table := tReg1, fuel := 8, expr := .fvar 23 },
    { tag := "delta", table := tReg3, fuel := 8, expr := .app (.fvar 20) a },
    { tag := "delta", table := tReg3, fuel := 8, expr := .fvar 21 },
    { tag := "delta", table := tReg3, fuel := 8, expr := .fvar 22 },
    { tag := "delta", table := tAbbrev, fuel := 8, expr := .fvar 20 },
    { tag := "delta", table := tAbbrev, fuel := 8, expr := .fvar 21 },
    { tag := "delta", table := tChain, fuel := 12, expr := .fvar 30 },
    { tag := "delta", table := tReg1, fuel := 8, expr := .app (.fvar 22) c },
    { tag := "mdata", table := emptyTable, fuel := 8, expr := .mdata a },
    { tag := "mdata", table := emptyTable, fuel := 8, expr := wrapMData 4 idLam },
    { tag := "mdata", table := emptyTable, fuel := 8, expr := .mdata (.app (.mdata idLam) a) },
    { tag := "mdata", table := emptyTable, fuel := 8, expr := .mdata (.letE ty0 a (.mdata (.bvar 0))) },
    { tag := "mdata", table := emptyTable, fuel := 8, expr := .letE ty0 a (.mdata (.letE ty0 b (.mdata (.bvar 0)))) },
    { tag := "mdata", table := tIrred, fuel := 8, expr := .mdata (.app (.mdata (.fvar 20)) (.mdata a)) },
    { tag := "mdata", table := emptyTable, fuel := 8, expr := .app f (.mdata a) },
    { tag := "mdata-spine", table := emptyTable, fuel := 8, expr := .app (.mdata f) (.mdata a) },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := a },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := .sort .zero },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := ty1 },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := .lam ty0 (.app idLam (.bvar 0)) },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := .forallE ty0 (.letE ty0 a (.bvar 0)) },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := .app f a },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := .app (.app h2 a) b },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := .app f (.app idLam a) },
    { tag := "neutral", table := emptyTable, fuel := 8, expr := .app f (.letE ty0 a (.bvar 0)) },
    { tag := "combined", table := tIrred, fuel := 12, expr := .mdata (.app (.letE ty1 (.fvar 22) (.mdata (.bvar 0))) (.letE ty0 a (.bvar 0))) },
    { tag := "combined", table := tChain, fuel := 12, expr := .app (.mdata (.letE ty1 idLam (.bvar 0))) (.fvar 30) },
    { tag := "combined", table := tIrred, fuel := 12, expr := .app (.app (.mdata (.fvar 21)) (.app idLam a)) (.letE ty0 b (.bvar 0)) },
    { tag := "exhaust", table := emptyTable, fuel := 0, expr := .app idLam a },
    { tag := "exhaust", table := emptyTable, fuel := 0, expr := .letE ty0 a (.bvar 0) },
    { tag := "exhaust", table := emptyTable, fuel := 0, expr := .mdata a },
    { tag := "exhaust", table := tIrred, fuel := 0, expr := .fvar 20 },
    { tag := "exhaust", table := tIrred, fuel := 2, expr := .app (.fvar 20) a },
    { tag := "exhaust", table := tChain, fuel := 3, expr := .fvar 30 }
  ]

private def seededWhnfCases (seed : Nat) : List WhnfCase :=
  (List.range 16).flatMap fun n =>
    let s1 := step (seed + n * 17 + 1)
    let s2 := step s1
    let x := Expr.fvar (100 + n * 4 + s1 % 2)
    let y := Expr.fvar (100 + n * 4 + 2 + s2 % 2)
    let f := Expr.fvar (200 + n)
    let h := Expr.fvar (300 + n)
    let thresh := n % 6
    let hi := thresh + 1 + s1 % 5
    let lo := thresh
    let dHi := 400 + n * 4
    let dLo := 401 + n * 4
    let dAb := 402 + n * 4
    let tbl := mkTable (.regular thresh) [
      { id := dHi, hint := .regular hi, value := idLam },
      { id := dLo, hint := .regular lo, value := x },
      { id := dAb, hint := .abbrevHint, value := .letE ty0 y (.app f (.bvar 0)) }
    ]
    let m := 1 + s2 % 3
    [
      { tag := "beta", table := emptyTable, fuel := 12, expr := .app (.app (if s1 % 2 = 0 then kLam else kiLam) (.app f x)) y },
      { tag := "zeta", table := emptyTable, fuel := 12, expr := .letE ty0 x (.letE ty0 (.app f (.bvar 0)) (.app (.app h (.bvar 1)) (.bvar 0))) },
      { tag := "delta", table := tbl, fuel := 12, expr := .app (.fvar dHi) (.app f x) },
      { tag := "delta", table := tbl, fuel := 12, expr := .fvar dLo },
      { tag := "mdata", table := tbl, fuel := 12, expr := wrapMData m (.fvar dAb) },
      { tag := "neutral", table := tbl, fuel := 12, expr := .app f (wrapMData m x) }
    ]

def whnfCases (seed : Nat) : List WhnfCase :=
  fixedWhnfCases ++ seededWhnfCases seed

private def fixedDefEqCases : List DefEqCase :=
  let a := Expr.fvar 1
  let b := Expr.fvar 2
  let f := Expr.fvar 4
  let g := Expr.fvar 5
  let tIrred := mkTable .irreducible [
    { id := 20, hint := .abbrevHint, value := idLam },
    { id := 21, hint := .regular 4, value := kLam },
    { id := 22, hint := .regular 2, value := a },
    { id := 23, hint := .irreducible, value := a }
  ]
  let tReg2 := mkTable (.regular 2) [
    { id := 20, hint := .abbrevHint, value := a },
    { id := 21, hint := .regular 4, value := .fvar 20 },
    { id := 22, hint := .regular 2, value := a },
    { id := 23, hint := .regular 1, value := a }
  ]
  [
    { tag := "refl", table := emptyTable, fuel := 8, lhs := a, rhs := a },
    { tag := "refl", table := emptyTable, fuel := 8, lhs := .sort .zero, rhs := .sort .zero },
    { tag := "refl", table := emptyTable, fuel := 8, lhs := idLam, rhs := idLam },
    { tag := "beta", table := emptyTable, fuel := 8, lhs := .app idLam a, rhs := a },
    { tag := "beta", table := emptyTable, fuel := 8, lhs := a, rhs := .app idLam a },
    { tag := "beta", table := emptyTable, fuel := 8, lhs := .app (.app kLam a) b, rhs := a },
    { tag := "beta", table := emptyTable, fuel := 8, lhs := .app (.app kiLam a) b, rhs := b },
    { tag := "beta", table := emptyTable, fuel := 8, lhs := .app (.app twiceLam f) a, rhs := .app f (.app f a) },
    { tag := "zeta", table := emptyTable, fuel := 8, lhs := .letE ty0 a (.bvar 0), rhs := a },
    { tag := "zeta", table := emptyTable, fuel := 8, lhs := .letE ty0 a (.app f (.bvar 0)), rhs := .app f a },
    { tag := "zeta", table := emptyTable, fuel := 8, lhs := .letE ty0 a (.letE ty0 (.app f (.bvar 0)) (.bvar 0)), rhs := .app f a },
    { tag := "beta-zeta", table := emptyTable, fuel := 10, lhs := .app (.lam ty0 (.app f (.bvar 0))) a, rhs := .letE ty0 a (.app f (.bvar 0)) },
    { tag := "delta", table := tIrred, fuel := 10, lhs := .app (.fvar 20) a, rhs := a },
    { tag := "delta", table := tIrred, fuel := 10, lhs := .app (.app (.fvar 21) a) b, rhs := a },
    { tag := "delta", table := tIrred, fuel := 10, lhs := .fvar 22, rhs := a },
    { tag := "delta", table := tIrred, fuel := 10, lhs := .fvar 23, rhs := a },
    { tag := "delta", table := tReg2, fuel := 10, lhs := .fvar 20, rhs := a },
    { tag := "delta", table := tReg2, fuel := 10, lhs := .fvar 21, rhs := a },
    { tag := "delta", table := tReg2, fuel := 10, lhs := .fvar 22, rhs := a },
    { tag := "delta", table := tReg2, fuel := 10, lhs := .fvar 23, rhs := a },
    { tag := "mdata", table := emptyTable, fuel := 8, lhs := .mdata a, rhs := a },
    { tag := "mdata", table := emptyTable, fuel := 8, lhs := wrapMData 3 (.app idLam a), rhs := .mdata a },
    { tag := "mdata", table := tIrred, fuel := 10, lhs := .mdata (.app (.mdata (.fvar 20)) a), rhs := .mdata a },
    { tag := "neq", table := emptyTable, fuel := 8, lhs := a, rhs := b },
    { tag := "neq", table := emptyTable, fuel := 8, lhs := .sort .zero, rhs := ty0 },
    { tag := "neq", table := emptyTable, fuel := 8, lhs := .app f a, rhs := .app f b },
    { tag := "neq", table := emptyTable, fuel := 8, lhs := .app f a, rhs := .app g a },
    { tag := "neq", table := emptyTable, fuel := 8, lhs := .app (.app kLam a) b, rhs := b },
    { tag := "neq", table := emptyTable, fuel := 8, lhs := .letE ty0 a (.bvar 0), rhs := b },
    { tag := "neq", table := emptyTable, fuel := 8, lhs := idLam, rhs := .lam ty0 a },
    { tag := "neq", table := tReg2, fuel := 10, lhs := .fvar 22, rhs := .fvar 21 },
    { tag := "neq", table := tReg2, fuel := 10, lhs := .fvar 23, rhs := .fvar 20 }
  ]

private def seededDefEqCases (seed : Nat) : List DefEqCase :=
  (List.range 12).flatMap fun n =>
    let s1 := step (seed + n * 31 + 7)
    let s2 := step s1
    let x := Expr.fvar (600 + n * 3 + s1 % 2)
    let y := Expr.fvar (600 + n * 3 + 2)
    let f := Expr.fvar (700 + n)
    let thresh := n % 5
    let dHi := 800 + n * 4
    let dLo := 801 + n * 4
    let dAb := 802 + n * 4
    let tbl := mkTable (.regular thresh) [
      { id := dHi, hint := .regular (thresh + 1 + s2 % 4), value := .app f x },
      { id := dLo, hint := .regular thresh, value := .app f x },
      { id := dAb, hint := .abbrevHint, value := idLam }
    ]
    let m := 1 + s1 % 3
    [
      { tag := "beta-zeta", table := tbl, fuel := 12, lhs := .app (.fvar dAb) (.letE ty0 x (.app f (.bvar 0))), rhs := wrapMData m (.fvar dHi) },
      { tag := "delta", table := tbl, fuel := 12, lhs := .fvar dHi, rhs := .app f x },
      { tag := "delta", table := tbl, fuel := 12, lhs := .fvar dLo, rhs := .app f x },
      { tag := "neq", table := tbl, fuel := 12, lhs := .app (.fvar dAb) (.app f x), rhs := .app f y }
    ]

def defEqCases (seed : Nat) : List DefEqCase :=
  fixedDefEqCases ++ seededDefEqCases seed

def hintCases (seed : Nat) : List HintOrderCase :=
  let base : List ReducibilityHint :=
    [.irreducible, .regular 0, .regular 1, .regular 3, .regular 7, .abbrevHint]
  let grid := base.flatMap fun a => base.map fun b =>
    { tag := "grid", lhs := a, rhs := b }
  let seeded := (List.range 12).map fun n =>
    let s1 := step (seed + n * 23 + 3)
    let s2 := step s1
    let a := ReducibilityHint.regular (10 + n * 2 + s1 % 2)
    let b := match n % 4 with
      | 0 => .regular (10 + n * 2 + (1 - s1 % 2))
      | 1 => .regular (10 + n * 2 + s1 % 2)
      | 2 => if s2 % 2 = 0 then .irreducible else .abbrevHint
      | _ => .regular (8 + n + s2 % 4)
    { tag := "seeded", lhs := a, rhs := b }
  grid ++ seeded

def exhaustCases (seed : Nat) : List ExhaustCase :=
  let a := Expr.fvar 1
  let f := Expr.fvar 4
  let chain5 := mkTable .irreducible (deltaChainBindings 5 60 (.regular 2) a)
  let chain8 := mkTable .irreducible (deltaChainBindings 8 70 (.regular 4) (.app f a))
  let chainMix := mkTable .irreducible [
    { id := 80, hint := .regular 5, value := .app (.fvar 81) a },
    { id := 81, hint := .regular 4, value := .lam ty0 (.app (.fvar 82) (.bvar 0)) },
    { id := 82, hint := .regular 3, value := .lam ty0 (.app (.fvar 83) (.bvar 0)) },
    { id := 83, hint := .regular 2, value := idLam }
  ]
  let fixed : List ExhaustCase := [
    { tag := "delta-chain", table := chain5, lowFuel := 5, highFuel := 6, expr := .fvar 60 },
    { tag := "delta-chain", table := chain8, lowFuel := 9, highFuel := 10, expr := .fvar 70 },
    { tag := "delta-beta", table := chainMix, lowFuel := 5, highFuel := 12, expr := .fvar 80 },
    { tag := "beta-chain", table := emptyTable, lowFuel := 3, highFuel := 12, expr := betaChain 4 a },
    { tag := "zeta-chain", table := emptyTable, lowFuel := 3, highFuel := 12, expr := letChain 4 a },
    { tag := "spine", table := emptyTable, lowFuel := 5, highFuel := 6, expr := spineApp (.fvar 12) a 5 }
  ]
  let seeded := (List.range 6).map fun n =>
    let s := step (seed + n * 41 + 11)
    let len := 4 + (n + s % 3) % 5
    let startId := 900 + n * 16
    let tbl := mkTable .irreducible (deltaChainBindings len startId (.regular (1 + (n + s) % 4)) (.fvar (1 + n % 3)))
    { tag := "seeded-delta", table := tbl, lowFuel := len, highFuel := len + 1, expr := .fvar startId }
  fixed ++ seeded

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

def quoteChars : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == '"' then '\\' :: '"' :: quoteChars cs
    else if c == '\\' then '\\' :: '\\' :: quoteChars cs
    else c :: quoteChars cs

def jsonQuote (s : String) : String :=
  "\"" ++ String.ofList (quoteChars s.toList) ++ "\""

def jsonRow (domain verdict tag : String) (tokens : List String) : String :=
  "[" ++ jsonQuote domain ++ "," ++ jsonQuote verdict ++ "," ++ jsonQuote tag ++ "," ++
    jsonQuote (String.intercalate " " tokens) ++ "]"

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

private theorem list_append_ne_of_zip_ne :
    ∀ (xs ys a b : List Char),
      (xs.zip ys).any (fun p => p.1 != p.2) = true → xs ++ a ≠ ys ++ b
  | [], _, _, _, h => by simp at h
  | _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    intro heq
    injection heq with hxy hrest
    rcases h with hne | htail
    · exact hne hxy
    · exact list_append_ne_of_zip_ne xs ys a b htail hrest

private theorem jsonRow_ne_of_verdict_prefix (d v1 v2 t1 t2 : String) (p1 p2 : List String)
    (hne : ((("[" ++ jsonQuote d ++ "," ++ jsonQuote v1 ++ ",").toList).zip
      (("[" ++ jsonQuote d ++ "," ++ jsonQuote v2 ++ ",").toList)).any (fun p => p.1 != p.2) = true) :
    jsonRow d v1 t1 p1 ≠ jsonRow d v2 t2 p2 := by
  intro h
  unfold jsonRow at h
  let pfx1 := "[" ++ jsonQuote d ++ "," ++ jsonQuote v1 ++ ","
  let pfx2 := "[" ++ jsonQuote d ++ "," ++ jsonQuote v2 ++ ","
  let sfx1 := jsonQuote t1 ++ "," ++ jsonQuote (String.intercalate " " p1) ++ "]"
  let sfx2 := jsonQuote t2 ++ "," ++ jsonQuote (String.intercalate " " p2) ++ "]"
  have hstr : pfx1 ++ sfx1 = pfx2 ++ sfx2 := by
    simp only [pfx1, pfx2, sfx1, sfx2, String.append_assoc] at h ⊢
    exact h
  have hlist : pfx1.toList ++ sfx1.toList = pfx2.toList ++ sfx2.toList := by
    rw [← String.toList_append, ← String.toList_append]
    exact congrArg String.toList hstr
  exact list_append_ne_of_zip_ne pfx1.toList pfx2.toList sfx1.toList sfx2.toList hne hlist

private theorem quoteChars_inj : ∀ {xs ys : List Char}, quoteChars xs = quoteChars ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    unfold quoteChars at h
    split at h
    · cases h
    · split at h <;> cases h
  | x :: xs, [], h => by
    unfold quoteChars at h
    split at h
    · cases h
    · split at h <;> cases h
  | x :: xs, y :: ys, h => by
    unfold quoteChars at h
    by_cases hx1 : x == '"'
    · by_cases hy1 : y == '"'
      · simp only [hx1, hy1, ↓reduceIte] at h
        injection h with _ h2
        injection h2 with _ h3
        rw [beq_iff_eq.mp hx1, beq_iff_eq.mp hy1, quoteChars_inj h3]
      · by_cases hy2 : y == '\\'
        · simp [hx1, hy1, hy2] at h
        · simp only [hx1, hy1, hy2, ↓reduceIte] at h
          injection h with hxy _
          exact absurd (beq_iff_eq.mpr hxy.symm) hy2
    · by_cases hx2 : x == '\\'
      · by_cases hy1 : y == '"'
        · simp [hx1, hx2, hy1] at h
        · by_cases hy2 : y == '\\'
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at h
            injection h with _ h2
            injection h2 with _ h3
            rw [beq_iff_eq.mp hx2, beq_iff_eq.mp hy2, quoteChars_inj h3]
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at h
            injection h with hxy _
            exact absurd (beq_iff_eq.mpr hxy.symm) hy2
      · by_cases hy1 : y == '"'
        · simp only [hx1, hx2, hy1, ↓reduceIte] at h
          injection h with hxy _
          exact absurd (beq_iff_eq.mpr hxy) hx2
        · by_cases hy2 : y == '\\'
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at h
            injection h with hxy _
            exact absurd (beq_iff_eq.mpr hxy) hx2
          · simp only [hx1, hx2, hy1, hy2] at h
            injection h with hxy hrest
            rw [hxy, quoteChars_inj hrest]

private theorem jsonQuote_inj {a b : String} (h : jsonQuote a = jsonQuote b) : a = b := by
  unfold jsonQuote at h
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_ofList] at hl
  have hm := List.append_cancel_left (List.append_cancel_right hl)
  exact String.ext_iff.mpr (quoteChars_inj hm)

private theorem jsonRow_payload_inj {d v t : String} {p1 p2 : List String}
    (h : jsonRow d v t p1 = jsonRow d v t p2) :
    String.intercalate " " p1 = String.intercalate " " p2 := by
  unfold jsonRow at h
  have hl := congrArg String.toList h
  simp only [String.toList_append] at hl
  have hq : (jsonQuote (String.intercalate " " p1)).toList =
      (jsonQuote (String.intercalate " " p2)).toList :=
    List.append_cancel_left (List.append_cancel_right hl)
  exact jsonQuote_inj (String.ext_iff.mpr hq)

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
    exact jsonRow_ne_of_verdict_prefix "whnf" "ok" "exhausted" c.tag c.tag _ _ (by decide +kernel)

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
    exact absurd h (jsonRow_ne_of_verdict_prefix "whnf" "exhausted" "ok" c.tag c.tag _ _ (by decide +kernel))
  | some r =>
    simp only [hr] at h
    exact ⟨r, rfl, whnfFuel_sound _ _ _ _ hr, whnfFuel_isWhnf _ _ _ _ hr,
      (jsonRow_payload_inj h).symm⟩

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
    exact jsonRow_ne_of_verdict_prefix "defeq" "false" "true" c.tag c.tag _ _ (by decide +kernel)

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
    exact jsonRow_ne_of_verdict_prefix "defeq" "true" "false" c.tag c.tag _ _ (by decide +kernel)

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
    exact jsonRow_ne_of_verdict_prefix "hint" "false" "true" c.tag c.tag _ _ (by decide +kernel)

theorem hintRow_false_iff (c : HintOrderCase) :
    hintRow c = jsonRow "hint" "false" c.tag (hintTokens c.lhs ++ hintTokens c.rhs) ↔
      c.lhs.gt c.rhs = false := by
  unfold hintRow RowRecord.render hintRecord evalHintBeats
  cases h : c.lhs.gt c.rhs with
  | false =>
    simp
  | true =>
    simp only [Bool.true_eq_false, iff_false]
    exact jsonRow_ne_of_verdict_prefix "hint" "true" "false" c.tag c.tag _ _ (by decide +kernel)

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
      exact jsonRow_ne_of_verdict_prefix "exhaust" "boundary" "invalid" c.tag c.tag _ _ (by decide +kernel)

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
    exact absurd h (jsonRow_ne_of_verdict_prefix "exhaust" "invalid" "boundary" c.tag c.tag _ _ (by decide +kernel))
  | none =>
    cases hhi : whnfFuel c.table.toEnv c.highFuel c.expr with
    | none =>
      simp only [hlo, hhi] at h
      exact absurd h (jsonRow_ne_of_verdict_prefix "exhaust" "invalid" "boundary" c.tag c.tag _ _ (by decide +kernel))
    | some r =>
      simp only [hlo, hhi] at h
      exact ⟨rfl, r, rfl, whnfFuel_sound _ _ _ _ hhi, whnfFuel_isWhnf _ _ _ _ hhi,
        (jsonRow_payload_inj h).symm⟩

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

end Proofseam.KCheck.WhnfConformance
