import proofseam.kcheck.jsoncodec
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

end Proofseam.KCheck.WhnfConformance
