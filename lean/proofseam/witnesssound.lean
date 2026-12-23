import proofseam.binding

namespace Proofseam.WitnessSound

inductive Op where
  | add | le | eq | and | or | imp
deriving DecidableEq, Repr

inductive Expr (V B : Type) where
  | var (v : V)
  | const (name : String)
  | int (i : Int)
  | bool (b : Bool)
  | not (e : Expr V B)
  | bin (op : Op) (l r : Expr V B)
  | letE (name : B) (value body : Expr V B)
deriving DecidableEq, Repr

inductive Var where
  | free (name : String)
  | bound (index : Nat)
deriving DecidableEq, Repr

abbrev SpecExpr := Expr String String
abbrev CanonExpr := Expr Var Unit

def resolve (ctx : List String) (x : String) : Var :=
  match ctx.idxOf? x with
  | none => .free x
  | some i => .bound i

def normalize (ctx : List String) : SpecExpr → CanonExpr
  | .var x => .var (resolve ctx x)
  | .const c => .const c
  | .int i => .int i
  | .bool b => .bool b
  | .not e => .not (normalize ctx e)
  | .bin op l r => .bin op (normalize ctx l) (normalize ctx r)
  | .letE x v e => .letE () (normalize ctx v) (normalize (x :: ctx) e)

def canonExpr := normalize []

inductive Alpha : List String → List String → SpecExpr → SpecExpr → Prop where
  | var {a b x y} : resolve a x = resolve b y → Alpha a b (.var x) (.var y)
  | const {a b c} : Alpha a b (.const c) (.const c)
  | int {a b i} : Alpha a b (.int i) (.int i)
  | bool {a b t} : Alpha a b (.bool t) (.bool t)
  | not {a b x y} : Alpha a b x y → Alpha a b (.not x) (.not y)
  | bin {a b op l r s t} : Alpha a b l s → Alpha a b r t →
      Alpha a b (.bin op l r) (.bin op s t)
  | letE {a b x y v w e f} : Alpha a b v w → Alpha (x :: a) (y :: b) e f →
      Alpha a b (.letE x v e) (.letE y w f)

theorem canonExpr_alpha_invariant {e f : SpecExpr} (h : Alpha [] [] e f) :
    canonExpr e = canonExpr f := by
  suffices ∀ {a b x y}, Alpha a b x y → normalize a x = normalize b y from this h
  intro a b x y ha
  induction ha with
  | var h => exact congrArg Expr.var h
  | const | int | bool => rfl
  | not _ ih => exact congrArg Expr.not ih
  | bin _ _ hl hr => rw [normalize, normalize, hl, hr]
  | letE _ _ hv he => rw [normalize, normalize, hv, he]

private def opTag : Op → String
  | .add => "+"
  | .le => "<="
  | .eq => "="
  | .and => "&"
  | .or => "|"
  | .imp => "=>"

private theorem opTag_eq {x y : Op} : opTag x = opTag y ↔ x = y := by
  cases x <;> cases y <;> decide

private def varTag : Var → String
  | .free x => Binding.frame "f" x
  | .bound i => Binding.frame "b" i.repr

private theorem varTag_eq {x y : Var} : varTag x = varTag y ↔ x = y := by
  cases x <;> cases y <;> simp [varTag, Binding.frame_eq, Nat.repr_inj]

def encodeCanon : CanonExpr → String
  | .var v => Binding.frame "v" (varTag v)
  | .const c => Binding.frame "c" c
  | .int i => Binding.frame "i" i.repr
  | .bool b => Binding.frame "b" (if b then "1" else "0")
  | .not e => Binding.frame "n" (encodeCanon e)
  | .bin op l r =>
    Binding.frame "o" (Binding.frame (opTag op) (Binding.frame (encodeCanon l) (encodeCanon r)))
  | .letE _ v e => Binding.frame "l" (Binding.frame (encodeCanon v) (encodeCanon e))

theorem encodeCanon_injective : Function.Injective encodeCanon := by
  intro x
  induction x <;> intro y <;> cases y <;>
    simp [encodeCanon, Binding.frame_eq, varTag_eq, Int.repr_inj, opTag_eq]
  · rename_i a b
    cases a <;> cases b <;> decide
  · exact fun h => by solve_by_elim
  · exact fun h l r => ⟨h, by solve_by_elim, by solve_by_elim⟩
  · exact fun l r => ⟨by solve_by_elim, by solve_by_elim⟩

theorem canonical_hash_collision_free_modulo_digest {a b : CanonExpr} (h : a ≠ b) :
    (encodeCanon a).toUTF8 ≠ (encodeCanon b).toUTF8 := by
  intro e
  apply h
  apply encodeCanon_injective
  exact String.toByteArray_inj.mp e

abbrev DefEnv := List (String × SpecExpr)

def body (env : DefEnv) (c : String) : Option CanonExpr :=
  (env.lookup c).map canonExpr

def refs : CanonExpr → List String
  | .const c => [c]
  | .not e => refs e
  | .bin _ l r | .letE _ l r => refs l ++ refs r
  | _ => []

def directRefs (env : DefEnv) (c : String) : List String :=
  ((body env c).map refs).getD []

def AcyclicEnv (env : DefEnv) : Prop :=
  WellFounded fun d c => d ∈ directRefs env c

private def expand (env : DefEnv) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | n + 1, keys, seen =>
    match keys.find? (seen.contains ·) with
    | none => seen
    | some k => expand env n (keys.erase k) (directRefs env k ++ seen)

def depClosure (env : DefEnv) (roots : List String) : List String :=
  (expand env env.length (env.map Prod.fst) roots).eraseDups

private theorem expansion (env : DefEnv) (n : Nat) (keys seen : List String)
    (len : keys.length ≤ n) :
    seen ⊆ expand env n keys seen ∧
    ∀ c ∈ keys, c ∈ expand env n keys seen → directRefs env c ⊆ expand env n keys seen := by
  induction n generalizing keys seen with
  | zero =>
    have : keys = [] := by simpa using len
    simp [this, expand]
  | succ n ih =>
    rw [expand]
    split
    next h =>
      refine ⟨List.Subset.refl _, ?_⟩
      intro c hc hs
      exact False.elim (List.find?_eq_none.mp h c hc (by simpa using hs))
    next k h =>
      have hk := List.mem_of_find?_eq_some h
      obtain ⟨sub, closed⟩ := ih (keys.erase k) (directRefs env k ++ seen)
        (by rw [List.length_erase_of_mem hk]; omega)
      refine ⟨fun _ hx => sub (List.mem_append_right _ hx), ?_⟩
      intro c hc hs
      by_cases e : c = k
      · subst c
        exact fun _ hx => sub (List.mem_append_left _ hx)
      · exact closed c ((List.mem_erase_of_ne e).mpr hc) hs

theorem roots_subset (env : DefEnv) (roots : List String) : roots ⊆ depClosure env roots :=
  fun _ h => List.mem_eraseDups.mpr
    ((expansion env env.length (env.map Prod.fst) roots (by simp)).1 h)

private theorem key_of_ref {env : DefEnv} {c d : String} (h : d ∈ directRefs env c) :
    c ∈ env.map Prod.fst := by
  induction env with
  | nil => simp [directRefs, body] at h
  | cons p ps ih =>
    obtain ⟨k,v⟩ := p
    by_cases e : c = k
    · simp [e]
    · apply List.mem_cons_of_mem
      apply ih
      simpa [directRefs, body, List.lookup, beq_eq_false_iff_ne.mpr e] using h

theorem depClosure_closed {env : DefEnv} {roots : List String} {c d : String}
    (hc : c ∈ depClosure env roots) (hd : d ∈ directRefs env c) :
    d ∈ depClosure env roots :=
  List.mem_eraseDups.mpr ((expansion env env.length (env.map Prod.fst) roots (by simp)).2
    c (key_of_ref hd) (List.mem_eraseDups.mp hc) hd)

theorem depClosure_least {env : DefEnv} {roots s : List String} (hs : roots ⊆ s)
    (closed : ∀ c ∈ s, directRefs env c ⊆ s) : depClosure env roots ⊆ s := by
  suffices ∀ n keys seen, seen ⊆ s → expand env n keys seen ⊆ s from
    fun _ h => this _ _ _ hs (List.mem_eraseDups.mp h)
  intro n
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro keys seen sub
    rw [expand]
    split
    · exact sub
    next k h =>
      apply ih
      exact List.append_subset.mpr ⟨closed k (sub (by simpa using List.find?_some h)), sub⟩

structure Val where
  x : Int
  y : Int
  other : String → Int := fun _ => 0

def Val.read (w : Val) (name : String) : Int :=
  if name = "x" then w.x else if name = "y" then w.y else w.other name

inductive Value where
  | int (i : Int)
  | bool (b : Bool)
  | invalid
deriving DecidableEq, Repr

private def binary : Op → Value → Value → Value
  | .add, .int x, .int y => .int (x + y)
  | .le, .int x, .int y => .bool (decide (x ≤ y))
  | .eq, .int x, .int y => .bool (x == y)
  | .eq, .bool x, .bool y => .bool (x == y)
  | .and, .bool x, .bool y => .bool (x && y)
  | .or, .bool x, .bool y => .bool (x || y)
  | .imp, .bool x, .bool y => .bool (!x || y)
  | _, _, _ => .invalid

private def run (w : Val) (get : String → Value) (ctx : List Value) : CanonExpr → Value
  | .var (.free x) => .int (w.read x)
  | .var (.bound i) => ctx[i]?.getD .invalid
  | .const c => get c
  | .int i => .int i
  | .bool b => .bool b
  | .not e => match run w get ctx e with
    | .bool b => .bool (!b)
    | _ => .invalid
  | .bin op l r => binary op (run w get ctx l) (run w get ctx r)
  | .letE _ v e => match run w get ctx v with
    | .invalid => .invalid
    | t => run w get (t :: ctx) e

private def lookupValue (env : DefEnv) (w : Val) : Nat → String → Value
  | 0, _ => .invalid
  | n + 1, c => match body env c with
    | none => .invalid
    | some e => run w (lookupValue env w n) [] e

private def testExpr (env : DefEnv) (e : CanonExpr) (w : Val) : Bool :=
  let n := (depClosure env (refs e)).length
  decide (run w (lookupValue env w n) [] e = .bool true)

def eval (env : DefEnv) (spec : SpecExpr) (w : Val) : Bool :=
  testExpr env (canonExpr spec) w

private theorem run_congr (w : Val) {f g : String → Value} (ctx : List Value) (e : CanonExpr)
    (h : ∀ c ∈ refs e, f c = g c) : run w f ctx e = run w g ctx e := by
  induction e generalizing ctx with
  | var v => cases v <;> rfl
  | const c => exact h c List.mem_cons_self
  | int | bool => rfl
  | not e ih => rw [run, run, ih ctx h]
  | bin op l r il ir =>
    rw [refs, List.forall_mem_append] at h
    rw [run, run, il ctx h.1, ir ctx h.2]
  | letE x v e iv ie =>
    rw [refs, List.forall_mem_append] at h
    rw [run, run, iv ctx h.1]
    split <;> first | rfl | exact ie _ h.2

private def Depends (env : DefEnv) :=
  Relation.TransGen fun d c => d ∈ directRefs env c

private theorem no_cycle {env : DefEnv} (wf : AcyclicEnv env) (c : String) :
    ¬ Depends env c c := by
  induction c using wf.transGen.induction with
  | h c ih => exact fun loop => ih c loop loop

private theorem fuel_stable {env : DefEnv} (wf : AcyclicEnv env) (w : Val) (extra n : Nat)
    (s : List String) (c : String) (len : s.length ≤ n) (hc : c ∈ s)
    (cover : ∀ d, Depends env d c → d ∈ s) :
    lookupValue env w (n + extra) c = lookupValue env w n c := by
  induction n generalizing s c with
  | zero =>
    have := List.length_pos_of_mem hc
    omega
  | succ n ih =>
    rw [Nat.succ_add, lookupValue, lookupValue]
    cases he : body env c with
    | none => rfl
    | some e =>
      apply run_congr
      intro d hd
      have edge : d ∈ directRefs env c := by simpa [directRefs, he] using hd
      have smaller : ∀ k, Depends env k c → k ∈ s.erase c := by
        intro k path
        have ne : k ≠ c := by
          intro eq
          subst k
          exact no_cycle wf c path
        exact (List.mem_erase_of_ne ne).mpr (cover k path)
      exact ih (s.erase c) d (by rw [List.length_erase_of_mem hc]; omega)
        (smaller d (.single edge)) (fun k path => smaller k (.tail path edge))

def evalWithFuel (env : DefEnv) (spec : SpecExpr) (w : Val) (n : Nat) : Bool :=
  decide (run w (lookupValue env w n) [] (canonExpr spec) = .bool true)

theorem acyclic_fuel_sufficient {env : DefEnv} (wf : AcyclicEnv env) (spec : SpecExpr)
    (w : Val) (extra : Nat) :
    evalWithFuel env spec w ((depClosure env (refs (canonExpr spec))).length + extra) =
      eval env spec w := by
  let s := depClosure env (refs (canonExpr spec))
  have cover {c d : String} (path : Depends env d c) (hc : c ∈ s) : d ∈ s := by
    induction path with
    | single edge => exact depClosure_closed hc edge
    | tail _ edge ih => exact ih (depClosure_closed hc edge)
  have eq : run w (lookupValue env w (s.length + extra)) [] (canonExpr spec) =
      run w (lookupValue env w s.length) [] (canonExpr spec) := by
    apply run_congr
    intro c hc
    have mem : c ∈ s := roots_subset env _ hc
    exact fuel_stable wf w extra _ s c (Nat.le_refl _) mem (fun _ path => cover path mem)
  unfold evalWithFuel
  rw [eq]
  rfl

private theorem test_congr {a b : DefEnv} (e : CanonExpr) (w : Val)
    (h : ∀ c ∈ depClosure a (refs e), body a c = body b c) :
    testExpr a e w = testExpr b e w := by
  let s := depClosure a (refs e)
  let t := depClosure b (refs e)
  have ts : t ⊆ s := by
    apply depClosure_least (roots_subset a (refs e))
    intro c hc
    unfold directRefs
    rw [← h c hc]
    exact fun _ hd => depClosure_closed hc hd
  have st : s ⊆ t := by
    apply depClosure_least (roots_subset b (refs e))
    intro c hc
    unfold directRefs
    rw [h c (ts hc)]
    exact fun _ hd => depClosure_closed hc hd
  have len : s.length = t.length :=
    Nat.le_antisymm ((Binding.eraseDups_nodup _).length_le_of_subset st)
      ((Binding.eraseDups_nodup _).length_le_of_subset ts)
  have agree (n : Nat) : ∀ c ∈ s, lookupValue a w n c = lookupValue b w n c := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro c hc
      rw [lookupValue, lookupValue, ← h c hc]
      cases he : body a c with
      | none => rfl
      | some v =>
        apply run_congr
        intro d hd
        exact ih d (depClosure_closed hc (by simpa [directRefs, he] using hd))
  dsimp only [testExpr]
  unfold s t at len
  rw [len, run_congr w (f := lookupValue a w t.length) (g := lookupValue b w t.length)
    [] e (fun c hc => agree _ c (roots_subset a _ hc))]

theorem eval_congr_on_depClosure {a b : DefEnv} {root : String}
    (h : ∀ c ∈ depClosure a [root], a.lookup c = b.lookup c) (w : Val) :
    eval a (.const root) w = eval b (.const root) w :=
  test_congr (.const root) w fun c hc => congrArg (Option.map canonExpr) (h c hc)

def encodeDependencies (env : DefEnv) (e : SpecExpr) : List (String × Option String) :=
  (depClosure env (refs (canonExpr e))).map fun c => (c, (body env c).map encodeCanon)

def encodeClosure (env : DefEnv) (e : SpecExpr) : String × List (String × Option String) :=
  (encodeCanon (canonExpr e), encodeDependencies env e)

private theorem entry_eq {a b : DefEnv} {xs ys : List String}
    (h : xs.map (fun c => (c, (body a c).map encodeCanon)) =
      ys.map (fun c => (c, (body b c).map encodeCanon))) :
    ∀ c ∈ xs, body a c = body b c := by
  intro c hc
  have m := List.mem_map_of_mem (f := fun k => (k, (body a k).map encodeCanon)) hc
  rw [h] at m
  obtain ⟨d, _, hd⟩ := List.mem_map.mp m
  obtain ⟨rfl, eq⟩ := Prod.mk.inj hd
  exact (Option.map_injective encodeCanon_injective eq).symm

theorem immutability_preservation {a b : DefEnv} {p q : SpecExpr}
    (h : encodeClosure a p = encodeClosure b q) (w : Val) : eval a p w = eval b q w := by
  obtain ⟨he, entries⟩ := Prod.mk.inj h
  unfold eval
  rw [← encodeCanon_injective he]
  exact test_congr _ w (entry_eq entries)

abbrev Predicate := Val → Bool

def Strengthening (base head : Predicate) : Prop :=
  ∀ w, head w = true → base w = true

theorem strengthening_refl (p : Predicate) : Strengthening p p :=
  fun _ h => h

theorem strengthening_trans {p q r : Predicate}
    (pq : Strengthening p q) (qr : Strengthening q r) : Strengthening p r :=
  fun w h => pq w (qr w h)

inductive SpecRelation where
  | equivalent | strengthened | weakened | incomparable
deriving DecidableEq, Repr

def SpecRelation.holds (base head : Predicate) : SpecRelation → Prop
  | .equivalent => Strengthening base head ∧ Strengthening head base
  | .strengthened => Strengthening base head ∧ ¬ Strengthening head base
  | .weakened => Strengthening head base ∧ ¬ Strengthening base head
  | .incomparable => ¬ Strengthening base head ∧ ¬ Strengthening head base

inductive WitnessVerdict where
  | noDrift | strengthened | silentWeakening (w : Val) | removed | incompatible

def Certified (base : Predicate) : Option Predicate → WitnessVerdict → Prop
  | none, .removed => True
  | some head, .noDrift => SpecRelation.holds base head .equivalent
  | some head, .strengthened => SpecRelation.holds base head .strengthened
  | some head, .silentWeakening w => head w = true ∧ base w = false
  | some head, .incompatible => SpecRelation.holds base head .incomparable
  | _, _ => False

theorem silentWeakening_implies_not_preserved {baseEnv headEnv : DefEnv}
    {baseSpec headSpec : SpecExpr} {w : Val}
    (h : eval headEnv headSpec w = true ∧ eval baseEnv baseSpec w = false) :
    ¬ ∀ x, eval headEnv headSpec x = true → eval baseEnv baseSpec x = true := by
  intro preserved
  exact Bool.false_ne_true (h.2.symm.trans (preserved w h.1))

def baseSpec : SpecExpr := .bin .eq (.bin .add (.var "x") (.int 1)) (.var "y")
def headSpec : SpecExpr := .bin .le (.var "x") (.var "y")
def boundary : Val := { x := 0, y := 0 }

theorem weakening_example :
    Certified (eval [] baseSpec) (some (eval [] headSpec)) (.silentWeakening boundary) ∧
    SpecRelation.holds (eval [] baseSpec) (eval [] headSpec) .weakened := by
  have witness : eval [] headSpec boundary = true ∧ eval [] baseSpec boundary = false := by
    decide
  refine ⟨witness, ?_, silentWeakening_implies_not_preserved witness⟩
  intro w h
  change decide (Value.bool ((w.x + 1) == w.y) = Value.bool true) = true at h
  change decide (Value.bool (decide (w.x ≤ w.y)) = Value.bool true) = true
  simp at h ⊢
  omega

theorem dependencies_without_statement_insufficient :
    encodeDependencies [] baseSpec = encodeDependencies [] headSpec ∧
    eval [] baseSpec boundary ≠ eval [] headSpec boundary := by
  decide

end Proofseam.WitnessSound
