import proofseam.binding

namespace Proofseam.BindingComp

open Proofseam.Binding

abbrev SemFn := List Val → Option Val
abbrev Runtime := String → SemFn
abbrev Specification := String → List Val → Val

inductive Body where
  | done (result : Option Val)
  | call (target : String) (args : List Val) (next : Val → Body)

def Body.run (env : Runtime) : Body → Option Val
  | .done result => result
  | .call g xs next => (env g xs).bind fun v => (next v).run env

structure CallerCalleeSpec where
  obligation : String → BindingObligation
  body : String → List Val → Body
  callees : String → List String
  spec : Specification

def accepts (ob : BindingObligation) (xs : List Val) : Prop :=
  xs.length = ob.sig.params.length ∧ evalPreAll (intEnv ob.sig xs) ob.obligations = true

variable (c : CallerCalleeSpec)

def post (g : String) := c.spec (c.obligation g).specTag

def leanEnv : Runtime := fun g xs => some (post c g xs)

def safeCalls (f : String) : Body → Prop
  | .done _ => True
  | .call g xs next =>
    g ∈ c.callees f ∧ accepts (c.obligation g) xs ∧ safeCalls f (next (post c g xs))

def discharges (f : String) : Prop :=
  ∀ xs, accepts (c.obligation f) xs → safeCalls c f (c.body f xs)

def implement (env : Runtime) (f : String) : SemFn :=
  fun xs => (c.body f xs).run env

theorem callee_refinement_subst (f : String) (env : Runtime)
    (verified : ∀ g ∈ c.callees f, (c.obligation g).sig.rustPath = g ∧
      GuardedEquivalence (c.obligation g) env c.spec)
    (safe : discharges c f) (xs : List Val) (valid : accepts (c.obligation f) xs) :
    implement c env f xs = implement c (leanEnv c) f xs := by
  have substBody (b : Body) (ok : safeCalls c f b) :
      b.run env = b.run (leanEnv c) := by
    induction b with
    | done => rfl
    | call g ys next ih =>
      obtain ⟨edge, ⟨arity, pre⟩, rest⟩ := ok
      obtain ⟨path, eqv⟩ := verified g edge
      have step := eqv ys arity pre
      rw [path] at step
      rw [Body.run, step, Body.run]
      exact ih (post c g ys) rest
  exact substBody _ (safe xs valid)

def modularlyVerified (cov : CrateCoverage) (f : String) : Prop :=
  let ob := c.obligation f
  ob.sig.rustPath = f ∧ ob.obligations = ob.sig.preconditions ∧
    (⟨f, encodeFnSig ob.sig, true⟩ : VerifiedBinding) ∈ cov.bindings ∧
    GuardedEquivalence ob (implement c (leanEnv c)) c.spec

def topological : List String → Prop
  | [] => True
  | f :: fs => f ∉ fs ∧ (∀ g ∈ c.callees f, g ∈ fs) ∧ topological fs

def link : List String → Runtime
  | [] => fun _ _ => none
  | f :: fs => fun g => if g = f then implement c (link fs) f else link fs g

theorem acyclic_crate_compositional_soundness (cov : CrateCoverage)
    (order : topological c cov.crateFns)
    (verified : ∀ f ∈ cov.crateFns, modularlyVerified c cov f)
    (safe : ∀ f ∈ cov.crateFns, discharges c f) :
    ∀ f ∈ cov.crateFns, GuardedEquivalence (c.obligation f) (link c cov.crateFns) c.spec := by
  suffices sound : ∀ fs : List String, topological c fs → fs ⊆ cov.crateFns →
      ∀ f ∈ fs, GuardedEquivalence (c.obligation f) (link c fs) c.spec from
    sound _ order (fun _ h => h)
  intro fs
  induction fs with
  | nil => simp
  | cons f fs ih =>
    intro sorted sub g mem xs arity pre
    obtain ⟨fresh, edges, tailOrder⟩ := sorted
    have tailSub : fs ⊆ cov.crateFns := fun _ h => sub (List.mem_cons_of_mem _ h)
    have tailSound := ih tailOrder tailSub
    obtain ⟨path, _, _, proof⟩ := verified g (sub mem)
    rw [path, link]
    rcases List.mem_cons.mp mem with rfl | old
    · simp only [↓reduceIte]
      have calls := safe g (sub mem)
      rw [callee_refinement_subst c g (link c fs) (fun k hk =>
        ⟨(verified k (tailSub (edges k hk))).1, tailSound k (edges k hk)⟩) calls xs ⟨arity, pre⟩]
      have result := proof xs arity pre
      rw [path] at result
      exact result
    · have ne : g ≠ f := fun e => fresh (e ▸ old)
      simp only [ne, ↓reduceIte]
      have result := tailSound g old xs arity pre
      rw [path] at result
      exact result

inductive Reachable (graph : String → List String) (root : String) : String → Prop where
  | start : Reachable graph root root
  | step {f g : String} : Reachable graph root f → g ∈ graph f → Reachable graph root g

theorem surfaceCComplete_composition_closed (cov : CrateCoverage)
    (complete : surfaceCComplete cov = true)
    (closed : ∀ f ∈ cov.crateFns, ∀ g ∈ c.callees f, g ∈ cov.crateFns)
    {root g : String} (exported : root ∈ cov.crateFns) (path : Reachable c.callees root g) :
    g ∈ cov.crateFns ∧ ∃ b ∈ cov.bindings, b.fnName = g ∧ b.verified = true := by
  have member : g ∈ cov.crateFns := by
    induction path with
    | start => exact exported
    | step _ edge ih => exact closed _ ih _ edge
  exact ⟨member, (hasVerified_iff cov g).mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp complete).1 g member)⟩

inductive RustItem where
  | prodFn (source : String)
  | testOnlyItem (source : String)
  | macroTokenItem (tokens : String)
deriving DecidableEq

def stripCfgTestItems (items : List RustItem) : List RustItem :=
  items.filter fun
    | .testOnlyItem _ => false
    | _ => true

def production (items : List RustItem) : List (Sum String String) :=
  items.filterMap fun
    | .prodFn s => some (.inl s)
    | .macroTokenItem s => some (.inr s)
    | .testOnlyItem _ => none

theorem stripCfgTest_preserves_prod_items (items : List RustItem) :
    production (stripCfgTestItems items) = production items := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases item <;> simp [production, stripCfgTestItems] at ih ⊢ <;> exact ih

theorem stripCfgTest_idempotent (items : List RustItem) :
    stripCfgTestItems (stripCfgTestItems items) = stripCfgTestItems items := by
  simp [stripCfgTestItems, List.filter_filter]

def eraseCfgTokens : List Char → List Char
  | [] => []
  | '#' :: '[' :: 'c' :: 'f' :: 'g' :: '(' :: 't' :: 'e' :: 's' :: 't' :: ')' :: ']' :: rest =>
    eraseCfgTokens rest
  | ch :: rest => ch :: eraseCfgTokens rest

def naiveTokenStrip (items : List RustItem) : List RustItem :=
  let erase := fun (s : String) => String.ofList (eraseCfgTokens s.toList)
  items.map fun
    | .prodFn s => .prodFn (erase s)
    | .testOnlyItem s => .testOnlyItem (erase s)
    | .macroTokenItem s => .macroTokenItem (erase s)

theorem naive_token_strip_divergence_witness :
    let items := [RustItem.macroTokenItem "stringify!(#[cfg(test)] fn t() {})"]
    stripCfgTestItems items = items ∧
    naiveTokenStrip items = [.macroTokenItem "stringify!( fn t() {})"] ∧
    production (naiveTokenStrip items) ≠ production (stripCfgTestItems items) := by
  decide

end Proofseam.BindingComp
