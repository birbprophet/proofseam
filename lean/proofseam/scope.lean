import proofseam.binding

namespace Proofseam.Scope

structure CrateId where
  segments : List String
deriving DecidableEq

abbrev FuncId := CrateId × String
abbrev DepGraph := CrateId → List CrateId

def confinedToWorkspace (c : CrateId) : Bool :=
  !c.segments.isEmpty && c.segments.all fun s =>
    !s.isEmpty && s != "." && s != ".." &&
    !s.toList.contains '/' && !s.toList.contains '\\' && !s.toList.contains ':'

def expand (g : DepGraph) (roots seen : List CrateId) : List CrateId :=
  seen ++ (roots ++ seen.flatMap g).eraseDups.filter (fun c => c ∉ seen)

def resolveClosure (g : DepGraph) (roots : List CrateId) : Nat → List CrateId
  | 0 => []
  | n + 1 => expand g roots (resolveClosure g roots n)

variable {g : DepGraph} {roots more : List CrateId} {n m : Nat} {c : CrateId}

theorem mem_expand {seen : List CrateId} :
    c ∈ expand g roots seen ↔
      c ∈ seen ∨ c ∈ roots ∨ ∃ p ∈ seen, c ∈ g p := by
  simp only [expand, List.mem_append, List.mem_filter, List.mem_eraseDups, List.mem_flatMap,
    decide_eq_true_eq]
  grind

theorem closure_nodup (g : DepGraph) (roots : List CrateId) (n : Nat) :
    (resolveClosure g roots n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [resolveClosure, expand, List.nodup_append]
    refine ⟨ih, (Binding.eraseDups_nodup _).sublist List.filter_sublist, ?_⟩
    intro a ha b hb e
    subst b
    exact (of_decide_eq_true (List.mem_filter.mp hb).2) ha

theorem closure_fuel_mono (h : n ≤ m) :
    resolveClosure g roots n ⊆ resolveClosure g roots m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih =>
    intro a ha
    rw [resolveClosure]
    exact mem_expand.mpr (.inl (ih ha))

theorem closure_roots_mono (h : roots ⊆ more) :
    resolveClosure g roots n ⊆ resolveClosure g more n := by
  induction n with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    intro a ha
    rw [resolveClosure, mem_expand] at ha ⊢
    rcases ha with old | root | ⟨p, hp, edge⟩
    · exact .inl (ih old)
    · exact .inr (.inl (h root))
    · exact .inr (.inr ⟨p, ih hp, edge⟩)

structure FiniteGraph (g : DepGraph) (roots : List CrateId) where
  nodes : List CrateId
  distinct : nodes.Nodup
  initial : roots ⊆ nodes
  closed : ∀ p ∈ nodes, g p ⊆ nodes

def FiniteGraph.nodeCount (graph : FiniteGraph g roots) := graph.nodes.length

theorem closure_subset_nodes (graph : FiniteGraph g roots) :
    resolveClosure g roots n ⊆ graph.nodes := by
  induction n with
  | zero => simp [resolveClosure]
  | succ n ih =>
    intro a ha
    rw [resolveClosure, mem_expand] at ha
    rcases ha with old | root | ⟨p, hp, edge⟩
    · exact ih old
    · exact graph.initial root
    · exact graph.closed p (ih hp) edge

theorem closure_growth (h : resolveClosure g roots (n + 1) ≠ resolveClosure g roots n) :
    n + 1 ≤ (resolveClosure g roots (n + 1)).length := by
  induction n with
  | zero =>
    exact List.length_pos_iff.mpr h
  | succ n ih =>
    have prev : resolveClosure g roots (n + 1) ≠ resolveClosure g roots n :=
      fun e => h (congrArg (expand g roots) e)
    have bound := ih prev
    rw [resolveClosure, expand] at h ⊢
    generalize (List.filter _ _) = fresh at h ⊢
    have pos : 0 < fresh.length := List.length_pos_iff.mpr (by
      intro e
      exact h (by rw [e, List.append_nil]))
    rw [List.length_append]
    omega

theorem closure_fixpoint (graph : FiniteGraph g roots) (fuel : graph.nodeCount ≤ n) :
    resolveClosure g roots (n + 1) = resolveClosure g roots n := by
  apply Classical.byContradiction
  intro h
  have upper := (closure_nodup g roots (n + 1)).length_le_of_subset
    (closure_subset_nodes graph)
  exact Nat.not_succ_le_self n (Nat.le_trans (closure_growth h) (Nat.le_trans upper fuel))

def confinedEdges (g : DepGraph) : DepGraph :=
  fun p => (g p).filter confinedToWorkspace

def resolveConfinedScope (g : DepGraph) (roots : List CrateId) (fuel : Nat) :=
  resolveClosure (confinedEdges g) (roots.filter confinedToWorkspace) fuel

theorem root_inclusion (hr : c ∈ roots) (hc : confinedToWorkspace c) (fuel : 1 ≤ n) :
    c ∈ resolveConfinedScope g roots n := by
  apply closure_fuel_mono fuel
  rw [resolveClosure, mem_expand]
  exact .inr (.inl (List.mem_filter.mpr ⟨hr, hc⟩))

theorem dependency_inclusion {p : CrateId} (hp : p ∈ resolveConfinedScope g roots n)
    (edge : c ∈ g p) (hc : confinedToWorkspace c) :
    c ∈ resolveConfinedScope g roots (n + 1) := by
  rw [resolveConfinedScope, resolveClosure, mem_expand]
  exact .inr (.inr ⟨p, hp, List.mem_filter.mpr ⟨edge, hc⟩⟩)

theorem scope_fuel_mono (h : n ≤ m) :
    resolveConfinedScope g roots n ⊆ resolveConfinedScope g roots m :=
  closure_fuel_mono h

theorem scope_roots_mono (h : roots ⊆ more) :
    resolveConfinedScope g roots n ⊆ resolveConfinedScope g more n := by
  apply closure_roots_mono
  intro a ha
  obtain ⟨hr, hc⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨h hr, hc⟩

theorem scope_nodup (g : DepGraph) (roots : List CrateId) (n : Nat) :
    (resolveConfinedScope g roots n).Nodup :=
  closure_nodup _ _ _

theorem confinement_sound (h : c ∈ resolveConfinedScope g roots n) :
    confinedToWorkspace c := by
  unfold resolveConfinedScope at h
  induction n with
  | zero => simp [resolveClosure] at h
  | succ n ih =>
    rw [resolveClosure, mem_expand] at h
    rcases h with old | root | ⟨_, _, edge⟩
    · exact ih old
    · exact (List.mem_filter.mp root).2
    · exact (List.mem_filter.mp edge).2

theorem scope_fixpoint (graph : FiniteGraph g roots) (fuel : graph.nodeCount ≤ n) :
    resolveConfinedScope g roots (n + 1) = resolveConfinedScope g roots n := by
  let bounded : FiniteGraph (confinedEdges g) (roots.filter confinedToWorkspace) :=
    ⟨graph.nodes, graph.distinct, fun {_} h => graph.initial (List.mem_filter.mp h).1,
      fun p hp {_} h => graph.closed p hp (List.mem_filter.mp h).1⟩
  exact closure_fixpoint bounded fuel

inductive ConfinedReach (g : DepGraph) (roots : List CrateId) : CrateId → Prop where
  | root {c : CrateId} : c ∈ roots → confinedToWorkspace c → ConfinedReach g roots c
  | edge {p c : CrateId} : ConfinedReach g roots p → c ∈ g p → confinedToWorkspace c →
      ConfinedReach g roots c

theorem scope_sound (h : c ∈ resolveConfinedScope g roots n) : ConfinedReach g roots c := by
  unfold resolveConfinedScope at h
  induction n generalizing c with
  | zero => simp [resolveClosure] at h
  | succ n ih =>
    rw [resolveClosure, mem_expand] at h
    rcases h with old | root | ⟨p, hp, edge⟩
    · exact ih old
    · obtain ⟨hr, hc⟩ := List.mem_filter.mp root
      exact .root hr hc
    · obtain ⟨he, hc⟩ := List.mem_filter.mp edge
      exact .edge (ih hp) he hc

theorem scope_complete (graph : FiniteGraph g roots) (fuel : graph.nodeCount ≤ n)
    (h : ConfinedReach g roots c) : c ∈ resolveConfinedScope g roots n := by
  induction h with
  | root hr hc =>
    have pos : 0 < graph.nodeCount := List.length_pos_of_mem (graph.initial hr)
    exact root_inclusion hr hc (Nat.le_trans pos fuel)
  | edge _ he hc ih =>
    rw [← scope_fixpoint graph fuel]
    exact dependency_inclusion ih he hc

theorem scope_iff (graph : FiniteGraph g roots) (fuel : graph.nodeCount ≤ n) :
    c ∈ resolveConfinedScope g roots n ↔ ConfinedReach g roots c :=
  ⟨scope_sound, scope_complete graph fuel⟩

structure Scope where
  deps : DepGraph
  roots : List CrateId
  fuel : Nat
  fnOf : CrateId → List FuncId

abbrev Resolver := DepGraph → List CrateId → Nat → List CrateId

def functionsOf (scope : Scope) (crates : List CrateId) : List FuncId :=
  (crates.flatMap scope.fnOf).eraseDups

def enumerate (resolve : Resolver) (scope : Scope) : List FuncId :=
  functionsOf scope (resolve scope.deps scope.roots scope.fuel)

def auditFunctions : Scope → List FuncId := enumerate resolveConfinedScope

def verifyFunctions : Scope → List FuncId := enumerate resolveConfinedScope

def rootOnlyResolver : Resolver := fun _ roots _ => roots.filter confinedToWorkspace

def untrimmedResolver : Resolver := resolveClosure

theorem enumerate_mem (resolve : Resolver) (scope : Scope) (f : FuncId) :
    f ∈ enumerate resolve scope ↔
      ∃ p ∈ resolve scope.deps scope.roots scope.fuel, f ∈ scope.fnOf p := by
  rw [enumerate, functionsOf, List.mem_eraseDups, List.mem_flatMap]

theorem enumerate_agree_iff (r₁ r₂ : Resolver) (deps : DepGraph) (roots : List CrateId)
    (fuel : Nat) :
    (∀ fnOf f, f ∈ enumerate r₁ ⟨deps, roots, fuel, fnOf⟩ ↔
        f ∈ enumerate r₂ ⟨deps, roots, fuel, fnOf⟩) ↔
      ∀ c, c ∈ r₁ deps roots fuel ↔ c ∈ r₂ deps roots fuel := by
  constructor
  · intro h c
    have probe := h (fun p => [(p, "")]) (c, "")
    simp only [enumerate_mem, List.mem_singleton, Prod.mk.injEq, and_true] at probe
    simpa using probe
  · intro h fnOf f
    simp only [enumerate_mem, h]

theorem audit_verify_agreement (scope : Scope) :
    auditFunctions scope = verifyFunctions scope := rfl

theorem audit_verify_membership (scope : Scope) (f : FuncId) :
    f ∈ auditFunctions scope ↔ f ∈ verifyFunctions scope :=
  (enumerate_agree_iff resolveConfinedScope resolveConfinedScope scope.deps scope.roots
    scope.fuel).mpr (fun _ => Iff.rfl) scope.fnOf f

theorem audit_coverage (scope : Scope) (f : FuncId) :
    f ∈ auditFunctions scope ↔
      ∃ c, ConfinedReach scope.deps scope.roots c ∧ c ∈ resolveConfinedScope scope.deps
        scope.roots scope.fuel ∧ f ∈ scope.fnOf c := by
  rw [auditFunctions, enumerate_mem]
  exact ⟨fun ⟨c, hc, hf⟩ => ⟨c, scope_sound hc, hc, hf⟩, fun ⟨c, _, hc, hf⟩ => ⟨c, hc, hf⟩⟩

theorem verify_nodup (scope : Scope) : (verifyFunctions scope).Nodup :=
  Binding.eraseDups_nodup _

private def entry : CrateId := ⟨["entry"]⟩
private def middle : CrateId := ⟨["middle"]⟩
private def sibling : CrateId := ⟨["sibling"]⟩
private def outside : CrateId := ⟨["..", "outside"]⟩

private def exampleScope : Scope where
  deps p := if p = entry then [middle, outside] else if p = middle then [sibling] else []
  roots := [entry]
  fuel := 3
  fnOf p := [(p, "run")]

theorem transitive_sibling_witness :
    sibling ∉ resolveConfinedScope exampleScope.deps [entry] 2 ∧
    (sibling, "run") ∉ enumerate rootOnlyResolver exampleScope ∧
    (sibling, "run") ∈ verifyFunctions exampleScope ∧
    (sibling, "run") ∈ enumerate untrimmedResolver exampleScope := by
  decide +kernel

theorem escape_rejection_witness :
    outside ∈ exampleScope.deps entry ∧
    outside ∉ resolveConfinedScope exampleScope.deps [entry] 3 ∧
    (outside, "run") ∈ enumerate untrimmedResolver exampleScope ∧
    (outside, "run") ∉ verifyFunctions exampleScope := by
  decide +kernel

private def cycleEdges (p : CrateId) : List CrateId :=
  if p = entry then [middle] else if p = middle then [entry] else []

theorem cycle_fixpoint_witness :
    resolveConfinedScope cycleEdges [entry] 1 = [entry] ∧
    resolveConfinedScope cycleEdges [entry] 2 = [entry, middle] ∧
    resolveConfinedScope cycleEdges [entry] 3 = [entry, middle] := by
  decide +kernel

theorem uncoupled_separation :
    (¬ ∀ c, c ∈ rootOnlyResolver exampleScope.deps exampleScope.roots exampleScope.fuel ↔
        c ∈ resolveConfinedScope exampleScope.deps exampleScope.roots exampleScope.fuel) ∧
    (¬ ∀ c, c ∈ untrimmedResolver exampleScope.deps exampleScope.roots exampleScope.fuel ↔
        c ∈ resolveConfinedScope exampleScope.deps exampleScope.roots exampleScope.fuel) ∧
    enumerate rootOnlyResolver exampleScope ≠ enumerate untrimmedResolver exampleScope := by
  refine ⟨fun h => ?_, fun h => ?_, by decide +kernel⟩
  · exact absurd ((h sibling).mpr (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h outside).mp (by decide +kernel)) (by decide +kernel)

theorem multi_hop_reach : ConfinedReach exampleScope.deps exampleScope.roots sibling :=
  .edge (p := middle) (.edge (p := entry) (.root (by decide) (by decide)) (by decide)
    (by decide)) (by decide) (by decide)

theorem escape_unreachable : ¬ ConfinedReach exampleScope.deps exampleScope.roots outside := by
  intro h
  cases h <;> rename_i hc <;> exact absurd hc (by decide)

private def cycleGraph : FiniteGraph cycleEdges [entry] where
  nodes := [entry, middle]
  distinct := by decide
  initial := by decide
  closed := by decide

theorem cycle_reach_iff (c : CrateId) :
    c ∈ resolveConfinedScope cycleEdges [entry] 2 ↔ ConfinedReach cycleEdges [entry] c :=
  scope_iff cycleGraph (Nat.le_refl _)

end Proofseam.Scope
