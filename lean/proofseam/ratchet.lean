namespace Proofseam.Ratchet

def ratchetUpdate (baseline currentUnsealed : List String) : List String :=
  baseline.filter fun f => decide (f ∈ currentUnsealed)

def ratchetGate (baseline currentUnsealed : List String) : Bool :=
  currentUnsealed.all fun f => decide (f ∈ baseline)

theorem ratchetUpdate_subset_baseline (b u : List String) :
    ∀ f, f ∈ ratchetUpdate b u → f ∈ b := by
  intro f hf
  exact (List.mem_filter.mp hf).1

theorem ratchetUpdate_subset_current (b u : List String) :
    ∀ f, f ∈ ratchetUpdate b u → f ∈ u := by
  intro f hf
  exact of_decide_eq_true (List.mem_filter.mp hf).2

theorem ratchetUpdate_idempotent (b u : List String) :
    ratchetUpdate (ratchetUpdate b u) u = ratchetUpdate b u := by
  simp [ratchetUpdate, List.filter_filter]

theorem mem_ratchetUpdate_iff (f : String) (b u : List String) :
    f ∈ ratchetUpdate b u ↔ f ∈ b ∧ f ∈ u := by
  simp [ratchetUpdate]

theorem ratchetGate_eq_true_iff (b u : List String) :
    ratchetGate b u = true ↔ ∀ f, f ∈ u → f ∈ b := by
  simp [ratchetGate]

theorem ratchetGate_rejects_new_unsealed {b u : List String} {f : String}
    (hf : f ∈ u) (hnew : f ∉ b) : ratchetGate b u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hnew (of_decide_eq_true (List.all_eq_true.mp h f hf))

theorem ratchetGate_rejects_regression_after_seal (b : List String) {u1 u2 : List String}
    {f : String} (hsealed : f ∉ u1) (hf : f ∈ u2) :
    ratchetGate (ratchetUpdate b u1) u2 = false :=
  ratchetGate_rejects_new_unsealed hf fun h => hsealed (ratchetUpdate_subset_current b u1 f h)

inductive EffectTag where
  | pure | floatArith | unsafeCode | ambientIO | uninspected
deriving DecidableEq, Repr

def tagOf (tags : List (String × EffectTag)) (m : String) : EffectTag :=
  (tags.lookup m).getD .uninspected

abbrev ImportGraph := List (String × List String)

def isImpure (allow : List String) (tagOf : String → EffectTag) (m : String) : Bool :=
  decide (m ∉ allow ∧ tagOf m ≠ .pure)

inductive ImportsReach (g : ImportGraph) : String → String → Prop where
  | refl (r : String) : ImportsReach g r r
  | step {r a m : String} {deps : List String} :
      ImportsReach g r a → (a, deps) ∈ g → m ∈ deps → ImportsReach g r m

private def pending (g : ImportGraph) (seen : List String) : ImportGraph :=
  g.filter fun row => decide (row.1 ∉ seen)

private def expand (g : ImportGraph) (seen : List String) : List String :=
  (seen ++ g.flatMap fun row => if row.1 ∈ seen then row.2 else []).eraseDups

private def collect : Nat → ImportGraph → List String → List String
  | 0, _, seen => seen
  | fuel + 1, g, seen =>
    let rest := pending g seen
    if rest.length < g.length then collect fuel rest (expand g seen) else seen

def reachableMods (g : ImportGraph) (roots : List String) : List String :=
  collect (g.length + 1) g roots

private theorem collect_closed (fuel : Nat) (g : ImportGraph) (seen : List String)
    (bound : g.length ≤ fuel) :
    seen ⊆ collect fuel g seen ∧
    ∀ a deps, (a, deps) ∈ g → a ∈ collect fuel g seen → deps ⊆ collect fuel g seen := by
  induction fuel generalizing g seen with
  | zero =>
    have h : g = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h, collect]
  | succ fuel ih =>
    rw [collect]
    split
    · rename_i smaller
      obtain ⟨keep, closed⟩ := ih (pending g seen) (expand g seen) (by omega)
      constructor
      · intro m hm
        apply keep
        simp [expand, hm]
      · intro a deps edge ha
        by_cases active : a ∈ seen
        · intro m hm
          apply keep
          simp only [expand, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
          exact .inr ⟨(a, deps), edge, by simpa [active] using hm⟩
        · exact closed a deps (by simp [pending, edge, active]) ha
    · rename_i done
      have eq : pending g seen = g := List.filter_sublist.eq_of_length_le (Nat.le_of_not_lt done)
      refine ⟨List.Subset.refl _, ?_⟩
      intro a deps edge ha
      have h := List.filter_eq_self.mp eq (a, deps) edge
      simp [ha] at h

private theorem reachable_from_root {g : ImportGraph} {r m : String}
    (path : ImportsReach g r m) {roots : List String} (hr : r ∈ roots) :
    m ∈ reachableMods g roots := by
  obtain ⟨keep, closed⟩ := collect_closed (g.length + 1) g roots (by omega)
  induction path with
  | refl => exact keep hr
  | step _ edge hm ih => exact closed _ _ edge ih hm

theorem reachableMods_complete_on_graph {g : ImportGraph} {r m : String}
    (path : ImportsReach g r m) : m ∈ reachableMods g [r] :=
  reachable_from_root path (by simp)

def seamDepsCheck (g : ImportGraph) (allow : List String) (tagOf : String → EffectTag)
    (roots : List String) : Bool :=
  (reachableMods g roots).all fun m => !isImpure allow tagOf m

theorem seamDepsCheck_sound {g : ImportGraph} {allow roots : List String}
    {tagOf : String → EffectTag} (ok : seamDepsCheck g allow tagOf roots = true)
    {r m : String} (hr : r ∈ roots) (path : ImportsReach g r m) :
    m ∈ allow ∨ tagOf m = .pure := by
  have h := List.all_eq_true.mp ok m (reachable_from_root path hr)
  by_cases ha : m ∈ allow
  · exact .inl ha
  · right
    simpa [isImpure, ha] using h

theorem uninspected_fails_closed {g : ImportGraph} {allow roots : List String}
    {tagOf : String → EffectTag} {r m : String} (hr : r ∈ roots) (path : ImportsReach g r m)
    (outside : m ∉ allow) (unknown : tagOf m = .uninspected) :
    seamDepsCheck g allow tagOf roots = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (seamDepsCheck_sound ok hr path).resolve_left outside
  simp [unknown] at h

private theorem collect_sound (roots : List String) (g : ImportGraph) (fuel : Nat) :
    ∀ (g' : ImportGraph) (seen : List String), (∀ row ∈ g', row ∈ g) →
      (∀ m ∈ seen, ∃ r ∈ roots, ImportsReach g r m) →
      ∀ m ∈ collect fuel g' seen, ∃ r ∈ roots, ImportsReach g r m := by
  induction fuel with
  | zero => intro _ _ _ hs m hm; exact hs m hm
  | succ fuel ih =>
    intro g' seen sub hs m hm
    rw [collect] at hm
    split at hm
    · refine ih (pending g' seen) (expand g' seen)
        (fun row h => sub row (List.mem_filter.mp h).1) ?_ m hm
      intro x hx
      simp only [expand, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hx
      rcases hx with hx | ⟨row, hrow, hx⟩
      · exact hs x hx
      · by_cases active : row.1 ∈ seen
        · simp only [active, ↓reduceIte] at hx
          obtain ⟨r, hr, path⟩ := hs row.1 active
          exact ⟨r, hr, .step path (sub row hrow) hx⟩
        · simp [active] at hx
    · exact hs m hm

theorem reachableMods_sound {g : ImportGraph} {roots : List String} {m : String}
    (hm : m ∈ reachableMods g roots) : ∃ r ∈ roots, ImportsReach g r m :=
  collect_sound roots g (g.length + 1) g roots (fun _ h => h)
    (fun x hx => ⟨x, hx, .refl x⟩) m hm

theorem seamDepsCheck_eq_true_iff {g : ImportGraph} {allow roots : List String}
    {tagOf : String → EffectTag} :
    seamDepsCheck g allow tagOf roots = true ↔
      ∀ r ∈ roots, ∀ m, ImportsReach g r m → m ∈ allow ∨ tagOf m = .pure := by
  constructor
  · intro ok r hr m path
    exact seamDepsCheck_sound ok hr path
  · intro h
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨r, hr, path⟩ := reachableMods_sound hm
    rcases h r hr m path with ha | hp
    · simp [isImpure, ha]
    · simp [isImpure, hp]

theorem ratchet_liveness_witness :
    ratchetUpdate ["x", "y"] ["y", "z"] = ["y"] ∧
    ratchetGate ["x", "y"] ["x"] = true ∧
    seamDepsCheck [("A", ["B"]), ("B", ["A"])] [] (tagOf [("A", .pure), ("B", .pure)]) ["A"] =
      true ∧
    seamDepsCheck [("A", ["B"]), ("B", ["C"]), ("C", [])] ["C"]
      (tagOf [("A", .pure), ("B", .pure), ("C", .floatArith)]) ["A"] = true := by
  decide

def directDepsCheck (g : ImportGraph) (allow : List String) (tagOf : String → EffectTag)
    (roots : List String) : Bool :=
  (expand g roots).all fun m => !isImpure allow tagOf m

theorem two_hop_reexport_separation :
    let g : ImportGraph := [("A", ["B"]), ("B", ["C"]), ("C", [])]
    let tags := tagOf [("A", .pure), ("B", .pure), ("C", .floatArith)]
    directDepsCheck g [] tags ["A"] = true ∧ seamDepsCheck g [] tags ["A"] = false := by
  decide

end Proofseam.Ratchet
