namespace Proofseam.AntiTheater

inductive TheoremKind where | universal | groundRfl
deriving DecidableEq, Repr

inductive SurfaceStatus where | proven | assumed | unverified | inconclusive
deriving DecidableEq, Repr

inductive VerifierSource where | kernel | static
deriving DecidableEq, Repr

abbrev Graph := List (Nat × Nat)

inductive Reaches (edges : Graph) : Nat → Nat → Prop where
  | here (x : Nat) : Reaches edges x x
  | step {x y z : Nat} : (x, y) ∈ edges → Reaches edges y z → Reaches edges x z

def search (edges : Graph) (target : Nat) : Nat → Nat → Bool
  | 0, x => x == target
  | n + 1, x => x == target || edges.any fun e =>
      e.1 == x && search edges target n e.2

theorem search_sound (edges : Graph) (target n x : Nat)
    (h : search edges target n x = true) : Reaches edges x target := by
  induction n generalizing x with
  | zero =>
    simp only [search, beq_iff_eq] at h
    exact h ▸ Reaches.here x
  | succ n ih =>
    simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain h | ⟨⟨a, b⟩, edge, rfl, rest⟩ := h
    · exact h ▸ Reaches.here x
    · exact .step edge (ih b rest)

theorem Reaches.leaves {edges : Graph} {x y : Nat} (path : Reaches edges x y) (distinct : x ≠ y) :
    ∃ z, (x, z) ∈ edges ∧ Reaches edges z y := by
  cases path with
  | here => exact absurd rfl distinct
  | step edge rest => exact ⟨_, edge, rest⟩

structure SurfaceC where
  productionEntries : List Nat
  calls : Graph
  verifiedFunction : Nat
  verifiedOutputField : Nat
  flows : Graph
  liveSinks : List Nat
deriving Repr

def SurfaceC.live (s : SurfaceC) : Bool :=
  (s.productionEntries.any fun x =>
    x != s.verifiedFunction && search s.calls s.verifiedFunction s.calls.length x) &&
  (s.liveSinks.any fun y =>
    y != s.verifiedOutputField && search s.flows y s.flows.length s.verifiedOutputField)

def SurfaceC.reachable (s : SurfaceC) : Prop :=
  (∃ x ∈ s.productionEntries, x ≠ s.verifiedFunction ∧ Reaches s.calls x s.verifiedFunction) ∧
  (∃ y ∈ s.liveSinks, y ≠ s.verifiedOutputField ∧ Reaches s.flows s.verifiedOutputField y)

structure KillRatio where
  mutantsKilled : Nat
  mutantsTotal : Nat
  minPct : Nat
deriving Repr

abbrev KillRatio.meetsFloor (k : KillRatio) : Prop :=
  0 < k.mutantsTotal ∧ k.mutantsKilled ≤ k.mutantsTotal ∧
  k.mutantsTotal * k.minPct ≤ k.mutantsKilled * 100

structure Assumption where
  id : Nat
  active : Bool
deriving Repr

structure AssumptionsLedger where
  entries : List Assumption
  differentialWitnesses : List Nat
  humanSignOffs : List Nat
deriving Repr

abbrev AssumptionsLedger.linked (l : AssumptionsLedger) (a : Assumption) : Prop :=
  a.id ∈ l.differentialWitnesses ∨ a.id ∈ l.humanSignOffs

def AssumptionsLedger.closed (l : AssumptionsLedger) : Prop :=
  ∀ a ∈ l.entries, a.active = true → l.linked a

structure Receipt where
  premise : Nat → Bool
  witness : Option Nat
  kind : TheoremKind
  surface : SurfaceC
  ratio : KillRatio
  observed : SurfaceStatus
  claimed : SurfaceStatus
  ledger : AssumptionsLedger
  source : VerifierSource
  replayDigest : Option String
  baseHash : String
  headHash : String

abbrev ReceiptGate := Receipt → Bool

def ReceiptGate.both (g h : ReceiptGate) : ReceiptGate := fun r => g r && h r

def naiveAccept (r : Receipt) : Bool :=
  decide (r.claimed = .proven ∧ 0 < r.ratio.mutantsKilled)

def theoremGate (r : Receipt) : Bool :=
  r.witness.any r.premise && decide (r.kind = .universal)

def surfaceGate (r : Receipt) : Bool :=
  r.surface.live && decide r.ratio.meetsFloor

def evidenceGate (r : Receipt) : Bool :=
  decide (r.observed = .proven) &&
  r.ledger.entries.all fun a => decide (a.active = true → r.ledger.linked a)

def replayGate (r : Receipt) : Bool :=
  decide (r.source = .kernel) && r.replayDigest.any (· != "") &&
  decide (r.headHash = r.baseHash)

def acceptReceipt : ReceiptGate :=
  ReceiptGate.both naiveAccept
    (ReceiptGate.both (ReceiptGate.both theoremGate surfaceGate)
      (ReceiptGate.both evidenceGate replayGate))

def hardenedAccept (r : Receipt) : Bool := acceptReceipt r

theorem hardenedAccept_sound (r : Receipt) (h : hardenedAccept r = true) :
    (∃ x, r.witness = some x ∧ r.premise x = true) ∧
    r.kind = .universal ∧
    r.surface.reachable ∧
    r.ratio.meetsFloor ∧
    (r.claimed = .proven ∧ r.observed = .proven) ∧
    r.ledger.closed ∧
    (r.source = .kernel ∧ ∃ d, r.replayDigest = some d ∧ d ≠ "") ∧
    r.headHash = r.baseHash := by
  simp only [hardenedAccept, acceptReceipt, ReceiptGate.both, naiveAccept, theoremGate,
    surfaceGate, SurfaceC.live, evidenceGate, replayGate, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Option.any_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨claim, _⟩, ⟨⟨w, kind⟩, ⟨⟨x, entry, apart, calls⟩, y, sink, away, flows⟩, floor⟩,
    ⟨status, ledger⟩, ⟨source, digest⟩, hashes⟩ := h
  exact ⟨w, kind, ⟨⟨x, entry, apart, search_sound _ _ _ _ calls⟩,
    ⟨y, sink, away, search_sound _ _ _ _ flows⟩⟩, floor, ⟨claim, status⟩,
    ledger, ⟨source, digest⟩, hashes⟩

theorem refuse_vacuous (r : Receipt)
    (h : ∀ x, r.witness = some x → r.premise x = false) : acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨⟨x, hx, sat⟩, _⟩ := hardenedAccept_sound r ok
  exact Bool.noConfusion (sat.symm.trans (h x hx))

theorem refuse_ground (r : Receipt) (h : r.kind = .groundRfl) : acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, kind, _⟩ := hardenedAccept_sound r ok
  exact TheoremKind.noConfusion (kind.symm.trans h)

theorem refuse_dead (r : Receipt)
    (h : (∀ x ∈ r.surface.productionEntries, ¬ Reaches r.surface.calls x r.surface.verifiedFunction) ∨
      (∀ y ∈ r.surface.liveSinks, ¬ Reaches r.surface.flows r.surface.verifiedOutputField y)) :
    acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, ⟨⟨x, entry, _, calls⟩, y, sink, _, flows⟩, _⟩ := hardenedAccept_sound r ok
  exact h.elim (fun f => f x entry calls) (fun f => f y sink flows)

theorem refuse_reflexive (r : Receipt)
    (h : (∀ x ∈ r.surface.productionEntries, x = r.surface.verifiedFunction) ∨
      (∀ y ∈ r.surface.liveSinks, y = r.surface.verifiedOutputField)) :
    acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, ⟨⟨x, entry, apart, _⟩, y, sink, away, _⟩, _⟩ := hardenedAccept_sound r ok
  exact h.elim (fun f => apart (f x entry)) (fun f => away (f y sink))

theorem accepted_surface_has_edges (r : Receipt) (h : hardenedAccept r = true) :
    (∃ e ∈ r.surface.calls, e.1 ∈ r.surface.productionEntries) ∧
    (∃ e ∈ r.surface.flows, e.1 = r.surface.verifiedOutputField) := by
  obtain ⟨_, _, ⟨⟨x, entry, apart, calls⟩, y, _, away, flows⟩, _⟩ := hardenedAccept_sound r h
  obtain ⟨z, edge, _⟩ := calls.leaves apart
  obtain ⟨w, flow, _⟩ := flows.leaves away.symm
  exact ⟨⟨(x, z), edge, entry⟩, ⟨(r.surface.verifiedOutputField, w), flow, rfl⟩⟩

theorem refuse_subfloor (r : Receipt)
    (h : r.ratio.mutantsKilled * 100 < r.ratio.mutantsTotal * r.ratio.minPct ∨
      r.ratio.mutantsTotal = 0) : acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, _, ⟨pos, _, floor⟩, _⟩ := hardenedAccept_sound r ok
  exact h.elim (Nat.not_lt_of_ge floor) (Nat.ne_of_gt pos)

theorem refuse_inconclusive (r : Receipt) (h : r.observed = .inconclusive) :
    acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, _, _, ⟨_, status⟩, _⟩ := hardenedAccept_sound r ok
  exact SurfaceStatus.noConfusion (status.symm.trans h)

theorem refuse_unlinked (r : Receipt) (a : Assumption) (mem : a ∈ r.ledger.entries)
    (active : a.active = true) (h : ¬ r.ledger.linked a) : acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, _, _, _, closed, _⟩ := hardenedAccept_sound r ok
  exact h (closed a mem active)

theorem refuse_unreplayed (r : Receipt)
    (h : r.source ≠ .kernel ∨ r.replayDigest = none ∨ r.replayDigest = some "") :
    acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, _, _, _, _, ⟨kernel, d, digest, valid⟩, _⟩ := hardenedAccept_sound r ok
  obtain source | missing | empty := h
  · exact source kernel
  · cases digest.symm.trans missing
  · exact valid (Option.some.inj (digest.symm.trans empty))

theorem refuse_substitution (r : Receipt) (h : r.headHash ≠ r.baseHash) :
    acceptReceipt r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, _, _, _, _, _, hashes⟩ := hardenedAccept_sound r ok
  exact h hashes

private def baseline : Receipt where
  premise := fun x => x == 1
  witness := some 1
  kind := .universal
  surface := ⟨[0], [(0, 1), (1, 2)], 2, 3, [(3, 4), (4, 5)], [5]⟩
  ratio := ⟨8, 10, 80⟩
  observed := .proven
  claimed := .proven
  ledger := ⟨[⟨1, true⟩, ⟨2, true⟩], [1], [2]⟩
  source := .kernel
  replayDigest := some "abc"
  baseHash := "123"
  headHash := "123"

example : hardenedAccept baseline = true := rfl

theorem sep_1 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with premise := fun _ => false }, rfl, rfl⟩

theorem sep_2 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with kind := .groundRfl }, rfl, rfl⟩

theorem sep_3 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with surface.flows := [(3, 4)] }, rfl, rfl⟩

theorem sep_4 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with ratio.mutantsKilled := 1 }, rfl, rfl⟩

theorem sep_5 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with observed := .inconclusive }, rfl, rfl⟩

theorem sep_6 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with ledger.humanSignOffs := [3] }, rfl, rfl⟩

theorem sep_7 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with source := .static, replayDigest := none }, rfl, rfl⟩

theorem sep_8 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with headHash := "456" }, rfl, rfl⟩

theorem sep_9 : ∃ r, naiveAccept r = true ∧ hardenedAccept r = false :=
  ⟨{ baseline with surface := ⟨[2], [(2, 2)], 2, 3, [(3, 3)], [3]⟩ }, rfl, rfl⟩

end Proofseam.AntiTheater
