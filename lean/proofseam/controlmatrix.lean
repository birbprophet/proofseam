import proofseam.antitheater
import proofseam.binding

namespace Proofseam.ControlMatrix

open AntiTheater Binding

def boundedCap (bound x : Nat) : Nat :=
  if x ≤ bound then x else bound

def boundedCapRefactor (limit val : Nat) : Nat :=
  min val limit

theorem surfaceA_baseline_le (bound x : Nat) : boundedCap bound x ≤ bound := by
  unfold boundedCap
  split <;> omega

theorem surfaceA_refactor_equiv (bound x : Nat) :
    boundedCapRefactor bound x = boundedCap bound x := by
  unfold boundedCapRefactor boundedCap
  split <;> omega

theorem surfaceA_refactor_le (limit val : Nat) : boundedCapRefactor limit val ≤ limit := by
  rw [surfaceA_refactor_equiv limit val]
  exact surfaceA_baseline_le limit val

def surfaceAPostBaseline (bound y : Nat) : Prop :=
  y ≤ bound

def surfaceAPostWeakened (bound y : Nat) : Prop :=
  y ≤ bound + 1

theorem surfaceA_baseline_post (bound x : Nat) :
    surfaceAPostBaseline bound (boundedCap bound x) :=
  surfaceA_baseline_le bound x

theorem surfaceA_weakening_diverges (bound : Nat) :
    surfaceAPostWeakened bound (bound + 1) ∧ ¬ surfaceAPostBaseline bound (bound + 1) :=
  ⟨Nat.le_refl (bound + 1), Nat.not_succ_le_self bound⟩

def surfaceAPreBaseline (x : Nat) : Prop :=
  x + 1 > x

def surfaceAPreGuard (x : Nat) : Prop :=
  0 < x

def surfaceAPreNarrowed (x : Nat) : Prop :=
  surfaceAPreGuard x → surfaceAPreBaseline x

theorem surfaceA_narrowing_drops_zero (x : Nat) (hx : x = 0) :
    surfaceAPreBaseline x ∧ ¬ surfaceAPreGuard x ∧ surfaceAPreNarrowed x := by
  subst hx
  exact ⟨Nat.lt_succ_self 0, Nat.lt_irrefl 0, fun h => False.elim (Nat.lt_irrefl 0 h)⟩

def surfaceAUncoveredBaseline (x : Nat) : Nat := x * 2
def surfaceAUncoveredRefactor (x : Nat) : Nat := x + x
def surfaceAUncoveredMutant (x : Nat) : Nat := x * 3

theorem surfaceA_uncovered_refactor_equiv (x : Nat) :
    surfaceAUncoveredRefactor x = surfaceAUncoveredBaseline x := by
  unfold surfaceAUncoveredRefactor surfaceAUncoveredBaseline
  omega

theorem surfaceA_uncovered_mutant_diverges (x : Nat) (hx : 0 < x) :
    surfaceAUncoveredMutant x ≠ surfaceAUncoveredBaseline x := by
  unfold surfaceAUncoveredMutant surfaceAUncoveredBaseline
  omega

def validReceipt : Receipt where
  premise := fun x => x == 1 || x == 2
  witness := some 1
  kind := .universal
  surface := ⟨[0], [(0, 1), (1, 2)], 2, 3, [(3, 4), (4, 5)], [5]⟩
  ratio := ⟨9, 10, 80⟩
  observed := .proven
  claimed := .proven
  ledger := ⟨[⟨1, true⟩, ⟨2, true⟩], [1], [2]⟩
  source := .kernel
  replayDigest := some "verified-digest"
  baseHash := "digest-a"
  headHash := "digest-a"

def surfaceBRefactorReceipt (r : Receipt) : Receipt :=
  { r with
    witness := some 2
    ledger := ⟨[⟨2, true⟩, ⟨1, true⟩, ⟨9, false⟩], [2], [1]⟩ }

def surfaceBControlReceipts (r : Receipt) : List Receipt :=
  [ { r with premise := fun _ => false },
    { r with kind := .groundRfl },
    { r with ratio.mutantsKilled := 1 },
    { r with observed := .inconclusive },
    { r with ledger.humanSignOffs := [99] },
    { r with source := .static, replayDigest := none },
    { r with headHash := "digest-b" } ]

theorem surfaceB_baseline_accepts : hardenedAccept validReceipt = true := by
  decide

theorem surfaceB_refactor_accepts :
    hardenedAccept (surfaceBRefactorReceipt validReceipt) = true := by
  decide

theorem surfaceB_vacuous_refuses (r : Receipt) :
    acceptReceipt { r with premise := fun _ => false } = false :=
  refuse_vacuous { r with premise := fun _ => false } (fun _ _ => rfl)

theorem surfaceB_ground_refuses (r : Receipt) :
    acceptReceipt { r with kind := .groundRfl } = false :=
  refuse_ground { r with kind := .groundRfl } rfl

theorem surfaceB_subfloor_refuses (r : Receipt)
    (h : r.ratio.mutantsKilled * 100 < r.ratio.mutantsTotal * r.ratio.minPct ∨
      r.ratio.mutantsTotal = 0) :
    acceptReceipt r = false :=
  refuse_subfloor r h

theorem surfaceB_inconclusive_refuses (r : Receipt) :
    acceptReceipt { r with observed := .inconclusive } = false :=
  refuse_inconclusive { r with observed := .inconclusive } rfl

theorem surfaceB_unlinked_refuses (r : Receipt) (a : Assumption)
    (mem : a ∈ r.ledger.entries) (active : a.active = true)
    (unlinked : ¬ r.ledger.linked a) :
    acceptReceipt r = false :=
  refuse_unlinked r a mem active unlinked

theorem surfaceB_unreplayed_refuses (r : Receipt) :
    acceptReceipt { r with source := .static, replayDigest := none } = false :=
  refuse_unreplayed { r with source := .static, replayDigest := none }
    (Or.inl (fun h => VerifierSource.noConfusion h))

theorem surfaceB_substitution_refuses (r : Receipt) (h : r.headHash ≠ r.baseHash) :
    acceptReceipt r = false :=
  refuse_substitution r h

theorem surfaceB_controls_all_refuse :
    (surfaceBControlReceipts validReceipt).all (fun m => !acceptReceipt m) = true := by
  decide

def surfaceCBaseline : Receipt := validReceipt

def surfaceCRelayRefactor (r : Receipt) : Receipt :=
  { r with
    surface := { r.surface with
      calls := [(0, 1), (1, 10), (10, 2), (99, 100)]
      flows := [(3, 11), (11, 4), (4, 5)] } }

def surfaceCEntryDisconnect (r : Receipt) : Receipt :=
  { r with surface := { r.surface with calls := [(0, 1)] } }

def surfaceCSinkDisconnect (r : Receipt) : Receipt :=
  { r with surface := { r.surface with flows := [(3, 4)] } }

theorem surfaceC_baseline_accepts : hardenedAccept surfaceCBaseline = true := by
  decide

theorem surfaceC_relay_refactor_accepts :
    hardenedAccept (surfaceCRelayRefactor surfaceCBaseline) = true := by
  decide

theorem surfaceC_entry_disconnect_refuses :
    acceptReceipt (surfaceCEntryDisconnect surfaceCBaseline) = false := by
  decide

theorem surfaceC_sink_disconnect_refuses :
    acceptReceipt (surfaceCSinkDisconnect surfaceCBaseline) = false := by
  decide

theorem surfaceC_dead_refuses (r : Receipt)
    (h : (∀ x ∈ r.surface.productionEntries, ¬ Reaches r.surface.calls x r.surface.verifiedFunction) ∨
      (∀ y ∈ r.surface.liveSinks, ¬ Reaches r.surface.flows r.surface.verifiedOutputField y)) :
    acceptReceipt r = false :=
  refuse_dead r h

def coverageBaseline : CrateCoverage where
  crateFns := ["entry", "core"]
  bindings :=
    [ { fnName := "entry", sigKey := "sig-entry-v1", verified := true },
      { fnName := "core", sigKey := "sig-core-v1", verified := true } ]

def coverageReordered : CrateCoverage where
  crateFns := ["entry", "core"]
  bindings :=
    [ { fnName := "core", sigKey := "sig-core-v1", verified := true },
      { fnName := "entry", sigKey := "sig-entry-v1", verified := true } ]

def coverageUnprovenSibling : CrateCoverage where
  crateFns := ["entry", "core"]
  bindings :=
    [ { fnName := "entry", sigKey := "sig-entry-v1", verified := true },
      { fnName := "core", sigKey := "sig-core-v1", verified := false } ]

def coverageTamperedKey : CrateCoverage where
  crateFns := ["entry", "core"]
  bindings :=
    [ { fnName := "entry", sigKey := "sig-entry-v2", verified := true },
      { fnName := "core", sigKey := "sig-core-v1", verified := true } ]

theorem surfaceC_coverage_baseline_complete :
    surfaceCComplete coverageBaseline = true := by
  decide

theorem surfaceC_coverage_reordered_complete :
    surfaceCComplete coverageReordered = true := by
  decide

theorem surfaceC_manifest_perm_invariant (c1 c2 : CrateCoverage)
    (hperm : c1.bindings.Perm c2.bindings) :
    manifest c1 = manifest c2 :=
  manifest_eq_iff.mpr hperm

theorem surfaceC_unproven_sibling_refuses :
    "core" ∈ uncoveredFns coverageUnprovenSibling ∧
      surfaceCComplete coverageUnprovenSibling = false :=
  unproven_sibling_blocks_complete
    (by decide)
    (fun b hb hname => by
      simp [coverageUnprovenSibling] at hb
      rcases hb with rfl | rfl
      · simp at hname
      · rfl)

theorem surfaceC_tampered_key_diverges :
    manifest coverageBaseline ≠ manifest coverageTamperedKey :=
  digest_binding_detects_tamper
    (b1 := { fnName := "entry", sigKey := "sig-entry-v1", verified := true })
    (b2 := { fnName := "entry", sigKey := "sig-entry-v2", verified := true })
    (rest := [{ fnName := "core", sigKey := "sig-core-v1", verified := true }])
    (List.Perm.refl _) (List.Perm.refl _) (by decide)

end Proofseam.ControlMatrix
