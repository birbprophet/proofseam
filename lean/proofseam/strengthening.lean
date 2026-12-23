import proofseam.antitheater
import proofseam.bindingcomp
import proofseam.witnesssound

namespace Proofseam.Strengthening

open AntiTheater

def check1 (r : Receipt) := r.witness.any r.premise
def check2 (r : Receipt) := decide (r.kind = .universal)
def check3 (r : Receipt) := r.surface.live
def check4 (r : Receipt) := decide (0 < r.ratio.mutantsKilled) && decide r.ratio.meetsFloor
def check5 (r : Receipt) := decide (r.claimed = .proven) && decide (r.observed = .proven)
def check6 (r : Receipt) :=
  r.ledger.entries.all fun a => decide (a.active = true → r.ledger.linked a)
def check7 (r : Receipt) := decide (r.source = .kernel) && r.replayDigest.any (· != "")
def check8 (r : Receipt) := decide (r.headHash = r.baseHash)

theorem acceptReceipt_eq_all8 (r : Receipt) :
    acceptReceipt r = (check1 r && check2 r && check3 r && check4 r &&
      check5 r && check6 r && check7 r && check8 r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [acceptReceipt, ReceiptGate.both, naiveAccept, theoremGate, surfaceGate,
    evidenceGate, replayGate, check1, check2, check3, check4, check5, check6, check7,
    check8, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hc, hk⟩, ⟨⟨hp, hu⟩, hl, hf⟩, ⟨ho, he⟩, ⟨hs, hd⟩, hh⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hp, hu⟩, hl⟩, hk, hf⟩, hc, ho⟩, he⟩, hs, hd⟩, hh⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨hp, hu⟩, hl⟩, hk, hf⟩, hc, ho⟩, he⟩, hs, hd⟩, hh⟩
    exact ⟨⟨hc, hk⟩, ⟨⟨hp, hu⟩, hl, hf⟩, ⟨ho, he⟩, ⟨hs, hd⟩, hh⟩

private def validReceipt : Receipt where
  premise := fun x => x == 1
  witness := some 1
  kind := .universal
  surface := ⟨[0], [(0, 1)], 1, 2, [(2, 3)], [3]⟩
  ratio := ⟨8, 10, 80⟩
  observed := .proven
  claimed := .proven
  ledger := ⟨[⟨1, true⟩], [1], []⟩
  source := .kernel
  replayDigest := some "digest"
  baseHash := "abc"
  headHash := "abc"

def r1 : Receipt := { validReceipt with witness := some 0 }
def r2 : Receipt := { validReceipt with kind := .groundRfl }
def r3 : Receipt := { validReceipt with surface.flows := [] }
def r4 : Receipt := { validReceipt with ratio.mutantsKilled := 7 }
def r5 : Receipt := { validReceipt with observed := .assumed }
def r6 : Receipt := { validReceipt with ledger.differentialWitnesses := [] }
def r7 : Receipt := { validReceipt with replayDigest := none }
def r8 : Receipt := { validReceipt with headHash := "def" }

theorem indep_1 :
    check1 r1 = false ∧ check2 r1 = true ∧ check3 r1 = true ∧ check4 r1 = true ∧
    check5 r1 = true ∧ check6 r1 = true ∧ check7 r1 = true ∧ check8 r1 = true := by decide

theorem indep_2 :
    check1 r2 = true ∧ check2 r2 = false ∧ check3 r2 = true ∧ check4 r2 = true ∧
    check5 r2 = true ∧ check6 r2 = true ∧ check7 r2 = true ∧ check8 r2 = true := by decide

theorem indep_3 :
    check1 r3 = true ∧ check2 r3 = true ∧ check3 r3 = false ∧ check4 r3 = true ∧
    check5 r3 = true ∧ check6 r3 = true ∧ check7 r3 = true ∧ check8 r3 = true := by decide

theorem indep_4 :
    check1 r4 = true ∧ check2 r4 = true ∧ check3 r4 = true ∧ check4 r4 = false ∧
    check5 r4 = true ∧ check6 r4 = true ∧ check7 r4 = true ∧ check8 r4 = true := by decide

theorem indep_5 :
    check1 r5 = true ∧ check2 r5 = true ∧ check3 r5 = true ∧ check4 r5 = true ∧
    check5 r5 = false ∧ check6 r5 = true ∧ check7 r5 = true ∧ check8 r5 = true := by decide

theorem indep_6 :
    check1 r6 = true ∧ check2 r6 = true ∧ check3 r6 = true ∧ check4 r6 = true ∧
    check5 r6 = true ∧ check6 r6 = false ∧ check7 r6 = true ∧ check8 r6 = true := by decide

theorem indep_7 :
    check1 r7 = true ∧ check2 r7 = true ∧ check3 r7 = true ∧ check4 r7 = true ∧
    check5 r7 = true ∧ check6 r7 = true ∧ check7 r7 = false ∧ check8 r7 = true := by decide

theorem indep_8 :
    check1 r8 = true ∧ check2 r8 = true ∧ check3 r8 = true ∧ check4 r8 = true ∧
    check5 r8 = true ∧ check6 r8 = true ∧ check7 r8 = true ∧ check8 r8 = false := by decide

open Binding BindingComp

def isTestOnly : RustItem → Prop
  | .testOnlyItem _ => True
  | _ => False

theorem stripCfgTest_removes_all_testItems (items : List RustItem) (x : RustItem)
    (h : x ∈ stripCfgTestItems items) : ¬ isTestOnly x := by
  cases x <;> simp [stripCfgTestItems, isTestOnly] at h ⊢

theorem stripCfgTest_ne_id : ∃ items, stripCfgTestItems items ≠ items :=
  ⟨[.testOnlyItem "fn t() {}"], by decide⟩

theorem minimal_callee_soundness (c : CallerCalleeSpec) (fs : List String)
    (order : topological c fs)
    (verified : ∀ f ∈ fs, (c.obligation f).sig.rustPath = f ∧
      GuardedEquivalence (c.obligation f) (implement c (leanEnv c)) c.spec)
    (safe : ∀ f ∈ fs, discharges c f) :
    ∀ f ∈ fs, GuardedEquivalence (c.obligation f) (link c fs) c.spec := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨fresh, edges, sorted⟩ := order
    have tailVerified := fun g (h : g ∈ fs) => verified g (List.mem_cons_of_mem f h)
    have tailSound := ih sorted tailVerified (fun g h => safe g (List.mem_cons_of_mem f h))
    intro g mem xs arity pre
    obtain ⟨path, proof⟩ := verified g mem
    rw [path, link]
    rcases List.mem_cons.mp mem with rfl | old
    · simp only [↓reduceIte]
      rw [callee_refinement_subst c g (link c fs) (fun k hk =>
        ⟨(tailVerified k (edges k hk)).1, tailSound k (edges k hk)⟩)
        (safe g mem) xs ⟨arity, pre⟩]
      have result := proof xs arity pre
      rw [path] at result
      exact result
    · have ne : g ≠ f := fun e => fresh (e ▸ old)
      simp only [ne, ↓reduceIte]
      have result := tailSound g old xs arity pre
      rw [path] at result
      exact result

open WitnessSound

theorem canonExpr_eq_iff_alpha (ctx1 ctx2 : List String) (e f : SpecExpr) :
    normalize ctx1 e = normalize ctx2 f ↔ Alpha ctx1 ctx2 e f := by
  constructor
  · intro h
    induction e generalizing ctx1 ctx2 f <;> cases f <;> simp [normalize] at h
    · exact .var h
    · cases h
      exact .const
    · cases h
      exact .int
    · cases h
      exact .bool
    · rename_i ih _
      exact .not (ih _ _ _ h)
    · rename_i ih₁ ih₂ _ _ _
      obtain ⟨rfl, hl, hr⟩ := h
      exact .bin (ih₁ _ _ _ hl) (ih₂ _ _ _ hr)
    · rename_i ih₁ ih₂ _ _ _
      exact .letE (ih₁ _ _ _ h.1) (ih₂ _ _ _ h.2)
  · intro h
    induction h <;> simp_all [normalize]

end Proofseam.Strengthening
