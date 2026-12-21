import proofseam.quorum
import proofseam.quorumkcheck
import proofseam.replay
import proofseam.specaudit
import proofseam.verdictlattice

namespace Proofseam.TSConformance

private def array (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"

private def strings (xs : List String) := array (xs.map String.quote)

private def row (model : String) (fields : List String) := array (model.quote :: fields)

private def step (s : Nat) := (1664525 * s + 1013904223) % 4294967296

open Quorum QuorumKcheck

private def kernelName : KernelKind → String
  | .lean4 => "lean4"
  | .proofseamKcheck => "kcheck"
  | .conLeche => "con-leche"
  | .nanoda => "nanoda"

private def voteName : CheckerVerdict → String
  | .accept => "accept"
  | .reject => "reject"
  | .timeout => "timeout"
  | .error => "error"

private def outcome : QuorumVerdict → String
  | .proven => "Proven"
  | .rejected => "Rejected"
  | .disagreement => "Disagreement"
  | .inconclusive => "Inconclusive"

def quorum (ks : List KernelKind) (families : List String) (rs : List CheckerResult) :
    QuorumVerdict :=
  if ks.Nodup ∧ 2 ≤ ks.length ∧ families.Nodup ∧ families.length = ks.length ∧
      rs.length = ks.length ∧ (rs.map CheckerResult.id).Nodup then
    evalQuorum (ks.map kernelName) rs
  else .inconclusive

def kernelVote (rs : List CheckerResult) (k : KernelKind) : KernelVerdict :=
  if CheckerResult.mk (kernelName k) .accept ∈ rs then .accepted
  else if CheckerResult.mk (kernelName k) .reject ∈ rs then .rejected
  else .infraError

theorem quorum_sound (ks : List KernelKind) (fs : List String) (rs : List CheckerResult)
    (h : quorum ks fs rs = .proven) :
    quorumAccepts .unanimous ks (kernelVote rs) = true ∧ fs.Nodup ∧
      Unanimous (ks.map kernelName) rs := by
  unfold quorum at h
  split at h
  · rename_i gates
    have u := proven_iff_unanimous.mp h
    refine ⟨?_, gates.2.2.1, u⟩
    simp only [quorumAccepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨gates.1, gates.2.1, fun k hk => ?_⟩
    exact ite_eq_left (u.2 _ (List.mem_map_of_mem hk)).1
  · contradiction

private def quorumRow (ks : List KernelKind) (fs ids : List String)
    (vs : List CheckerVerdict) :=
  let rs := ids.zipWith CheckerResult.mk vs
  let accepted := quorumAccepts .unanimous ks (kernelVote rs) && decide fs.Nodup &&
    decide (rs.map CheckerResult.id).Nodup && decide (rs.length = ks.length)
  row "quorumkcheck" [strings (ks.map kernelName), strings fs, strings ids,
    strings (vs.map voteName), (outcome (quorum ks fs rs)).quote, toString accepted]

private def ballots : Nat → List (List CheckerVerdict)
  | 0 => [[]]
  | n + 1 => (ballots n).flatMap fun vs =>
    [.accept, .reject, .timeout, .error].map (· :: vs)

private def quorumRows (seeds : List Nat) :=
  let ks : List KernelKind := [.lean4, .proofseamKcheck, .conLeche, .nanoda]
  let regular := fun (vs : List CheckerVerdict) =>
    let ids := (ks.take vs.length).map kernelName
    quorumRow (ks.take vs.length) ids ids vs
  let pairs := (ballots 2).flatMap fun vs =>
    [quorumRow [.lean4, .lean4] ["a","b"] ["a","b"] vs,
     quorumRow (ks.take 2) ["a","a"] ["lean4","kcheck"] vs,
     quorumRow (ks.take 2) ["a","b"] ["lean4","lean4"] vs]
  ((List.range 4).flatMap ballots).map regular ++ pairs ++
    [quorumRow (ks.take 2) ["a","b"] ["lean4"] [.reject]] ++
    seeds.map fun s => regular ((ballots 4)[s % 256]?.getD [])

open Replay

def replay (expected : Nat) (observed : Option Nat) :=
  reconcileRefutation (· == expected) (observed.map fun n => fun _ => n)
    (.refuted expected)

theorem replay_sound (x : Nat) (y : Option Nat) :
    applyReplay (.refuted x) (replay x y) = .refuted x ↔
      ∃ n, y = some n ∧ n ≠ x := by
  cases y with
  | none => simp [replay, reconcileRefutation, applyReplay]
  | some n =>
    by_cases h : n = x
    · simp [replay, reconcileRefutation, applyReplay, h]
    · have hn : (n == x) = false := by simp [h]
      simp [replay, reconcileRefutation, applyReplay, hn, h]

private def replayRow (x : Nat) (y : Option Nat) :=
  let result := replay x y
  let tag := match result with
    | .confirmed_refutation => "confirmed_refutation"
    | .translation_mismatch => "translation_mismatch"
    | .replay_unavailable => "replay_error"
  let retained := match applyReplay (.refuted x) result with
    | .refuted _ => true
    | _ => false
  row "replay" [toString x, (y.map toString).getD "null", tag.quote, toString retained]

open VerdictLattice

theorem join_sound (a b : ObligationVerdict) :
    key a ≤ key (join a b) ∧ key b ≤ key (join a b) ∧
    (∀ c, key (join a b) ≤ key c ↔ key a ≤ key c ∧ key b ≤ key c) := by
  refine ⟨le_join a b, right_le_join a b, fun c => ⟨fun h => ?_, fun h => join_le h.1 h.2⟩⟩
  exact ⟨Std.le_trans (le_join a b) h, Std.le_trans (right_le_join a b) h⟩

private def bucketName : LedgerBucket → String
  | .proven => "proven"
  | .tested => "tested"
  | .not_applicable => "not-applicable"
  | .trusted_tcb => "trusted-tcb"

private def verdictRow (a b : ObligationVerdict) :=
  let v := join a b
  row "verdictlattice" [strings (key a), strings (key b), toString (decide (key a ≤ key b)),
    strings (key v), (render v).quote, toString (gatePasses true v),
    toString (gatePasses false v), strings ([.kernel_certified, .mbt_only, .z3_only].map
      fun p => bucketName (bucket p v))]

private def verdictRows (seeds : List Nat) :=
  let vs : List ObligationVerdict := [.proven_certified, .proven_modulo ["A"],
    .proven_modulo ["A","B"], .proven_modulo ["B"], .refuted,
    .outside_profile "match" "a.ts:1:1", .outside_profile "match" "b.ts:1:1",
    .outside_profile "loop" "a.ts:1:1"] ++
    ["timeout","resource-limit","solver-unknown","incomplete","missing-evidence"].map
      ObligationVerdict.undecided
  (vs.flatMap fun a => vs.map (verdictRow a)) ++ seeds.map fun s =>
    verdictRow (.proven_modulo [toString s]) (.proven_modulo [toString (step s)])

open SpecAudit

def graph (edges boundaries : Nat) : Graph Nat where
  deps d := (List.range d).filter fun i => edges.testBit (d * (d - 1) / 2 + i)
  kind d := if boundaries.testBit d then .postulate else .proved
  rank d := d
  decreases _ _ h := List.mem_range.mp (List.mem_filter.mp h).1

def closure (g : Graph Nat) (root : Nat) :=
  (List.range root).filter fun i => (tcbClosure g root).contains i

theorem closure_sound (g : Graph Nat) (root i : Nat) :
    i ∈ closure g root ↔ i < root ∧ TransitiveClosure g root i ∧ g.kind i ≠ .proved := by
  simp only [closure, List.mem_filter, List.mem_range, List.contains_iff_mem]
  exact and_congr_right fun _ => ⟨tcbClosure_sound g, fun h => tcbClosure_complete g h.1 h.2⟩

def auditSpec (premises : List Bool) (trivialEnd : Bool) (refs : List Nat) : Spec :=
  let last := if trivialEnd then Formula.truth else Formula.atom 2
  let statement := premises.foldr (fun b q =>
    Formula.implies (if b then .falsity else .atom 0) q) last
  ⟨statement, [0,1], refs⟩

theorem vacuity_sound (ps : List Bool) (t : Bool) (refs : List Nat) :
    flagged (auditSpec ps t refs) = true ↔
      true ∈ ps ∨ t = true ∨ 0 ∉ refs ∨ 1 ∉ refs := by
  have h : hollow (auditSpec ps t refs).statement = true ↔ true ∈ ps ∨ t = true := by
    induction ps with
    | nil => cases t <;> simp [auditSpec, hollow]
    | cons b bs ih =>
      cases b <;> simp [auditSpec, hollow] at ih ⊢
      exact ih
  unfold flagged
  rw [Bool.or_eq_true, h]
  simp [auditSpec, or_assoc]

private def numbers (xs : List Nat) := array (xs.map toString)

private def auditRow (depth edges boundaries flags : Nat) :=
  let g := graph edges boundaries
  let nodes := List.range depth
  let ps := [flags.testBit 0, flags.testBit 1]
  let t := flags.testBit 2
  let refs := [0,1].filter fun i => flags.testBit (3 + i)
  let leaves := nodes.filter fun i => decide (g.kind i = .postulate)
  row "specaudit" [array (((List.range (depth + 1)).map g.deps).map numbers),
    numbers leaves, array (ps.map toString), toString t, numbers refs,
    numbers (closure g depth), toString (flagged (auditSpec ps t refs))]

def vectors (seed : Nat) : List String :=
  let seeds := (List.range 16).map fun n => step (step (seed + n))
  let replays := (List.range 3).flatMap fun n =>
    [none, some 0, some 1, some 2].map (replayRow n)
  let audits := (List.range 32).map fun n => auditRow 2 (n % 8) (n / 8) n
  quorumRows seeds ++ replays ++
    (seeds.map fun s => replayRow s (some (if s.testBit 0 then s else step s))) ++
    verdictRows seeds ++ audits ++ (seeds.map fun s => auditRow 6 s (step s) (step (step s)))

def emit : IO Unit := (vectors 61).forM IO.println

end Proofseam.TSConformance
