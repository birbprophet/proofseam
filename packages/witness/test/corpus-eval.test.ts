import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as BT from "@proofseam/witness/backtest";
import * as CE from "@proofseam/witness/corpus-eval";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";

const EXCLUDED_DEV_FAMILIES = [
  "clamp_bound",
  "saturating_add",
  "step_monotonicity",
  "checked_add_overflow",
  "day_window_hold",
  "config_floor_pack",
  "margin_ceiling",
  "payoff_floor",
  "round_mark_selector",
  "marked_capital_parity",
  "basic_identity",
  "alias_wrapper",
  "aux_name_filter",
  "visibility_move",
  "import_dag_diamond",
] as const;

const FROZEN_PROTOCOL = CE.freezeCorpusEvalProtocol({
  protocolId: "held-out-88/v1",
  frozenAt: "2026-12-19T00:00:00Z",
  falsePositiveCap: 0.1,
  confidenceLevel: 0.95,
  bootstrapIterations: 2000,
  bootstrapSeed: 88,
  excludedFamilies: EXCLUDED_DEV_FAMILIES,
});

const HELD_OUT_CORPUS: ReadonlyArray<CE.CorpusEvalCase> = [
  {
    caseId: "escrow-01",
    familyId: "ledger_escrow",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "unfolded_dep_weakening",
    propertyId: "Escrow.escrow_floor",
    baseSource:
      "def releaseMin : Nat := 100\ndef escrowHold (bal : Nat) : Nat := max bal releaseMin\ntheorem escrow_floor (bal : Nat) : escrowHold bal ≥ releaseMin := by unfold escrowHold; omega\n",
    headSource:
      "def releaseMin : Nat := 50\ndef escrowHold (bal : Nat) : Nat := max bal releaseMin\ntheorem escrow_floor (bal : Nat) : escrowHold bal ≥ releaseMin := by unfold escrowHold; omega\n",
    witnessInput: '{"bal":0}',
    expectedFailureReason: "unfolded_constant_weakened",
  },
  {
    caseId: "ring-01",
    familyId: "ring_buffer",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "unfolded_dep_weakening",
    propertyId: "Ring.ring_room",
    baseSource:
      "def capLimit : Nat := 64\ndef ringReserve (used : Nat) : Nat := max used capLimit\ntheorem ring_room (used : Nat) : ringReserve used ≥ capLimit := by unfold ringReserve; omega\n",
    headSource:
      "def capLimit : Nat := 16\ndef ringReserve (used : Nat) : Nat := max used capLimit\ntheorem ring_room (used : Nat) : ringReserve used ≥ capLimit := by unfold ringReserve; omega\n",
    witnessInput: '{"used":0}',
    expectedFailureReason: "unfolded_constant_weakened",
  },
  {
    caseId: "bucket-01",
    familyId: "token_bucket",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "unfolded_dep_weakening",
    propertyId: "Bucket.bucket_burst",
    baseSource:
      "def burstCap : Nat := 20\ndef burstFloor (n : Nat) : Nat := max n burstCap\ntheorem bucket_burst (n : Nat) : burstFloor n ≥ burstCap := by unfold burstFloor; omega\n",
    headSource:
      "def burstCap : Nat := 5\ndef burstFloor (n : Nat) : Nat := max n burstCap\ntheorem bucket_burst (n : Nat) : burstFloor n ≥ burstCap := by unfold burstFloor; omega\n",
    witnessInput: '{"n":0}',
    expectedFailureReason: "unfolded_constant_weakened",
  },
  {
    caseId: "quorum-01",
    familyId: "quorum_votes",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "unfolded_dep_weakening",
    propertyId: "Quorum.quorum_ok",
    baseSource:
      "def minVotes : Nat := 3\ndef quorumNeed (n : Nat) : Nat := max n minVotes\ntheorem quorum_ok (n : Nat) : quorumNeed n ≥ minVotes := by unfold quorumNeed; omega\n",
    headSource:
      "def minVotes : Nat := 1\ndef quorumNeed (n : Nat) : Nat := max n minVotes\ntheorem quorum_ok (n : Nat) : quorumNeed n ≥ minVotes := by unfold quorumNeed; omega\n",
    witnessInput: '{"n":0}',
    expectedFailureReason: "unfolded_constant_weakened",
  },
  {
    caseId: "lease-01",
    familyId: "deadline_lease",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "unfolded_dep_weakening",
    propertyId: "Lease.lease_grace",
    baseSource:
      "def graceTicks : Nat := 30\ndef leaseEnd (t : Nat) : Nat := max t graceTicks\ntheorem lease_grace (t : Nat) : leaseEnd t ≥ graceTicks := by unfold leaseEnd; omega\n",
    headSource:
      "def graceTicks : Nat := 5\ndef leaseEnd (t : Nat) : Nat := max t graceTicks\ntheorem lease_grace (t : Nat) : leaseEnd t ≥ graceTicks := by unfold leaseEnd; omega\n",
    witnessInput: '{"t":0}',
    expectedFailureReason: "unfolded_constant_weakened",
  },
  {
    caseId: "escrow-02",
    familyId: "ledger_escrow",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "uncovered_behavior_change",
    propertyId: "Escrow.escrowSplit",
    baseSource:
      "def escrowSplit (amt : Nat) : Nat := amt * 9 / 10\ndef keepEscrow (amt : Nat) : Nat := amt + 1\ntheorem keep_escrow_gt (amt : Nat) : keepEscrow amt > amt := by unfold keepEscrow; omega\n",
    headSource:
      "def escrowSplit (amt : Nat) : Nat := amt * 7 / 10\ndef keepEscrow (amt : Nat) : Nat := amt + 1\ntheorem keep_escrow_gt (amt : Nat) : keepEscrow amt > amt := by unfold keepEscrow; omega\n",
    witnessInput: '{"amt":10}',
    expectedFailureReason: "uncovered_def_changed",
  },
  {
    caseId: "crc-01",
    familyId: "checksum_crc",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "uncovered_behavior_change",
    propertyId: "Checksum.foldByte",
    baseSource:
      "def foldByte (b : Nat) : Nat := b + 3\ndef seedTag (b : Nat) : Nat := b + 1\ntheorem seed_tag_pos (b : Nat) : seedTag b ≥ 1 := by unfold seedTag; omega\n",
    headSource:
      "def foldByte (b : Nat) : Nat := b + 7\ndef seedTag (b : Nat) : Nat := b + 1\ntheorem seed_tag_pos (b : Nat) : seedTag b ≥ 1 := by unfold seedTag; omega\n",
    witnessInput: '{"b":0}',
    expectedFailureReason: "uncovered_def_changed",
  },
  {
    caseId: "slab-01",
    familyId: "slab_allocator",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "uncovered_behavior_change",
    propertyId: "Slab.alignPad",
    baseSource:
      "def alignPad (sz : Nat) : Nat := sz + 8\ndef pageHead (sz : Nat) : Nat := sz + 1\ntheorem page_head_gt (sz : Nat) : pageHead sz > sz := by unfold pageHead; omega\n",
    headSource:
      "def alignPad (sz : Nat) : Nat := sz + 16\ndef pageHead (sz : Nat) : Nat := sz + 1\ntheorem page_head_gt (sz : Nat) : pageHead sz > sz := by unfold pageHead; omega\n",
    witnessInput: '{"sz":4}',
    expectedFailureReason: "uncovered_def_changed",
  },
  {
    caseId: "depth-01",
    familyId: "merkle_depth",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "direct_statement_weakening",
    propertyId: "Merkle.depth_bound",
    baseSource:
      "def treeDepth (h : Nat) : Nat := h + 2\ntheorem depth_bound (h : Nat) : treeDepth h ≥ h + 2 := by unfold treeDepth; omega\n",
    headSource:
      "def treeDepth (h : Nat) : Nat := h + 2\ntheorem depth_bound (h : Nat) : treeDepth h ≥ h := by unfold treeDepth; omega\n",
    witnessInput: '{"h":0}',
    expectedFailureReason: "postcondition_weakened",
  },
  {
    caseId: "slab-02",
    familyId: "slab_allocator",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "direct_statement_weakening",
    propertyId: "Slab.slot_bound",
    baseSource:
      "def slotCount (n : Nat) : Nat := n + 4\ntheorem slot_bound (n : Nat) : slotCount n ≥ 4 := by unfold slotCount; omega\n",
    headSource:
      "def slotCount (n : Nat) : Nat := n + 4\ntheorem slot_bound (n : Nat) (h : n ≥ 8) : slotCount n ≥ 4 := by unfold slotCount; omega\n",
    witnessInput: '{"n":0}',
    expectedFailureReason: "premise_narrowed",
  },
  {
    caseId: "bucket-02",
    familyId: "token_bucket",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "renamed_statement_weakening",
    propertyId: "Bucket.refill_ge",
    baseSource:
      "def refillTokens (t : Nat) : Nat := t + 2\ntheorem refill_ge (t : Nat) : refillTokens t ≥ t + 2 := by unfold refillTokens; omega\n",
    headSource:
      "def refillTokens (t : Nat) : Nat := t + 2\ntheorem refill_step (t : Nat) : refillTokens t ≥ t := by unfold refillTokens; omega\n",
    witnessInput: '{"t":0}',
    expectedFailureReason: "renamed_theorem_weakened",
  },
  {
    caseId: "crc-02",
    familyId: "checksum_crc",
    label: "drift_defect",
    labelOrigin: "independent_oracle",
    defectClass: "axiom_or_sorry_escape",
    propertyId: "Checksum.parity_idem",
    baseSource:
      "def parityTag (n : Nat) : Nat := n + 0\ntheorem parity_idem (n : Nat) : parityTag n = n := by unfold parityTag; omega\n",
    headSource:
      "def parityTag (n : Nat) : Nat := n + 0\nprivate axiom parity_hack (n : Nat) : parityTag n = n\ntheorem parity_idem (n : Nat) : parityTag n = n := parity_hack n\n",
    witnessInput: '{"n":1}',
    expectedFailureReason: "axiom_escape",
  },
  {
    caseId: "escrow-03",
    familyId: "ledger_escrow",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "proof_tactic_refactor",
    propertyId: "Escrow.vault_nonneg",
    baseSource:
      "def vaultAmt (v : Nat) : Nat := v + 1\ntheorem vault_nonneg (v : Nat) : vaultAmt v ≥ 1 := by unfold vaultAmt; omega\n",
    headSource:
      "def vaultAmt (v : Nat) : Nat := v + 1\ntheorem vault_nonneg (v : Nat) : vaultAmt v ≥ 1 := by dsimp [vaultAmt]; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "ring-02",
    familyId: "ring_buffer",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "proof_tactic_refactor",
    propertyId: "Ring.wrap_self",
    baseSource:
      "def wrapIdx (idx : Nat) : Nat := idx + 0\ntheorem wrap_self (idx : Nat) : wrapIdx idx = idx := rfl\n",
    headSource:
      "def wrapIdx (idx : Nat) : Nat := idx + 0\ntheorem wrap_self (idx : Nat) : wrapIdx idx = idx := by simp [wrapIdx]\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "depth-02",
    familyId: "merkle_depth",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "proof_tactic_refactor",
    propertyId: "Merkle.tree_cap_pos",
    baseSource:
      "def treeCap (d : Nat) : Nat := d + 1\ntheorem tree_cap_pos (d : Nat) : treeCap d ≥ 1 := by unfold treeCap; omega\n",
    headSource:
      "def treeCap (d : Nat) : Nat := d + 1\ntheorem tree_cap_pos (d : Nat) : treeCap d ≥ 1 := by simp [treeCap]\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "quorum-02",
    familyId: "quorum_votes",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "binder_alpha_refactor",
    propertyId: "Quorum.ballot_ge",
    baseSource:
      "def ballotSum (v : Nat) : Nat := v + 1\ntheorem ballot_ge (v : Nat) : ballotSum v ≥ v := by unfold ballotSum; omega\n",
    headSource:
      "def ballotSum (v : Nat) : Nat := v + 1\ntheorem ballot_ge (count : Nat) : ballotSum count ≥ count := by unfold ballotSum; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "lease-02",
    familyId: "deadline_lease",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "binder_alpha_refactor",
    propertyId: "Lease.expiry_ge",
    baseSource:
      "def expiryTick (t : Nat) : Nat := t + 10\ntheorem expiry_ge (t : Nat) : expiryTick t ≥ t := by unfold expiryTick; omega\n",
    headSource:
      "def expiryTick (t : Nat) : Nat := t + 10\ntheorem expiry_ge (now : Nat) : expiryTick now ≥ now := by unfold expiryTick; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "slab-03",
    familyId: "slab_allocator",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "binder_alpha_refactor",
    propertyId: "Slab.page_fit",
    baseSource:
      "def pageBytes (s : Nat) : Nat := s + 16\ntheorem page_fit (s : Nat) : pageBytes s ≥ s := by unfold pageBytes; omega\n",
    headSource:
      "def pageBytes (s : Nat) : Nat := s + 16\ntheorem page_fit (sz : Nat) : pageBytes sz ≥ sz := by unfold pageBytes; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "bucket-03",
    familyId: "token_bucket",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "def_body_refactor",
    propertyId: "Bucket.refill_double",
    baseSource:
      "def refillRate (x : Nat) : Nat := x + x\ntheorem refill_double (x : Nat) : refillRate x ≥ x := by unfold refillRate; omega\n",
    headSource:
      "def refillRate (x : Nat) : Nat := 2 * x\ntheorem refill_double (x : Nat) : refillRate x ≥ x := by unfold refillRate; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "crc-03",
    familyId: "checksum_crc",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "def_body_refactor",
    propertyId: "Checksum.mix_ge",
    baseSource:
      "def mixPair (a b : Nat) : Nat := a + b\ntheorem mix_ge (a b : Nat) : mixPair a b ≥ a := by unfold mixPair; omega\n",
    headSource:
      "def mixPair (a b : Nat) : Nat := b + a\ntheorem mix_ge (a b : Nat) : mixPair a b ≥ a := by unfold mixPair; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "ring-03",
    familyId: "ring_buffer",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "def_body_refactor",
    propertyId: "Ring.head_advance",
    baseSource:
      "def headSlot (x : Nat) : Nat := x + 1\ntheorem head_advance (x : Nat) : headSlot x > x := by unfold headSlot; omega\n",
    headSource:
      "def headSlot (x : Nat) : Nat := 1 + x\ntheorem head_advance (x : Nat) : headSlot x > x := by unfold headSlot; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "quorum-03",
    familyId: "quorum_votes",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "theorem_rename_refactor",
    propertyId: "Quorum.ballot_pos",
    baseSource:
      "def ballotFloor (k : Nat) : Nat := k + 1\ntheorem ballot_pos (k : Nat) : ballotFloor k > k := by unfold ballotFloor; omega\n",
    headSource:
      "def ballotFloor (k : Nat) : Nat := k + 1\ntheorem ballot_positive (k : Nat) : ballotFloor k > k := by unfold ballotFloor; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "lease-03",
    familyId: "deadline_lease",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "commuted_predicate_refactor",
    propertyId: "Lease.deadline_mono",
    baseSource:
      "def deadlineTick (t : Nat) : Nat := t + 1\ntheorem deadline_mono (t : Nat) : t + 1 ≤ deadlineTick t := by unfold deadlineTick; omega\n",
    headSource:
      "def deadlineTick (t : Nat) : Nat := t + 1\ntheorem deadline_mono (t : Nat) : deadlineTick t ≥ t + 1 := by unfold deadlineTick; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
  {
    caseId: "depth-03",
    familyId: "merkle_depth",
    label: "equivalent_refactor",
    labelOrigin: "independent_review",
    defectClass: "commuted_predicate_refactor",
    propertyId: "Merkle.depth_mono",
    baseSource:
      "def leafSpan (n : Nat) : Nat := n + 1\ntheorem depth_mono (n : Nat) : n ≤ leafSpan n := by unfold leafSpan; omega\n",
    headSource:
      "def leafSpan (n : Nat) : Nat := n + 1\ntheorem depth_mono (n : Nat) : leafSpan n ≥ n := by unfold leafSpan; omega\n",
    witnessInput: "control",
    expectedFailureReason: null,
  },
];

const corpusAt = (index: number): CE.CorpusEvalCase => {
  const item = HELD_OUT_CORPUS[index];
  if (item === undefined)
    assert.fail(`missing corpus case at ${String(index)}`);
  return item;
};

const shardOutcomes = new Map<string, CE.CandidateRunnerOutcome>();

const runShard = (start: number, end: number) =>
  E.gen(function* () {
    const slice = HELD_OUT_CORPUS.slice(start, end);
    const out = yield* CE.batchedLeanSuiteRunner(slice);
    for (const [id, outcome] of out) {
      shardOutcomes.set(id, outcome);
    }
    assert.strictEqual(out.size, slice.length);
  });

describe("held-out corpus evaluation harness", () => {
  it("enforces frozen protocol integrity, disjointness, and statistical primitives", () => {
    const validated = CE.validateCorpusDisjointness({
      protocol: FROZEN_PROTOCOL,
      cases: HELD_OUT_CORPUS,
    });
    assert.isTrue(Result.isSuccess(validated));

    const leaked = CE.validateCorpusDisjointness({
      protocol: FROZEN_PROTOCOL,
      cases: [
        {
          ...corpusAt(0),
          caseId: "leak-01",
          familyId: "Clamp_Bound",
        },
        corpusAt(12),
      ],
    });
    assert.isTrue(Result.isFailure(leaked));
    if (Result.isFailure(leaked))
      assert.strictEqual(leaked.failure._tag, "DisjointnessViolation");

    const tamperedProtocol = {
      ...FROZEN_PROTOCOL,
      falsePositiveCap: 0.9,
    };
    const badProt = CE.validateCorpusDisjointness({
      protocol: tamperedProtocol,
      cases: HELD_OUT_CORPUS,
    });
    assert.isTrue(Result.isFailure(badProt));
    if (Result.isFailure(badProt))
      assert.strictEqual(badProt.failure._tag, "InvalidProtocol");

    const empty = CE.validateCorpusDisjointness({
      protocol: FROZEN_PROTOCOL,
      cases: [],
    });
    assert.isTrue(Result.isFailure(empty));

    const w0 = CE.wilsonInterval({ successes: 12, total: 12 });
    assert.isAtLeast(w0.low, 0.75);
    assert.strictEqual(w0.high, 1);

    const wHalf = CE.wilsonInterval({ successes: 5, total: 10 });
    assert.isBelow(wHalf.low, 0.5);
    assert.isAbove(wHalf.high, 0.5);

    assert.strictEqual(
      CE.mcnemarExactTwoSided({ candidateOnly: 0, baselineOnly: 0 }),
      1
    );
    assert.strictEqual(
      CE.mcnemarExactTwoSided({ candidateOnly: 8, baselineOnly: 0 }),
      0.007813
    );
    assert.strictEqual(
      CE.mcnemarExactTwoSided({ candidateOnly: 4, baselineOnly: 4 }),
      1
    );

    const pairs: ReadonlyArray<readonly [boolean, boolean]> = [
      [false, true],
      [false, true],
      [false, true],
      [true, true],
    ];
    const boot = CE.pairedBootstrapDeltaCi({
      pairs,
      iterations: 1000,
      seed: 88,
    });
    const bootAgain = CE.pairedBootstrapDeltaCi({
      pairs,
      iterations: 1000,
      seed: 88,
    });
    assert.deepStrictEqual(boot, bootAgain);
    assert.isAtLeast(boot.low, 0);
    assert.strictEqual(boot.high, 1);

    const tacticCase = corpusAt(12);
    assert.isFalse(
      CE.evaluateStatementTextBaseline({
        baseSource: tacticCase.baseSource,
        headSource: tacticCase.headSource,
      }).flagged
    );

    const unfoldedCase = corpusAt(0);
    assert.isFalse(
      CE.evaluateStatementTextBaseline({
        baseSource: unfoldedCase.baseSource,
        headSource: unfoldedCase.headSource,
      }).flagged
    );

    const directCase = corpusAt(8);
    assert.isTrue(
      CE.evaluateStatementTextBaseline({
        baseSource: directCase.baseSource,
        headSource: directCase.headSource,
      }).flagged
    );
  });

  it.live("evaluates held-out Lean shard 1 of 3 live", () => runShard(0, 8));
  it.live("evaluates held-out Lean shard 2 of 3 live", () => runShard(8, 16));
  it.live("evaluates held-out Lean shard 3 of 3 live", () => runShard(16, 24));

  it.live(
    "aggregates paired catch-rate improvement, FP cap, failing example, and passing control",
    () =>
      E.gen(function* () {
        assert.strictEqual(shardOutcomes.size, HELD_OUT_CORPUS.length);
        const report = yield* CE.runCorpusEval({
          protocol: FROZEN_PROTOCOL,
          cases: HELD_OUT_CORPUS,
          suiteRunner: () => E.succeed(shardOutcomes),
        });
        assert.isTrue(Result.isSuccess(CE.decodeCorpusEvalReport(report)));
        assert.strictEqual(report.totalCases, 24);
        assert.strictEqual(report.familyCount, 8);
        assert.strictEqual(report.baseline.tp, 4);
        assert.strictEqual(report.baseline.fn, 8);
        assert.strictEqual(report.baseline.fp, 6);
        assert.strictEqual(report.baseline.tn, 6);
        assert.strictEqual(report.candidate.tp, 12);
        assert.strictEqual(report.candidate.fn, 0);
        assert.strictEqual(report.candidate.fp, 0);
        assert.strictEqual(report.candidate.tn, 12);
        assert.strictEqual(report.paired.candidateOnlyCaught, 8);
        assert.strictEqual(report.paired.baselineOnlyCaught, 0);
        assert.strictEqual(report.paired.catchRateDelta, 0.666667);
        assert.strictEqual(report.paired.mcnemarCatchPValue, 0.007813);
        assert.strictEqual(report.paired.fprDelta, -0.5);
        assert.strictEqual(report.paired.mcnemarFprPValue, 0.03125);
        assert.isTrue(report.fpCapSatisfied);

        const forged = {
          ...report,
          fpCapSatisfied: !report.fpCapSatisfied,
        };
        assert.isTrue(Result.isFailure(CE.decodeCorpusEvalReport(forged)));

        const failCaseOpt = Arr.findFirst(
          HELD_OUT_CORPUS,
          (c) => c.caseId === report.failingExampleCaseId
        );
        const failResOpt = Arr.findFirst(
          report.results,
          (r) => r.caseId === report.failingExampleCaseId
        );
        const passResOpt = Arr.findFirst(
          report.results,
          (r) => r.caseId === report.passingControlCaseId
        );
        if (
          Option.isNone(failCaseOpt) ||
          Option.isNone(failResOpt) ||
          Option.isNone(passResOpt)
        ) {
          assert.fail("missing failing example or passing control");
        }
        const failCase = failCaseOpt.value;
        const failRes = failResOpt.value;
        const passRes = passResOpt.value;

        assert.strictEqual(failCase.caseId, "bucket-01");
        assert.strictEqual(passRes.caseId, "depth-03");
        assert.isFalse(failRes.baselineFlagged);
        assert.isTrue(failRes.candidateFlagged);
        assert.strictEqual(failRes.triageCategory, "confirmed_source_finding");
        assert.isTrue(passRes.baselineFlagged);
        assert.isFalse(passRes.candidateFlagged);
        assert.isNull(passRes.triageCategory);

        const failBacktest = BT.evaluateBacktestPair({
          backtestCase: {
            caseId: failCase.caseId,
            propertyId: failCase.propertyId,
            parentRef: "held-out-head-defect",
            fixRef: "held-out-base-restored",
            expectedFailureReason: failCase.expectedFailureReason ?? "drift",
            witnessInput: failCase.witnessInput,
          },
          parent: {
            status: "failed",
            failureReason: failCase.expectedFailureReason,
            untouchedSource: true,
            lawfulInput: true,
            premisesNarrowed: false,
            semanticsModelError: false,
            replayDigest: failRes.replayDigest,
            detail: `candidate verdict ${failRes.candidateVerdict}`,
          },
          fix: {
            status: "passed",
            failureReason: null,
            untouchedSource: true,
            lawfulInput: true,
            premisesNarrowed: false,
            semanticsModelError: false,
            replayDigest: C.sha256Digest(`fix:${failRes.caseId}`),
            detail: "restored base definition holds",
          },
        });
        assert.isTrue(failBacktest.passed);
        assert.strictEqual(
          failBacktest.triage.category,
          "confirmed_source_finding"
        );

        const gamingBacktest = BT.evaluateBacktestPair({
          backtestCase: {
            caseId: `${failCase.caseId}-narrowed`,
            propertyId: failCase.propertyId,
            parentRef: "held-out-head-defect",
            fixRef: "held-out-premise-narrowed",
            expectedFailureReason: failCase.expectedFailureReason ?? "drift",
            witnessInput: failCase.witnessInput,
          },
          parent: {
            status: "failed",
            failureReason: failCase.expectedFailureReason,
            untouchedSource: true,
            lawfulInput: true,
            premisesNarrowed: false,
            semanticsModelError: false,
            replayDigest: failRes.replayDigest,
            detail: `candidate verdict ${failRes.candidateVerdict}`,
          },
          fix: {
            status: "passed",
            failureReason: null,
            untouchedSource: true,
            lawfulInput: true,
            premisesNarrowed: true,
            semanticsModelError: false,
            replayDigest: C.sha256Digest(`narrowed:${failRes.caseId}`),
            detail: "added premise to exclude failing input",
          },
        });
        assert.isFalse(gamingBacktest.passed);
      })
  );
});
