import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

type Q = C.KernelQuorumInput;
type V = C.QuorumCheckerVerdict;
type R = C.QuorumCheckerResult;

const spec = C.sha256Digest("spec");
const kernels: ReadonlyArray<C.QuorumKernelSpec> = [
  { kernelId: "k1", kernelFamily: "f1", toolchain: "t1" },
  { kernelId: "k2", kernelFamily: "f2", toolchain: "t2" },
];
const attest = (
  kernelId: string,
  verdict: V = "accept",
  toolchain = `t${Str.slice(1)(kernelId)}`
) => ({
  kernelId,
  verdict,
  specHash: spec,
  toolchain,
});
const baseline: Q = {
  specHash: spec,
  policy: { allowedKernels: kernels, minDistinctKernels: 2 },
  layers: {
    primary: "passed",
    vacuity: "passed",
    mutantScore: 9,
    mutantFloor: 8,
  },
  attestations: [attest("k1"), attest("k2")],
};

const failed = (q: Q) =>
  Arr.map(C.evaluateKernelQuorum(q).refusals, (x) => x.check);

const separations: ReadonlyArray<readonly [C.QuorumCheckId, Q]> = [
  [
    "primary-layer",
    { ...baseline, layers: { ...baseline.layers, primary: "missing" } },
  ],
  [
    "vacuity-layer",
    { ...baseline, layers: { ...baseline.layers, vacuity: "failed" } },
  ],
  [
    "mutant-floor",
    { ...baseline, layers: { ...baseline.layers, mutantScore: 7 } },
  ],
  [
    "independent-kernels",
    {
      ...baseline,
      policy: {
        ...baseline.policy,
        allowedKernels: Arr.map(kernels, (k) => ({
          ...k,
          kernelFamily: "same",
        })),
      },
    },
  ],
  [
    "known-kernels",
    { ...baseline, attestations: [...baseline.attestations, attest("k9")] },
  ],
  [
    "unique-attestations",
    { ...baseline, attestations: [...baseline.attestations, attest("k1")] },
  ],
  [
    "spec-binding",
    {
      ...baseline,
      attestations: [
        attest("k1"),
        { ...attest("k2"), specHash: C.sha256Digest("other") },
      ],
    },
  ],
  [
    "toolchain-pin",
    { ...baseline, attestations: [attest("k1"), attest("k2", "accept", "t9")] },
  ],
  [
    "unanimous-accept",
    { ...baseline, attestations: [attest("k1"), attest("k2", "timeout")] },
  ],
];

const majority = (
  required: ReadonlyArray<string>,
  results: ReadonlyArray<R>
) => {
  const voters = Arr.dedupe(required);
  const yes = Arr.filter(voters, (c) =>
    Arr.some(results, (r) => r.kernelId === c && r.verdict === "accept")
  );
  return 2 * yes.length > voters.length;
};

const r = (kernelId: string, verdict: V): R => ({ kernelId, verdict });
const VERDICTS: ReadonlyArray<V> = ["accept", "reject", "timeout", "error"];
const req = ["a", "b"];
const resultSets: ReadonlyArray<ReadonlyArray<R>> = Arr.flatMap(
  [...VERDICTS, null],
  (va) =>
    Arr.flatMap([...VERDICTS, null], (vb) =>
      Arr.map([...VERDICTS, null], (vx) => [
        ...(va === null ? [] : [r("a", va)]),
        ...(vb === null ? [] : [r("b", vb)]),
        ...(vx === null ? [] : [r("a", vx)]),
      ])
    )
);

describe("KernelQuorum gate", () => {
  it("accepts the clean baseline with every check passing", () => {
    assert.deepStrictEqual(C.evaluateKernelQuorum(baseline), {
      verdict: "proven",
      accepted: true,
      refusals: [],
    });
    const results = C.evaluateQuorumChecks(baseline);
    assert.deepStrictEqual(
      Arr.map(results, (x) => x.check),
      [...C.QUORUM_CHECKS]
    );
    assert.isTrue(Arr.every(results, (x) => x.passed));
  });

  it("separates all nine checks with single-failure witnesses", () => {
    assert.deepStrictEqual(
      Arr.map(separations, ([c]) => c),
      [...C.QUORUM_CHECKS]
    );
    for (const [check, q] of separations) {
      assert.isTrue(Result.isSuccess(C.decodeKernelQuorumInput(q)));
      const verdict = C.evaluateKernelQuorum(q);
      assert.isFalse(verdict.accepted);
      assert.notStrictEqual(verdict.verdict, "proven");
      assert.deepStrictEqual(failed(q), [check]);
      assert.isTrue(S.is(C.QuorumVerdict)(verdict));
      const passing = Arr.filter(C.evaluateQuorumChecks(q), (x) => x.passed);
      assert.strictEqual(passing.length, C.QUORUM_CHECKS.length - 1);
    }
  });

  it("folds sybil, dissent and policy edge cases into their checks", () => {
    const cases: ReadonlyArray<readonly [ReadonlyArray<C.QuorumCheckId>, Q]> = [
      [
        ["mutant-floor"],
        { ...baseline, layers: { ...baseline.layers, mutantScore: null } },
      ],
      [
        ["independent-kernels"],
        { ...baseline, policy: { ...baseline.policy, minDistinctKernels: 3 } },
      ],
      [
        ["independent-kernels"],
        {
          ...baseline,
          policy: {
            ...baseline.policy,
            allowedKernels: [...kernels, ...kernels],
          },
          attestations: [attest("k1"), attest("k2")],
        },
      ],
      [["unanimous-accept"], { ...baseline, attestations: [attest("k1")] }],
      [
        ["unique-attestations", "unanimous-accept"],
        { ...baseline, attestations: [attest("k1"), attest("k1")] },
      ],
      [
        ["unique-attestations", "unanimous-accept"],
        {
          ...baseline,
          attestations: [...baseline.attestations, attest("k2", "reject")],
        },
      ],
      [
        ["unanimous-accept"],
        { ...baseline, attestations: [attest("k1"), attest("k2", "error")] },
      ],
      [
        ["unanimous-accept"],
        { ...baseline, attestations: [attest("k1"), attest("k2", "reject")] },
      ],
      [
        ["independent-kernels", "unanimous-accept"],
        {
          ...baseline,
          policy: { ...baseline.policy, allowedKernels: [] },
          attestations: [],
        },
      ],
    ];
    for (const [checks, q] of cases)
      assert.deepStrictEqual(failed(q), [...checks]);
  });

  it("maps dissent to disagreement or rejection and gates to inconclusive", () => {
    const outcome = (q: Q) => C.evaluateKernelQuorum(q).verdict;
    assert.strictEqual(
      outcome({
        ...baseline,
        attestations: [attest("k1"), attest("k2", "reject")],
      }),
      "disagreement"
    );
    assert.strictEqual(
      outcome({
        ...baseline,
        attestations: [attest("k1", "reject"), attest("k2", "reject")],
      }),
      "rejected"
    );
    assert.strictEqual(
      outcome({
        ...baseline,
        attestations: [attest("k1"), attest("k2", "timeout")],
      }),
      "inconclusive"
    );
    for (const [, q] of separations)
      assert.strictEqual(outcome(q), "inconclusive");
  });

  it("evaluates every check without short-circuiting", () => {
    const worst: Q = {
      specHash: spec,
      policy: {
        allowedKernels: Arr.map(kernels, (k) => ({
          ...k,
          kernelFamily: "same",
        })),
        minDistinctKernels: 2,
      },
      layers: {
        primary: "failed",
        vacuity: "missing",
        mutantScore: null,
        mutantFloor: 1,
      },
      attestations: [
        { ...attest("k1", "accept", "t9"), specHash: C.sha256Digest("x") },
        attest("k1", "reject"),
        attest("k7"),
      ],
    };
    assert.deepStrictEqual(failed(worst), [...C.QUORUM_CHECKS]);
  });

  it("proven_iff_unanimous over the exhaustive two-kernel result space", () => {
    assert.strictEqual(resultSets.length, 125);
    for (const res of resultSets)
      assert.strictEqual(
        C.evalQuorum(req, res) === "proven",
        C.isUnanimous(req, res)
      );
  });

  it("disagreement_never_proven and missing_or_timeout_never_proven", () => {
    const outcomes = new Set(
      Arr.map(resultSets, (res) => C.evalQuorum(req, res))
    );
    assert.deepStrictEqual([...outcomes].sort(), [
      "disagreement",
      "inconclusive",
      "proven",
      "rejected",
    ]);
    for (const res of resultSets) {
      const out = C.evalQuorum(req, res);
      const has = (c: string, v: V) =>
        Arr.some(res, (x) => x.kernelId === c && x.verdict === v);
      const accept = Arr.some(req, (c) => has(c, "accept"));
      const reject = Arr.some(req, (c) => has(c, "reject"));
      if (accept && reject) assert.strictEqual(out, "disagreement");
      if (reject && !accept) assert.strictEqual(out, "rejected");
      const bad = Arr.some(
        req,
        (c) =>
          !Arr.some(res, (x) => x.kernelId === c) ||
          has(c, "timeout") ||
          has(c, "error")
      );
      if (bad) assert.notStrictEqual(out, "proven");
    }
  });

  it("empty_quorum_refused for every result set", () => {
    for (const res of resultSets)
      assert.notStrictEqual(C.evalQuorum([], res), "proven");
  });

  it("quorum_sound_if_any_checker_sound: proven implies every required accept", () => {
    for (const res of resultSets) {
      if (C.evalQuorum(req, res) !== "proven") continue;
      for (const c of req)
        assert.isTrue(
          Arr.some(res, (x) => x.kernelId === c && x.verdict === "accept")
        );
    }
  });

  it("threeLayerVerdict_sound: proven requires every layer and two accepting families", () => {
    const layerSets: ReadonlyArray<C.QuorumLayerChecks> = Arr.flatMap(
      ["passed", "failed", "missing"] as const,
      (primary) =>
        Arr.flatMap(["passed", "failed", "missing"] as const, (vacuity) =>
          Arr.map([null, 7, 8, 9], (mutantScore) => ({
            primary,
            vacuity,
            mutantScore,
            mutantFloor: 8,
          }))
        )
    );
    const specSets: ReadonlyArray<ReadonlyArray<C.QuorumKernelSpec>> = [
      kernels,
      Arr.map(kernels, (k) => ({ ...k, kernelFamily: "same" })),
      [...kernels, ...kernels],
      [],
    ];
    const pairs: ReadonlyArray<ReadonlyArray<R>> = [
      [r("k1", "accept"), r("k2", "accept")],
      [r("k1", "accept"), r("k2", "reject")],
      [r("k1", "accept")],
    ];
    let proven = 0;
    for (const layers of layerSets)
      for (const specs of specSets)
        for (const res of pairs) {
          if (C.threeLayerVerdict(layers, specs, res) !== "proven") continue;
          proven += 1;
          assert.strictEqual(layers.primary, "passed");
          assert.strictEqual(layers.vacuity, "passed");
          assert.isTrue(
            layers.mutantScore !== null &&
              layers.mutantScore >= layers.mutantFloor
          );
          const ids = Arr.map(specs, (s) => s.kernelId);
          assert.isTrue(C.isUnanimous(ids, res));
          assert.isTrue(new Set(ids).size === ids.length);
          assert.isTrue(
            new Set(Arr.map(specs, (s) => s.kernelFamily)).size >= 2
          );
        }
    assert.strictEqual(proven, 2);
  });

  it("majority_vote_vs_unanimous_separation", () => {
    const reports = (valid: boolean): ReadonlyArray<R> => [
      r("a", "accept"),
      r("b", "accept"),
      r("c", valid ? "accept" : "reject"),
    ];
    const voters = ["a", "b", "c"];
    assert.isTrue(majority(voters, reports(false)));
    assert.strictEqual(C.evalQuorum(voters, reports(false)), "disagreement");
    assert.strictEqual(C.evalQuorum(voters, reports(true)), "proven");
    const three: Q = {
      ...baseline,
      policy: {
        ...baseline.policy,
        allowedKernels: [
          ...kernels,
          { kernelId: "k3", kernelFamily: "f3", toolchain: "t3" },
        ],
      },
      attestations: [attest("k1"), attest("k2"), attest("k3", "reject")],
    };
    assert.isTrue(majority(["k1", "k2", "k3"], three.attestations));
    assert.deepStrictEqual(C.evaluateKernelQuorum(three), {
      verdict: "disagreement",
      accepted: false,
      refusals: [{ check: "unanimous-accept", reason: "quorum disagreement" }],
    });
  });

  it("encodeQuorumReceipt_injective on boundary-ambiguous receipts", () => {
    const base: C.QuorumReceipt = {
      moduleHash: "m",
      axiomSet: ["propext"],
      sortedCheckerDigests: ["a", "b"],
      verdict: "proven",
    };
    const receipts: ReadonlyArray<C.QuorumReceipt> = [
      base,
      { ...base, moduleHash: "" },
      { ...base, axiomSet: [] },
      { ...base, axiomSet: [""] },
      { ...base, axiomSet: ["prop", "ext"] },
      { ...base, sortedCheckerDigests: ["ab"] },
      { ...base, sortedCheckerDigests: ["a"] },
      { ...base, verdict: "disagreement" },
      { ...base, moduleHash: "m4_cons" },
      { ...base, axiomSet: ["𝔸"] },
    ];
    const encoded = Arr.map(receipts, C.encodeQuorumReceipt);
    assert.strictEqual(new Set(encoded).size, receipts.length);
    assert.strictEqual(
      new Set(Arr.map(receipts, C.quorumReceiptDigest)).size,
      receipts.length
    );
    for (const x of receipts) assert.isTrue(S.is(C.QuorumReceipt)(x));
    assert.isFalse(
      S.is(C.QuorumReceipt)({ ...base, sortedCheckerDigests: ["b", "a"] })
    );
    assert.isFalse(
      S.is(C.QuorumReceipt)({ ...base, sortedCheckerDigests: ["𝔸", "￿"] })
    );
    assert.isTrue(
      S.is(C.QuorumReceipt)({ ...base, sortedCheckerDigests: ["￿", "𝔸"] })
    );
  });

  it("decodes strictly and rejects excess or malformed fields", () => {
    assert.isTrue(Result.isSuccess(C.decodeKernelQuorumInput(baseline)));
    const bad: ReadonlyArray<unknown> = [
      { ...baseline, extra: true },
      { ...baseline, policy: { ...baseline.policy, extra: 1 } },
      { ...baseline, policy: { ...baseline.policy, minDistinctKernels: -1 } },
      { ...baseline, layers: { ...baseline.layers, primary: "proven" } },
      { ...baseline, layers: { ...baseline.layers, mutantScore: 0.5 } },
      { ...baseline, attestations: [{ ...attest("k1"), verdict: "proven" }] },
      { ...baseline, attestations: [{ ...attest("k1"), specHash: "abc" }] },
      { ...baseline, attestations: [{ ...attest("k1"), kernelId: "" }] },
      { ...baseline, attestations: [{ ...attest("k1"), extra: 0 }] },
      Rec.remove(baseline, "specHash"),
    ];
    for (const raw of bad)
      assert.isTrue(Result.isFailure(C.decodeKernelQuorumInput(raw)));
  });

  it("rejects verdicts whose acceptance disagrees with refusals or outcome", () => {
    const is = S.is(C.QuorumVerdict);
    assert.isFalse(
      is({
        verdict: "proven",
        accepted: true,
        refusals: [{ check: "spec-binding", reason: "x" }],
      })
    );
    assert.isFalse(is({ verdict: "proven", accepted: false, refusals: [] }));
    assert.isFalse(is({ verdict: "rejected", accepted: true, refusals: [] }));
    assert.isFalse(
      is({
        verdict: "proven",
        accepted: false,
        refusals: [{ check: "spec-binding", reason: "x" }],
      })
    );
  });
});
