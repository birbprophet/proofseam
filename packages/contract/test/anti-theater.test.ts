import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

type R = C.AntiTheaterReceipt;

const baseline: R = {
  premise: [1],
  witness: 1,
  kind: "universal",
  surface: {
    productionEntries: [0],
    calls: [
      [0, 1],
      [1, 2],
    ],
    verifiedFunction: 2,
    verifiedOutputField: 3,
    flows: [
      [3, 4],
      [4, 5],
    ],
    liveSinks: [5],
  },
  ratio: { mutantsKilled: 8, mutantsTotal: 10, minPct: 80 },
  observed: "proven",
  claimed: "proven",
  ledger: {
    entries: [
      { id: 1, active: true },
      { id: 2, active: true },
    ],
    differentialWitnesses: [1],
    humanSignOffs: [2],
  },
  source: "kernel",
  replayDigest: "abc",
  baseHash: "123",
  headHash: "123",
};

const failed = (r: R) =>
  Arr.map(C.acceptAntiTheaterReceipt(r).refusals, (x) => x.check);

const separations: ReadonlyArray<readonly [C.AntiTheaterCheckId, R]> = [
  ["non-vacuity", { ...baseline, premise: [] }],
  ["universal-statement", { ...baseline, kind: "groundRfl" }],
  [
    "callgraph-binding",
    { ...baseline, surface: { ...baseline.surface, flows: [[3, 4]] } },
  ],
  [
    "mutant-floor",
    { ...baseline, ratio: { ...baseline.ratio, mutantsKilled: 1 } },
  ],
  ["conclusive-status", { ...baseline, observed: "inconclusive" }],
  [
    "assumptions-closed",
    { ...baseline, ledger: { ...baseline.ledger, humanSignOffs: [3] } },
  ],
  ["kernel-replay", { ...baseline, source: "static", replayDigest: null }],
  ["digest-integrity", { ...baseline, headHash: "456" }],
];

const naive = (r: R) => r.claimed === "proven" && r.ratio.mutantsKilled > 0;

describe("AntiTheaterReceipt gate", () => {
  it("accepts the clean baseline with every check passing", () => {
    assert.deepStrictEqual(C.acceptAntiTheaterReceipt(baseline), {
      accepted: true,
      refusals: [],
    });
    const results = C.evaluateAntiTheaterChecks(baseline);
    assert.deepStrictEqual(
      Arr.map(results, (r) => r.check),
      [...C.ANTI_THEATER_CHECKS]
    );
    assert.isTrue(Arr.every(results, (r) => r.passed));
  });

  it("separates all eight checks with single-failure witnesses", () => {
    assert.deepStrictEqual(
      Arr.map(separations, ([c]) => c),
      [...C.ANTI_THEATER_CHECKS]
    );
    for (const [check, r] of separations) {
      assert.isTrue(naive(r));
      const verdict = C.acceptAntiTheaterReceipt(r);
      assert.isFalse(verdict.accepted);
      assert.deepStrictEqual(failed(r), [check]);
      assert.isTrue(S.is(C.AntiTheaterVerdict)(verdict));
      const passing = Arr.filter(
        C.evaluateAntiTheaterChecks(r),
        (x) => x.passed
      );
      assert.strictEqual(passing.length, 7);
    }
  });

  it("folds the naive claim and kill preconditions into their checks", () => {
    const cases: ReadonlyArray<readonly [C.AntiTheaterCheckId, R]> = [
      ["conclusive-status", { ...baseline, claimed: "assumed" }],
      [
        "mutant-floor",
        {
          ...baseline,
          ratio: { mutantsKilled: 0, mutantsTotal: 1, minPct: 0 },
        },
      ],
      [
        "mutant-floor",
        {
          ...baseline,
          ratio: { mutantsKilled: 0, mutantsTotal: 0, minPct: 0 },
        },
      ],
      [
        "mutant-floor",
        {
          ...baseline,
          ratio: { mutantsKilled: 11, mutantsTotal: 10, minPct: 80 },
        },
      ],
      ["non-vacuity", { ...baseline, witness: null }],
      ["kernel-replay", { ...baseline, replayDigest: "" }],
      ["kernel-replay", { ...baseline, source: "static" }],
      [
        "callgraph-binding",
        {
          ...baseline,
          surface: { ...baseline.surface, productionEntries: [] },
        },
      ],
    ];
    for (const [check, r] of cases) assert.deepStrictEqual(failed(r), [check]);
  });

  it("evaluates every check without short-circuiting", () => {
    const worst: R = {
      ...baseline,
      premise: [],
      kind: "groundRfl",
      surface: { ...baseline.surface, calls: [] },
      ratio: { mutantsKilled: 0, mutantsTotal: 0, minPct: 100 },
      observed: "unverified",
      ledger: { ...baseline.ledger, differentialWitnesses: [] },
      source: "static",
      headHash: "456",
    };
    assert.deepStrictEqual(failed(worst), [...C.ANTI_THEATER_CHECKS]);
  });

  it("ignores inactive unlinked assumptions and keeps the floor exact", () => {
    const inactive: R = {
      ...baseline,
      ledger: {
        entries: [{ id: 9, active: false }],
        differentialWitnesses: [],
        humanSignOffs: [],
      },
    };
    const huge = Number.MAX_SAFE_INTEGER;
    const exact: R = {
      ...baseline,
      ratio: { mutantsKilled: huge, mutantsTotal: huge, minPct: 100 },
    };
    const cyclic: R = {
      ...baseline,
      surface: {
        ...baseline.surface,
        calls: [
          [0, 0],
          [0, 1],
          [1, 0],
          [1, 2],
        ],
      },
    };
    for (const r of [inactive, exact, cyclic])
      assert.isTrue(C.acceptAntiTheaterReceipt(r).accepted);
    const below: R = {
      ...baseline,
      ratio: { mutantsKilled: huge - 1, mutantsTotal: huge, minPct: 100 },
    };
    assert.deepStrictEqual(failed(below), ["mutant-floor"]);
  });

  it("decodes strictly and rejects excess or malformed fields", () => {
    const ok = C.decodeAntiTheaterReceipt(baseline);
    assert.isTrue(Result.isSuccess(ok));
    const bad: ReadonlyArray<unknown> = [
      { ...baseline, extra: true },
      { ...baseline, ratio: { ...baseline.ratio, extra: 1 } },
      {
        ...baseline,
        ledger: {
          ...baseline.ledger,
          entries: [{ id: 1, active: true, x: 0 }],
        },
      },
      { ...baseline, ratio: { ...baseline.ratio, mutantsKilled: -1 } },
      { ...baseline, ratio: { ...baseline.ratio, mutantsTotal: Number.NaN } },
      { ...baseline, ratio: { ...baseline.ratio, minPct: 0.5 } },
      { ...baseline, witness: -1 },
      { ...baseline, surface: { ...baseline.surface, calls: [[0, 1, 2]] } },
      { ...baseline, kind: "existential" },
      { ...baseline, source: "oracle" },
      { ...baseline, observed: "verified" },
      Rec.remove(baseline, "headHash"),
    ];
    for (const raw of bad)
      assert.isTrue(Result.isFailure(C.decodeAntiTheaterReceipt(raw)));
  });

  it("rejects verdicts whose acceptance disagrees with refusals", () => {
    const is = S.is(C.AntiTheaterVerdict);
    assert.isFalse(
      is({
        accepted: true,
        refusals: [{ check: "kernel-replay", reason: "x" }],
      })
    );
    assert.isFalse(is({ accepted: false, refusals: [] }));
  });
});
