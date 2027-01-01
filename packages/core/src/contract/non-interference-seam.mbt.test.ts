import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

type Input = C.NonInterferenceSeamInput;
type Run = C.NonInterferenceRun;
type PublicOut = C.PublicExecutionOutput;
type Policy = C.NonInterferencePolicy;
type Code = C.NonInterferenceViolationCode;

const MAX_U128 = (1n << 128n) - 1n;

const evaluateChecked = (input: Input): C.NonInterferenceVerdict => {
  const v = C.evaluateNonInterferenceSeam(input);
  const json = S.encodeSync(S.fromJsonString(C.NonInterferenceSeamInput))(
    input
  );
  assert.deepStrictEqual(C.evaluateNonInterferenceSeamJson(json), v);
  assert.isTrue(Result.isSuccess(S.decodeResult(C.NonInterferenceVerdict)(v)));
  assert.strictEqual(v.accepted, v.witnesses.length === 0);
  assert.strictEqual(v.accepted, v.publicOutputDigest !== null);
  return v;
};

const codesOf = (v: C.NonInterferenceVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.witnesses, (w) => w.code)), Order.String);

const basePolicy = (overrides?: Partial<Policy>): Policy => ({
  declaredChannels: ["returnData"],
  requiredPublicStateFields: ["poolStateHash", "strikeE6", "impliedSpot"],
  allowedPublicStateFields: [
    "poolStateHash",
    "strikeE6",
    "impliedSpot",
    "status",
  ],
  requiredAmountFields: ["protocolRebate"],
  allowedAmountFields: ["protocolRebate", "keeperTip"],
  declaredEventNames: ["OrderFilled", "FeeSettled"],
  requiredPerturbedPrivateFields: ["volSurface.atmVol"],
  ...overrides,
});

type OutVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | ReadonlyArray<OutVal>
  | { readonly [key: string]: OutVal };

const makePublicOutput = (
  t: Tape,
  overrides?: {
    readonly onChainState?: Record<string, OutVal>;
    readonly cut?: string;
    readonly fee?: string;
    readonly additional?: Record<string, string>;
    readonly events?: ReadonlyArray<C.PublicEmittedEvent>;
    readonly channels?: Record<string, OutVal>;
  }
): PublicOut => {
  const strike = 100_000_000 + t.int(0, 50_000_000);
  const cut = overrides?.cut ?? String(t.int(1_000, 250_000));
  const fee = overrides?.fee ?? String(t.int(500, 50_000));
  const rebate = String(t.int(10, 5_000));
  return {
    onChainState: overrides?.onChainState ?? {
      poolStateHash: `state-${String(strike)}`,
      strikeE6: strike,
      impliedSpot: C.encodeIeee754F64(102.5 + t.int(0, 50) * 0.25),
      status: "active",
    },
    amounts: {
      cut,
      fee,
      additional: overrides?.additional ?? { protocolRebate: rebate },
    },
    events: overrides?.events ?? [
      {
        seq: 1,
        name: "OrderFilled",
        payload: {
          orderId: `ord-${String(strike)}`,
          cut,
          notionalBits: C.encodeIeee754F64(1000.0),
        },
      },
      {
        seq: 2,
        name: "FeeSettled",
        payload: {
          fee,
          recipient: "TreasuryVault",
        },
      },
    ],
    channels: overrides?.channels ?? {
      returnData: { ok: true, code: 0 },
    },
  };
};

const genValidScenario = (t: Tape): Input => {
  const strike = 100_000_000 + t.int(0, 10_000_000);
  const publicInput = {
    asset: "NVDA-2026-CALL",
    strikeE6: strike,
    expiryTs: 1_790_000_000,
    stakeLamports: "5000000",
  };
  const sharedOut = makePublicOutput(t);
  const pertCount = t.int(1, 3);
  const baseVol = 20 + t.int(0, 30);
  const runs: Array<Run> = [
    {
      runId: "baseline",
      publicInput,
      privateInput: {
        volSurface: {
          atmVol: C.encodeIeee754F64(baseVol / 100),
          skew25d: -0.04,
          wingCurvature: 0.015,
        },
        dealerAlphaBps: 12,
      },
      publicOutput: sharedOut,
    },
  ];
  for (let i = 1; i <= pertCount; i += 1) {
    runs.push({
      runId: `perturbed-${String(i)}`,
      publicInput,
      privateInput: {
        volSurface: {
          atmVol: C.encodeIeee754F64((baseVol + i * 7) / 100),
          skew25d: -0.04 + i * 0.025,
          wingCurvature: 0.015 + i * 0.005,
        },
        dealerAlphaBps: 12 + i * 19,
      },
      publicOutput: sharedOut,
    });
  }
  return {
    schemaVersion: C.NON_INTERFERENCE_SCHEMA_VERSION,
    law: C.EQUITY_NON_INTERFERENCE_LAW,
    seamId: "optionhouse-equity-ni",
    assetId: "NVDA-2026-CALL",
    policy: basePolicy(),
    runs,
  };
};

interface AdversarialCase {
  readonly name: string;
  readonly expectedCodes: ReadonlyArray<Code>;
  readonly build: (t: Tape) => Input;
}

const makeTwoRun = (
  t: Tape,
  overrides?: {
    readonly policy?: Partial<Policy> | undefined;
    readonly omitPolicy?: boolean;
    readonly run0?: Partial<Run>;
    readonly run1?: Partial<Run>;
    readonly extraRuns?: ReadonlyArray<Run>;
  }
): Input => {
  const pubIn = {
    asset: "AAPL-2026-PUT",
    strikeE6: 200_000_000,
    stakeLamports: "1000000",
  };
  const out = makePublicOutput(t, { cut: "10000", fee: "2500" });
  const r0: Run = {
    runId: "baseline",
    publicInput: pubIn,
    privateInput: {
      volSurface: { atmVol: 0.25, skew: -0.03 },
      dealerInventory: 100,
    },
    publicOutput: out,
    ...overrides?.run0,
  };
  const r1: Run = {
    runId: "perturbed-1",
    publicInput: pubIn,
    privateInput: {
      volSurface: { atmVol: 0.55, skew: 0.09 },
      dealerInventory: -500,
    },
    publicOutput: out,
    ...overrides?.run1,
  };
  return {
    schemaVersion: C.NON_INTERFERENCE_SCHEMA_VERSION,
    law: C.EQUITY_NON_INTERFERENCE_LAW,
    seamId: "equity-ni-adversarial",
    assetId: "AAPL-2026-PUT",
    ...(overrides?.omitPolicy ? {} : { policy: basePolicy(overrides?.policy) }),
    runs: [r0, r1, ...(overrides?.extraRuns ?? [])],
  };
};

const withOutputs = (t: Tape, left: PublicOut, right: PublicOut): Input => {
  const { policy: _policy, ...base } = makeTwoRun(t);
  return {
    ...base,
    runs: [
      { ...Arr.getUnsafe(base.runs, 0), publicOutput: left },
      { ...Arr.getUnsafe(base.runs, 1), publicOutput: right },
    ],
  };
};

const presenceCases = (
  field: string,
  code: Code,
  absent: PublicOut,
  empty: PublicOut
): ReadonlyArray<AdversarialCase> => [
  {
    name: `${field}-empty-object-introduced`,
    expectedCodes: ["missing-public-field", code],
    build: (t) => withOutputs(t, absent, empty),
  },
  {
    name: `${field}-empty-object-removed`,
    expectedCodes: ["missing-public-field", code],
    build: (t) => withOutputs(t, empty, absent),
  },
];

const BARE_OUTPUT: PublicOut = {
  onChainState: { strikeE6: 1 },
  amounts: { cut: "10", fee: "5" },
  events: [],
};

const NUMERIC_SLOT = '"<numeric-slot>"';
const NUMERIC_OUTPUT: PublicOut = {
  ...BARE_OUTPUT,
  onChainState: { reserve: "<numeric-slot>" },
};

const ADVERSARIAL_CASES: ReadonlyArray<AdversarialCase> = [
  ...presenceCases("additional", "amount-divergence", BARE_OUTPUT, {
    ...BARE_OUTPUT,
    amounts: { ...BARE_OUTPUT.amounts, additional: {} },
  }),
  ...presenceCases("channels", "channel-divergence", BARE_OUTPUT, {
    ...BARE_OUTPUT,
    channels: {},
  }),
  {
    name: "insufficient-runs-single-run",
    expectedCodes: ["insufficient-runs"],
    build: (t) => {
      const base = makeTwoRun(t);
      return { ...base, runs: [Arr.getUnsafe(base.runs, 0)] };
    },
  },
  {
    name: "duplicate-run-id",
    expectedCodes: ["duplicate-run-id"],
    build: (t) => makeTwoRun(t, { run1: { runId: "baseline" } }),
  },
  {
    name: "public-input-mismatch",
    expectedCodes: ["public-input-mismatch"],
    build: (t) =>
      makeTwoRun(t, {
        run1: {
          publicInput: {
            asset: "AAPL-2026-PUT",
            strikeE6: 200_000_001,
            stakeLamports: "1000000",
          },
        },
      }),
  },
  {
    name: "empty-private-input",
    expectedCodes: ["empty-private-input", "missing-private-perturbation"],
    build: (t) =>
      makeTwoRun(t, {
        policy: { requiredPerturbedPrivateFields: ["dealerInventory"] },
        run0: { privateInput: {} },
        run1: { privateInput: { volSurface: { atmVol: 0.5 } } },
      }),
  },
  {
    name: "unperturbed-private-input-exact-copy",
    expectedCodes: [
      "unperturbed-private-input",
      "missing-private-perturbation",
    ],
    build: (t) =>
      makeTwoRun(t, {
        run1: {
          privateInput: {
            volSurface: { atmVol: 0.25, skew: -0.03 },
            dealerInventory: 100,
          },
        },
      }),
  },
  {
    name: "unperturbed-private-input-display-only-change",
    expectedCodes: [
      "unperturbed-private-input",
      "missing-private-perturbation",
    ],
    build: (t) =>
      makeTwoRun(t, {
        run0: {
          privateInput: {
            volSurface: { atmVol: C.encodeIeee754F64(0.25, "0.25") },
          },
        },
        run1: {
          privateInput: {
            volSurface: { atmVol: C.encodeIeee754F64(0.25, "0.2500") },
          },
        },
      }),
  },
  {
    name: "duplicate-private-input-across-perturbations",
    expectedCodes: ["duplicate-private-input"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r1 = Arr.getUnsafe(base.runs, 1);
      return {
        ...base,
        runs: [...base.runs, { ...r1, runId: "perturbed-2" }],
      };
    },
  },
  {
    name: "missing-required-private-perturbation",
    expectedCodes: ["missing-private-perturbation"],
    build: (t) =>
      makeTwoRun(t, {
        policy: { requiredPerturbedPrivateFields: ["volSurface.wingSmile"] },
      }),
  },
  {
    name: "cut-amount-divergence-1-lamport",
    expectedCodes: ["cut-amount-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      return {
        ...base,
        runs: [
          r0,
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              amounts: { ...r0.publicOutput.amounts, cut: "10001" },
            },
          },
        ],
      };
    },
  },
  {
    name: "fee-amount-divergence-1-lamport",
    expectedCodes: ["fee-amount-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      return {
        ...base,
        runs: [
          r0,
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              amounts: { ...r0.publicOutput.amounts, fee: "2501" },
            },
          },
        ],
      };
    },
  },
  {
    name: "additional-amount-divergence",
    expectedCodes: ["amount-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      return {
        ...base,
        runs: [
          r0,
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              amounts: {
                ...r0.publicOutput.amounts,
                additional: { protocolRebate: "99999" },
              },
            },
          },
        ],
      };
    },
  },
  {
    name: "public-state-1-ulp-ieee754-bit-divergence",
    expectedCodes: ["public-state-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const bumped = C.encodeIeee754F64(1.0 + Number.EPSILON);
      return {
        ...base,
        runs: [
          {
            ...r0,
            publicOutput: {
              ...r0.publicOutput,
              onChainState: {
                ...r0.publicOutput.onChainState,
                impliedSpot: C.encodeIeee754F64(1.0),
              },
            },
          },
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              onChainState: {
                ...r0.publicOutput.onChainState,
                impliedSpot: bumped,
              },
            },
          },
        ],
      };
    },
  },
  {
    name: "public-state-signed-zero-bit-divergence",
    expectedCodes: ["non-canonical-public-value", "public-state-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      return {
        ...base,
        runs: [
          {
            ...r0,
            publicOutput: {
              ...r0.publicOutput,
              onChainState: {
                ...r0.publicOutput.onChainState,
                impliedSpot: C.encodeIeee754F64(0),
              },
            },
          },
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              onChainState: {
                ...r0.publicOutput.onChainState,
                impliedSpot: C.encodeIeee754F64(-0),
              },
            },
          },
        ],
      };
    },
  },
  {
    name: "ieee754-nan-even-when-identical-across-runs",
    expectedCodes: ["nan-public-value"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const nanBits = { kind: "f64", bits: "7ff8000000000000" } as const;
      const outWithNan: PublicOut = {
        ...r0.publicOutput,
        onChainState: {
          ...r0.publicOutput.onChainState,
          impliedSpot: nanBits,
        },
      };
      return {
        ...base,
        runs: [
          { ...r0, publicOutput: outWithNan },
          { ...Arr.getUnsafe(base.runs, 1), publicOutput: outWithNan },
        ],
      };
    },
  },
  {
    name: "ieee754-display-covert-channel-rejected",
    expectedCodes: ["non-canonical-public-value"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      return {
        ...base,
        runs: [
          {
            ...r0,
            publicOutput: {
              ...r0.publicOutput,
              onChainState: {
                ...r0.publicOutput.onChainState,
                impliedSpot: C.encodeIeee754F64(1.0, "secret-vol-0.25"),
              },
            },
          },
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              onChainState: {
                ...r0.publicOutput.onChainState,
                impliedSpot: C.encodeIeee754F64(1.0, "secret-vol-0.55"),
              },
            },
          },
        ],
      };
    },
  },
  {
    name: "non-canonical-amount-strings-and-nan-text",
    expectedCodes: ["nan-public-value", "non-canonical-public-value"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const badAmountsOut: PublicOut = {
        ...r0.publicOutput,
        amounts: {
          cut: "NaN",
          fee: "002500",
          additional: { protocolRebate: (MAX_U128 + 1n).toString() },
        },
      };
      return {
        ...base,
        runs: [
          { ...r0, publicOutput: badAmountsOut },
          { ...Arr.getUnsafe(base.runs, 1), publicOutput: badAmountsOut },
        ],
      };
    },
  },
  {
    name: "event-count-mismatch",
    expectedCodes: ["event-count-mismatch"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      return {
        ...base,
        runs: [
          r0,
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              events: [Arr.getUnsafe(r0.publicOutput.events, 0)],
            },
          },
        ],
      };
    },
  },
  {
    name: "event-payload-divergence-and-reordering",
    expectedCodes: ["event-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const e0 = Arr.getUnsafe(r0.publicOutput.events, 0);
      const e1 = Arr.getUnsafe(r0.publicOutput.events, 1);
      return {
        ...base,
        runs: [
          r0,
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              events: [
                {
                  ...e0,
                  payload: { ...e0.payload, leakedVol: 0.55 },
                },
                e1,
              ],
            },
          },
        ],
      };
    },
  },
  {
    name: "event-payload-value-bit-divergence",
    expectedCodes: ["event-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const e0 = Arr.getUnsafe(r0.publicOutput.events, 0);
      const e1 = Arr.getUnsafe(r0.publicOutput.events, 1);
      return {
        ...base,
        runs: [
          r0,
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              events: [
                {
                  ...e0,
                  payload: {
                    ...e0.payload,
                    notionalBits: C.encodeIeee754F64(1000.0 + 1e-12),
                  },
                },
                e1,
              ],
            },
          },
        ],
      };
    },
  },
  {
    name: "non-monotonic-event-seq",
    expectedCodes: ["non-monotonic-event-seq"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const e0 = Arr.getUnsafe(r0.publicOutput.events, 0);
      const e1 = Arr.getUnsafe(r0.publicOutput.events, 1);
      const badEvOut: PublicOut = {
        ...r0.publicOutput,
        events: [e0, { ...e1, seq: 1 }],
      };
      return {
        ...base,
        runs: [
          { ...r0, publicOutput: badEvOut },
          { ...Arr.getUnsafe(base.runs, 1), publicOutput: badEvOut },
        ],
      };
    },
  },
  {
    name: "undeclared-channel-in-channels-map",
    expectedCodes: ["undeclared-channel"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const withSideChannel: PublicOut = {
        ...r0.publicOutput,
        channels: {
          returnData: { ok: true, code: 0 },
          shadowLog: "side-channel",
        },
      };
      return {
        ...base,
        runs: [
          { ...r0, publicOutput: withSideChannel },
          { ...Arr.getUnsafe(base.runs, 1), publicOutput: withSideChannel },
        ],
      };
    },
  },
  {
    name: "undeclared-state-field-and-event-name",
    expectedCodes: ["undeclared-channel"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const undeclaredOut: PublicOut = {
        ...r0.publicOutput,
        onChainState: {
          ...r0.publicOutput.onChainState,
          hiddenDebugSlot: 7,
        },
        events: [
          ...r0.publicOutput.events,
          { seq: 3, name: "DebugVolDump", payload: { tag: "x" } },
        ],
      };
      return {
        ...base,
        runs: [
          { ...r0, publicOutput: undeclaredOut },
          { ...Arr.getUnsafe(base.runs, 1), publicOutput: undeclaredOut },
        ],
      };
    },
  },
  {
    name: "channel-divergence-on-declared-channel",
    expectedCodes: ["channel-divergence"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      return {
        ...base,
        runs: [
          r0,
          {
            ...Arr.getUnsafe(base.runs, 1),
            publicOutput: {
              ...r0.publicOutput,
              channels: { returnData: { ok: true, code: 1 } },
            },
          },
        ],
      };
    },
  },
  {
    name: "missing-required-public-state-and-amount-fields",
    expectedCodes: ["missing-public-field"],
    build: (t) => {
      const base = makeTwoRun(t);
      const r0 = Arr.getUnsafe(base.runs, 0);
      const missingOut: PublicOut = {
        ...r0.publicOutput,
        onChainState: {
          poolStateHash: "h1",
          strikeE6: 200_000_000,
        },
        amounts: {
          cut: "10000",
          fee: "2500",
          additional: {},
        },
      };
      return {
        ...base,
        runs: [
          { ...r0, publicOutput: missingOut },
          { ...Arr.getUnsafe(base.runs, 1), publicOutput: missingOut },
        ],
      };
    },
  },
  {
    name: "invalid-policy-required-field-not-allowed",
    expectedCodes: ["invalid-policy", "undeclared-channel"],
    build: (t) =>
      makeTwoRun(t, {
        policy: {
          requiredPublicStateFields: ["poolStateHash", "strikeE6"],
          allowedPublicStateFields: ["poolStateHash", "impliedSpot", "status"],
        },
      }),
  },
  {
    name: "invalid-policy-duplicate-declared-channels",
    expectedCodes: ["invalid-policy"],
    build: (t) =>
      makeTwoRun(t, {
        policy: {
          declaredChannels: ["returnData", "returnData"],
        },
      }),
  },
];

const MALFORMED_JSON: ReadonlyArray<(s: string) => string> = [
  (s) => Str.slice(0, -1)(s),
  (s) => `${s} extra`,
  (s) => Str.replace('"assetId":', '"assetId":"dup","assetId":')(s),
  (s) => Str.replace('"schemaVersion":', '"rogueRoot":1,"schemaVersion":')(s),
  (s) =>
    Str.replace(
      `"${C.EQUITY_NON_INTERFERENCE_LAW}"`,
      '"wrong_non_interference_law"'
    )(s),
  (s) =>
    Str.replace(
      `"${C.NON_INTERFERENCE_SCHEMA_VERSION}"`,
      '"non-interference-seam/999"'
    )(s),
];

describe("non-interference-seam contract (equity_non_interference MBT)", () => {
  it.effect(
    "accepts randomized bit-identical public outputs across arbitrary private vol-surface perturbations",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_2001,
          runs: 48,
          gen: genValidScenario,
          prop: (input) =>
            Effect.sync(() => {
              const decoded = C.decodeNonInterferenceSeamInput(input);
              assert.isTrue(Result.isSuccess(decoded));
              const v = evaluateChecked(input);
              assert.isTrue(v.accepted, JSON.stringify(v.witnesses));
              assert.strictEqual(v.law, C.EQUITY_NON_INTERFERENCE_LAW);
              assert.strictEqual(v.evaluatedRuns, input.runs.length);
              assert.strictEqual(
                v.comparedPerturbations,
                input.runs.length - 1
              );
              assert.isNotNull(v.publicOutputDigest);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "catches every adversarial non-interference, bit-divergence, NaN, canonicality, and undeclared-channel violation",
    () =>
      checkTapeRuns({
        seed: 0x0288_2002,
        runs: ADVERSARIAL_CASES.length * 2,
        concurrency: 1,
        gen: (t, run) => {
          const c = Arr.getUnsafe(
            ADVERSARIAL_CASES,
            run % ADVERSARIAL_CASES.length
          );
          return { name: c.name, input: c.build(t), expected: c.expectedCodes };
        },
        prop: ({ name, input, expected }) =>
          Effect.sync(() => {
            const v = evaluateChecked(input);
            assert.isFalse(v.accepted, `case ${name} unexpectedly accepted`);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...expected], Order.String),
              `case ${name}: ${JSON.stringify(v.witnesses)}`
            );
          }),
      }),
    30_000
  );

  it.effect(
    "catches programmatic native NaN, -0, Infinity, non-plain objects, undeclared raw channels, and missing raw fields",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_2003,
          runs: 16,
          gen: genValidScenario,
          prop: (input) =>
            Effect.sync(() => {
              const r0 = Arr.getUnsafe(input.runs, 0);
              const r1 = Arr.getUnsafe(input.runs, 1);

              const vNativeNan = C.evaluateNonInterferenceSeam({
                ...input,
                runs: [
                  {
                    ...r0,
                    publicOutput: {
                      ...r0.publicOutput,
                      onChainState: {
                        ...r0.publicOutput.onChainState,
                        impliedSpot: Number.NaN,
                      },
                    },
                  },
                  {
                    ...r1,
                    publicOutput: {
                      ...r1.publicOutput,
                      onChainState: {
                        ...r1.publicOutput.onChainState,
                        impliedSpot: Number.NaN,
                      },
                    },
                  },
                ],
              });
              assert.isFalse(vNativeNan.accepted);
              assert.deepStrictEqual(codesOf(vNativeNan), ["nan-public-value"]);

              const vNegZero = C.evaluateNonInterferenceSeam({
                ...input,
                runs: [
                  {
                    ...r0,
                    publicOutput: {
                      ...r0.publicOutput,
                      onChainState: {
                        ...r0.publicOutput.onChainState,
                        impliedSpot: 0,
                      },
                    },
                  },
                  {
                    ...r1,
                    publicOutput: {
                      ...r1.publicOutput,
                      onChainState: {
                        ...r1.publicOutput.onChainState,
                        impliedSpot: -0,
                      },
                    },
                  },
                ],
              });
              assert.isFalse(vNegZero.accepted);
              assert.deepStrictEqual(codesOf(vNegZero), [
                "non-canonical-public-value",
                "public-state-divergence",
              ]);

              const vNonPlain = C.evaluateNonInterferenceSeam({
                ...input,
                runs: [
                  {
                    ...r0,
                    publicOutput: {
                      ...r0.publicOutput,
                      onChainState: {
                        ...r0.publicOutput.onChainState,
                        impliedSpot: new Date(0),
                      },
                    },
                  },
                  {
                    ...r1,
                    publicOutput: {
                      ...r1.publicOutput,
                      onChainState: {
                        ...r1.publicOutput.onChainState,
                        impliedSpot: new Date(0),
                      },
                    },
                  },
                ],
              });
              assert.isFalse(vNonPlain.accepted);
              assert.isTrue(
                codesOf(vNonPlain).includes("non-canonical-public-value")
              );

              const { cut: _cut, ...amountsWithoutCut } =
                r0.publicOutput.amounts;
              const rawMissingCut = {
                ...input,
                runs: [
                  {
                    ...r0,
                    publicOutput: {
                      ...r0.publicOutput,
                      amounts: amountsWithoutCut,
                    },
                  },
                  ...input.runs.slice(1),
                ],
              };
              const vMissingCut = C.evaluateNonInterferenceSeamJson(
                JSON.stringify(rawMissingCut)
              );
              assert.isFalse(vMissingCut.accepted);
              assert.deepStrictEqual(codesOf(vMissingCut), [
                "missing-public-field",
              ]);
              assert.strictEqual(
                vMissingCut.witnesses[0]?.fieldPath,
                "amounts.cut"
              );

              const rawExtraChan = {
                ...input,
                runs: [
                  r0,
                  {
                    ...r1,
                    publicOutput: {
                      ...r1.publicOutput,
                      covertChannel: "leaked-bits",
                    },
                  },
                ],
              };
              const vExtraChan = C.evaluateNonInterferenceSeamJson(
                JSON.stringify(rawExtraChan)
              );
              assert.isFalse(vExtraChan.accepted);
              assert.deepStrictEqual(codesOf(vExtraChan), [
                "undeclared-channel",
              ]);
              assert.strictEqual(
                vExtraChan.witnesses[0]?.channel,
                "covertChannel"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "verifies live evaluators via verifyEquityNonInterference including shared-output aliasing, input mutation, and thrown errors",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_2004,
          runs: 20,
          gen: (t) => ({
            strike: 100_000_000 + t.int(0, 10_000_000),
            stake: 500_000 + t.int(0, 500_000),
            v0: t.int(15, 35) / 100,
            v1: t.int(40, 70) / 100,
            v2: t.int(75, 99) / 100,
          }),
          prop: ({ strike, stake, v0, v1, v2 }) =>
            Effect.sync(() => {
              const publicInput = { strikeE6: strike, stake };
              const clean = C.verifyEquityNonInterference({
                seamId: "equity-runner",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [
                  { volSurface: { atmVol: v1 } },
                  { volSurface: { atmVol: v2 } },
                ],
                policy: {
                  requiredPerturbedPrivateFields: ["volSurface.atmVol"],
                },
                evaluate: ({ publicInput: p }) => {
                  const s = Number(p["stake"]);
                  return {
                    onChainState: { strikeE6: p["strikeE6"] },
                    amounts: {
                      cut: String(Math.floor(s / 100)),
                      fee: String(Math.floor(s / 200)),
                    },
                    events: [
                      {
                        seq: 0,
                        name: "Filled",
                        payload: { stake: s },
                      },
                    ],
                  };
                },
              });
              assert.isTrue(clean.accepted, JSON.stringify(clean.witnesses));

              const sharedMutable = {
                onChainState: { strikeE6: strike },
                amounts: { cut: "0", fee: "100" },
                events: Arr.empty<C.PublicEmittedEvent>(),
              };
              const aliasedLeak = C.verifyEquityNonInterference({
                seamId: "equity-runner-aliased",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [{ volSurface: { atmVol: v1 } }],
                evaluate: ({ privateInput: priv }) => {
                  const vs = priv["volSurface"];
                  const vol =
                    typeof vs === "object" && vs !== null && "atmVol" in vs
                      ? Number(vs.atmVol)
                      : 0;
                  sharedMutable.amounts.cut = String(Math.round(vol * 1000));
                  return sharedMutable;
                },
              });
              assert.isFalse(aliasedLeak.accepted);
              assert.deepStrictEqual(codesOf(aliasedLeak), [
                "cut-amount-divergence",
              ]);
              assert.deepStrictEqual(
                aliasedLeak.witnesses[0]?.privateDeltaFields,
                ["volSurface.atmVol"]
              );

              const mutated = C.verifyEquityNonInterference({
                seamId: "equity-runner-mutate",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [{ volSurface: { atmVol: v1 } }],
                evaluate: ({ publicInput: p }) => {
                  p["stake"] = 0;
                  return {
                    onChainState: { strikeE6: strike },
                    amounts: { cut: "10", fee: "5" },
                    events: [],
                  };
                },
              });
              assert.isFalse(mutated.accepted);
              assert.deepStrictEqual(codesOf(mutated), ["input-mutated"]);

              const thrown = C.verifyEquityNonInterference({
                seamId: "equity-runner-throw",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [{ volSurface: { atmVol: v1 } }],
                evaluate: () => {
                  throw new Error("pricing oracle crash");
                },
              });
              assert.isFalse(thrown.accepted);
              assert.deepStrictEqual(codesOf(thrown), ["runtime-error"]);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses JSON number lexemes that collide after conversion and keeps exact lexemes",
    () =>
      checkTapeRuns({
        seed: 0x0288_2006,
        runs: 40,
        concurrency: 1,
        gen: (t) => {
          const unsafe = 2n ** 53n + BigInt(t.int(0, 1_000_000));
          const tenths = t.int(1, 9);
          return {
            json: JSON.stringify(
              withOutputs(t, NUMERIC_OUTPUT, NUMERIC_OUTPUT)
            ),
            inexact: [
              `${unsafe}`,
              `-${unsafe}`,
              `${unsafe}.0`,
              `${unsafe}e0`,
              "9.007199254740993e15",
              `0.${tenths}0000000000000000001`,
              `${t.int(1, 1_000)}.00000000000000000000001`,
              `${tenths}e-400`,
              `-${tenths}e-400`,
              "1e309",
              "-1e309",
              `${tenths}E+${t.int(309, 9_999)}`,
              `-${tenths}${Str.repeat(309)("0")}.5`,
            ],
            exact: [
              ["9007199254740991", "9007199254740991.0"],
              ["-9007199254740991", "-90071992547409910e-1"],
              [`0.${tenths}`, `${tenths}.0E-1`],
              [`${tenths}e3`, `${tenths}000`],
              ["0", "0.000e+5"],
              [`"${unsafe}"`, `"${unsafe}"`],
              ['"\\\\\\"9007199254740993"', '"\\\\\\"9007199254740993"'],
            ],
          };
        },
        prop: ({ json, inexact, exact }) =>
          Effect.sync(() => {
            const render = (left: string, right: string): string =>
              Str.replace(
                NUMERIC_SLOT,
                right
              )(Str.replace(NUMERIC_SLOT, left)(json));
            for (const lexeme of inexact) {
              for (const text of [
                render(lexeme, "1"),
                render("1", lexeme),
                Str.replace(
                  '"strikeE6":200000000',
                  `"strikeE6":${lexeme}`
                )(render("1", "1")),
                Str.replace(
                  '"atmVol":0.25',
                  `"atmVol":${lexeme}`
                )(render("1", "1")),
              ]) {
                const v = C.evaluateNonInterferenceSeamJson(text);
                assert.isFalse(v.accepted, lexeme);
                assert.deepStrictEqual(codesOf(v), ["invalid-input"], lexeme);
                assert.strictEqual(v.witnesses[0]?.perturbedValue, lexeme);
              }
            }
            for (const [left = "", right = ""] of exact) {
              const same = C.evaluateNonInterferenceSeamJson(
                render(left, right)
              );
              assert.isTrue(same.accepted, JSON.stringify(same.witnesses));
              const diverged = C.evaluateNonInterferenceSeamJson(
                render(left, "7777")
              );
              assert.deepStrictEqual(codesOf(diverged), [
                "public-state-divergence",
              ]);
            }
            for (const lexeme of ["1e309", "-1e309"]) {
              const nested = C.evaluateNonInterferenceSeamJson(
                `{"label":"7e999","nested":[${lexeme}]}`
              );
              assert.strictEqual(nested.witnesses[0]?.perturbedValue, lexeme);
              const unterminated = C.evaluateNonInterferenceSeamJson(
                `{"nested":["${lexeme}`
              );
              assert.strictEqual(
                unterminated.witnesses[0]?.perturbedValue,
                "Unterminated string literal"
              );
            }
            const signedZero = C.evaluateNonInterferenceSeamJson(
              render("0", "-0")
            );
            assert.isFalse(signedZero.accepted);
            assert.deepStrictEqual(codesOf(signedZero), ["invalid-input"]);
            assert.include(
              signedZero.witnesses[0]?.message ?? "",
              "JSON number -0 "
            );
          }),
      }),
    30_000
  );

  it.effect(
    "refuses malformed, duplicate-key, wrong-law, and excess-property JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0288_2005,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidScenario(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateNonInterferenceSeamJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );
});
