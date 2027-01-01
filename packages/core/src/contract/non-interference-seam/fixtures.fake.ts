import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";

export type Input = C.NonInterferenceSeamInput;
type Run = C.NonInterferenceRun;
export type PublicOut = C.PublicExecutionOutput;
type Policy = C.NonInterferencePolicy;
export type Code = C.NonInterferenceViolationCode;

export interface AdversarialCase {
  readonly name: string;
  readonly expectedCodes: ReadonlyArray<Code>;
  readonly build: (t: Tape) => Input;
}

export const MAX_U128 = (1n << 128n) - 1n;

export const BARE_OUTPUT: PublicOut = {
  onChainState: { strikeE6: 1 },
  amounts: { cut: "10", fee: "5" },
  events: [],
};

export const NUMERIC_SLOT = '"<numeric-slot>"';

export const NUMERIC_OUTPUT: PublicOut = {
  ...BARE_OUTPUT,
  onChainState: { reserve: "<numeric-slot>" },
};

export const evaluateChecked = (input: Input): C.NonInterferenceVerdict => {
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

export const codesOf = (v: C.NonInterferenceVerdict): ReadonlyArray<Code> =>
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

export const genValidScenario = (t: Tape): Input => {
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

export const nonInterferenceOps = {
  makePublicOutput,
  makeTwoRun,
  presenceCases,
  withOutputs,
};
