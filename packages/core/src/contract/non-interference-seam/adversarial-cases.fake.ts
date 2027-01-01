import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import {
  type AdversarialCase,
  BARE_OUTPUT,
  MAX_U128,
  nonInterferenceOps,
  type PublicOut,
} from "./fixtures.fake.ts";

const { makeTwoRun, presenceCases } = nonInterferenceOps;

export const ADVERSARIAL_CASES: ReadonlyArray<AdversarialCase> = [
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
