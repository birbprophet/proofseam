import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import {
  type AdversarialCase,
  basePolicy,
  BIG_EQUITY_BASE,
  type Input,
  type Policy,
  revertPersistenceOps,
  type State,
} from "./fixtures.fake.ts";

const { healthyState, makeCleanSingleStep } = revertPersistenceOps;

const HALTED_STATE: State = {
  halted: true,
  tripCount: 1,
  peakEquity: "1000000",
  currentEquity: "900000",
  trippedAtSlot: 50,
  trippedAtTimestampMs: 1_780_000_000_000,
  tripReason: "drawdown",
};

const EVIDENCE_KINDS = [
  "fillOrder",
  "openPosition",
  "closePosition",
  "settle",
  "withdraw",
  "markToMarket",
  "riskCheck",
] as const;

const withoutEvaluatedEquity = (input: Input): Input => ({
  ...input,
  steps: Arr.map(input.steps, ({ evaluatedEquity: _e, ...step }) => step),
});

const EXPOSURE_POLICY: Partial<Policy> = {
  additionalThresholds: [
    { metric: "maxExposure", maxValue: "5000", comparison: "gte" },
  ],
};

export const POLICY_AND_REVERT_CASES: ReadonlyArray<AdversarialCase> = [
  ...Arr.map(
    C.MANDATORY_GUARDED_ACTIONS,
    (dropped): AdversarialCase => ({
      name: `policy-drops-mandatory-guarded-${dropped}-while-halted`,
      expectedCodes: [
        "invalid-policy",
        "action-allowed-while-halted",
        "subsequent-action-past-breach",
      ],
      build: () =>
        makeCleanSingleStep(1_000_000n, 900_000n, {
          policy: {
            guardedActions: [
              "settle",
              ...Arr.filter(C.MANDATORY_GUARDED_ACTIONS, (a) => a !== dropped),
            ],
          },
          initial: HALTED_STATE,
          step: { kind: dropped },
        }),
    })
  ),
  {
    name: "policy-only-withdraw-executes-fillorder-while-halted",
    expectedCodes: [
      "invalid-policy",
      "action-allowed-while-halted",
      "subsequent-action-past-breach",
    ],
    build: () =>
      makeCleanSingleStep(1_000_000n, 900_000n, {
        policy: { guardedActions: ["withdraw"] },
        initial: HALTED_STATE,
      }),
  },
  {
    name: "policy-extends-guarded-actions-with-settle",
    expectedCodes: [
      "action-allowed-while-halted",
      "subsequent-action-past-breach",
    ],
    build: () =>
      makeCleanSingleStep(1_000_000n, 900_000n, {
        policy: {
          guardedActions: ["settle", ...C.MANDATORY_GUARDED_ACTIONS],
        },
        initial: HALTED_STATE,
        step: { kind: "settle" },
      }),
  },
  ...Arr.flatMap(EVIDENCE_KINDS, (kind): ReadonlyArray<AdversarialCase> => [
    {
      name: `reverted-${kind}-omits-equity-evidence`,
      expectedCodes: ["missing-evaluation-evidence"],
      build: () =>
        withoutEvaluatedEquity(
          makeCleanSingleStep(1_000_000n, 950_000n, {
            step: { kind, txOutcome: "reverted", actionExecuted: false },
          })
        ),
    },
    {
      name: `reverted-${kind}-hides-numeric-breach-behind-flags`,
      expectedCodes: ["trip-rolled-back-on-revert", "breach-unpersisted"],
      build: () =>
        makeCleanSingleStep(1_000_000n, 950_000n, {
          step: {
            kind,
            txOutcome: "reverted",
            actionExecuted: false,
            evaluatedEquity: "850000",
          },
        }),
    },
  ]),
  {
    name: "committed-step-omits-equity-evidence",
    expectedCodes: ["missing-evaluation-evidence"],
    build: () =>
      withoutEvaluatedEquity(makeCleanSingleStep(1_000_000n, 950_000n)),
  },
  {
    name: "reverted-step-omits-declared-metric-evidence",
    expectedCodes: ["missing-required-metric"],
    build: () => {
      const init = healthyState(1_000_000n, 950_000n, { maxExposure: "100" });
      return makeCleanSingleStep(1_000_000n, 950_000n, {
        policy: EXPOSURE_POLICY,
        initial: init,
        step: { txOutcome: "reverted", actionExecuted: false },
      });
    },
  },
  {
    name: "reverted-step-metric-evidence-breaches",
    expectedCodes: ["trip-rolled-back-on-revert", "breach-unpersisted"],
    build: () => {
      const init = healthyState(1_000_000n, 950_000n, { maxExposure: "100" });
      return makeCleanSingleStep(1_000_000n, 950_000n, {
        policy: EXPOSURE_POLICY,
        initial: init,
        step: {
          txOutcome: "reverted",
          actionExecuted: false,
          evaluatedMetrics: { maxExposure: "5000" },
        },
      });
    },
  },
  {
    name: "committed-reset-omits-equity-evidence",
    expectedCodes: ["missing-evaluation-evidence"],
    build: () =>
      withoutEvaluatedEquity(
        makeCleanSingleStep(1_000_000n, 900_000n, {
          initial: HALTED_STATE,
          step: {
            actor: "RiskCouncil",
            kind: "resetBreaker",
            actionExecuted: false,
            postState: {
              halted: false,
              tripCount: 1,
              peakEquity: "1000000",
              currentEquity: "900000",
            },
          },
        })
      ),
  },
  {
    name: "empty-trace",
    expectedCodes: ["empty-trace"],
    build: () => ({
      schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
      seamId: "breaker-empty",
      policy: basePolicy(),
      initialState: healthyState(1_000_000n, 1_000_000n),
      steps: [],
    }),
  },
  {
    name: "anchor-v2-fillorder-revert-swallowed-trip-and-subsequent-trade",
    expectedCodes: [
      "trip-rolled-back-on-revert",
      "breach-unpersisted",
      "subsequent-action-past-breach",
    ],
    build: (t) => {
      const peak = BIG_EQUITY_BASE + BigInt(t.int(1, 1_000_000));
      const preEq = (peak * 90n) / 100n;
      const breachedEq = (peak * 84n) / 100n;
      const init = healthyState(peak, preEq);
      const afterTrade = healthyState(peak, (peak * 88n) / 100n);
      return makeCleanSingleStep(peak, preEq, {
        step: {
          txId: "tx-anchor-revert-trip",
          kind: "fillOrder",
          txOutcome: "reverted",
          actionExecuted: false,
          attemptedTrip: true,
          breachObserved: true,
          evaluatedEquity: breachedEq.toString(),
          preState: init,
          postState: init,
        },
        extraSteps: [
          {
            txId: "tx-subsequent-fill-slips-through",
            slot: 101,
            timestampMs: 1_780_000_101_000,
            actor: "Trader2",
            kind: "fillOrder",
            txOutcome: "committed",
            actionExecuted: true,
            attemptedTrip: false,
            breachObserved: false,
            evaluatedEquity: afterTrade.currentEquity,
            preState: init,
            postState: afterTrade,
          },
        ],
      });
    },
  },
  {
    name: "reverted-attempted-trip-without-numeric-breach",
    expectedCodes: ["trip-rolled-back-on-revert"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "reverted",
          actionExecuted: false,
          attemptedTrip: true,
          breachObserved: false,
        },
      }),
  },
  {
    name: "reverted-tripbreaker-even-with-attemptedTrip-false",
    expectedCodes: ["trip-rolled-back-on-revert"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          kind: "tripBreaker",
          txOutcome: "reverted",
          actionExecuted: false,
          attemptedTrip: false,
          breachObserved: false,
        },
      }),
  },
  {
    name: "forged-reverted-tx-claiming-halted-state",
    expectedCodes: [
      "reverted-state-mutation",
      "trip-rolled-back-on-revert",
      "breach-unpersisted",
    ],
    build: () => {
      const init = healthyState(1_000_000n, 900_000n);
      return makeCleanSingleStep(1_000_000n, 900_000n, {
        step: {
          txOutcome: "reverted",
          actionExecuted: false,
          attemptedTrip: true,
          breachObserved: true,
          evaluatedEquity: "800000",
          preState: init,
          postState: {
            halted: true,
            tripCount: 1,
            peakEquity: "1000000",
            currentEquity: "900000",
            trippedAtSlot: 100,
            trippedAtTimestampMs: 1_780_000_100_000,
            tripReason: "forged-on-revert",
          },
        },
      });
    },
  },
  {
    name: "reverted-action-executed-true",
    expectedCodes: ["reverted-action-executed"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "reverted",
          actionExecuted: true,
        },
      }),
  },
  {
    name: "silent-breach-committed-and-executed",
    expectedCodes: ["breach-unpersisted", "action-executed-on-breach"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "committed",
          actionExecuted: true,
          attemptedTrip: false,
          breachObserved: false,
          postState: healthyState(1_000_000n, 850_000n),
        },
      }),
  },
  {
    name: "committed-trip-failed-to-persist-halted",
    expectedCodes: ["breach-unpersisted"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "committed-trip",
          actionExecuted: false,
          attemptedTrip: true,
          breachObserved: true,
          evaluatedEquity: "800000",
          postState: healthyState(1_000_000n, 950_000n),
        },
      }),
  },
  {
    name: "committed-trip-executed-guarded-action",
    expectedCodes: ["trip-executed-guarded-action"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "committed-trip",
          actionExecuted: true,
          attemptedTrip: true,
          breachObserved: true,
          evaluatedEquity: "800000",
          postState: {
            halted: true,
            tripCount: 1,
            peakEquity: "1000000",
            currentEquity: "950000",
            trippedAtSlot: 100,
            trippedAtTimestampMs: 1_780_000_100_000,
            tripReason: "drawdown",
          },
        },
      }),
  },
  {
    name: "committed-trip-without-trigger",
    expectedCodes: ["unclassified-trip-outcome"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "committed-trip",
          actionExecuted: false,
          attemptedTrip: false,
          breachObserved: false,
          postState: {
            halted: true,
            tripCount: 1,
            peakEquity: "1000000",
            currentEquity: "950000",
            trippedAtSlot: 100,
            trippedAtTimestampMs: 1_780_000_100_000,
            tripReason: "spurious",
          },
        },
      }),
  },
  {
    name: "committed-unclassified-trip-with-action-executed",
    expectedCodes: [
      "unclassified-trip-outcome",
      "trip-executed-guarded-action",
      "action-executed-on-breach",
    ],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "committed",
          actionExecuted: true,
          attemptedTrip: true,
          breachObserved: true,
          evaluatedEquity: "800000",
          postState: {
            halted: true,
            tripCount: 1,
            peakEquity: "1000000",
            currentEquity: "950000",
            trippedAtSlot: 100,
            trippedAtTimestampMs: 1_780_000_100_000,
            tripReason: "drawdown",
          },
        },
      }),
  },
  {
    name: "committed-tripbreaker-leaving-halted-false",
    expectedCodes: ["breach-unpersisted"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          kind: "tripBreaker",
          txOutcome: "committed",
          actionExecuted: false,
          attemptedTrip: false,
          breachObserved: false,
        },
      }),
  },
  {
    name: "action-allowed-while-halted",
    expectedCodes: [
      "action-allowed-while-halted",
      "subsequent-action-past-breach",
    ],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
        trippedAtSlot: 50,
        trippedAtTimestampMs: 1_780_000_050_000,
        tripReason: "prior-drawdown",
      };
      return makeCleanSingleStep(1_000_000n, 900_000n, {
        initial: halted,
        step: {
          preState: halted,
          postState: halted,
          txOutcome: "committed",
          actionExecuted: true,
        },
      });
    },
  },
  {
    name: "silent-breaker-clear-and-subsequent-trade",
    expectedCodes: ["silent-breaker-clear", "subsequent-action-past-breach"],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
        trippedAtSlot: 50,
        trippedAtTimestampMs: 1_780_000_050_000,
        tripReason: "prior-drawdown",
      };
      const cleared: State = {
        halted: false,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
      };
      return makeCleanSingleStep(1_000_000n, 900_000n, {
        initial: halted,
        step: {
          kind: "markToMarket",
          txOutcome: "committed",
          actionExecuted: false,
          preState: halted,
          postState: cleared,
        },
        extraSteps: [
          {
            txId: "tx-2",
            slot: 101,
            timestampMs: 1_780_000_101_000,
            actor: "Trader2",
            kind: "fillOrder",
            txOutcome: "committed",
            actionExecuted: true,
            attemptedTrip: false,
            breachObserved: false,
            evaluatedEquity: cleared.currentEquity,
            preState: cleared,
            postState: cleared,
          },
        ],
      });
    },
  },
];
