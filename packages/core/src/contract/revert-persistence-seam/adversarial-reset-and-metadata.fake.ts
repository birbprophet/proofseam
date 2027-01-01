import {
  type AdversarialCase,
  MAX_U128,
  revertPersistenceOps,
  type State,
} from "./fixtures.fake.ts";

const { healthyState, makeCleanSingleStep } = revertPersistenceOps;

export const RESET_AND_METADATA_CASES: ReadonlyArray<AdversarialCase> = [
  {
    name: "unauthorized-breaker-reset",
    expectedCodes: ["unauthorized-breaker-reset"],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
        trippedAtSlot: 50,
        trippedAtTimestampMs: 1_780_000_000_000,
        tripReason: "drawdown",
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
          actor: "Attacker",
          kind: "resetBreaker",
          txOutcome: "committed",
          actionExecuted: false,
          slot: 100,
          timestampMs: 1_780_000_100_000,
          preState: halted,
          postState: cleared,
        },
      });
    },
  },
  {
    name: "premature-breaker-reset-slot-cooldown",
    expectedCodes: ["premature-breaker-reset"],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
        trippedAtSlot: 95,
        trippedAtTimestampMs: 1_780_000_000_000,
        tripReason: "drawdown",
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
          actor: "RiskCouncil",
          kind: "resetBreaker",
          txOutcome: "committed",
          actionExecuted: false,
          slot: 100,
          timestampMs: 1_780_000_100_000,
          preState: halted,
          postState: cleared,
        },
      });
    },
  },
  {
    name: "premature-breaker-reset-ms-cooldown",
    expectedCodes: ["premature-breaker-reset"],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
        trippedAtSlot: 50,
        trippedAtTimestampMs: 1_780_000_090_000,
        tripReason: "drawdown",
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
          actor: "RiskCouncil",
          kind: "resetBreaker",
          txOutcome: "committed",
          actionExecuted: false,
          slot: 100,
          timestampMs: 1_780_000_100_000,
          preState: halted,
          postState: cleared,
        },
      });
    },
  },
  {
    name: "reset-while-breached",
    expectedCodes: ["reset-while-breached"],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "800000",
        trippedAtSlot: 50,
        trippedAtTimestampMs: 1_780_000_000_000,
        tripReason: "drawdown",
      };
      const cleared: State = {
        halted: false,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "800000",
      };
      return makeCleanSingleStep(1_000_000n, 800_000n, {
        initial: halted,
        step: {
          actor: "RiskCouncil",
          kind: "resetBreaker",
          txOutcome: "committed",
          actionExecuted: false,
          slot: 100,
          timestampMs: 1_780_000_100_000,
          preState: halted,
          postState: cleared,
        },
      });
    },
  },
  {
    name: "invalid-reset-when-not-halted",
    expectedCodes: ["invalid-breaker-reset"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          actor: "RiskCouncil",
          kind: "resetBreaker",
          txOutcome: "committed",
          actionExecuted: false,
        },
      }),
  },
  {
    name: "invalid-reset-with-committed-trip",
    expectedCodes: ["invalid-breaker-reset"],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
        trippedAtSlot: 50,
        trippedAtTimestampMs: 1_780_000_000_000,
        tripReason: "drawdown",
      };
      return makeCleanSingleStep(1_000_000n, 900_000n, {
        initial: halted,
        step: {
          actor: "RiskCouncil",
          kind: "resetBreaker",
          txOutcome: "committed-trip",
          actionExecuted: false,
          preState: halted,
          postState: halted,
        },
      });
    },
  },
  {
    name: "peak-equity-regression-hiding-drawdown",
    expectedCodes: ["peak-equity-regression"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          postState: healthyState(900_000n, 900_000n),
        },
      }),
  },
  {
    name: "peak-below-current-equity",
    expectedCodes: ["peak-equity-regression"],
    build: () =>
      makeCleanSingleStep(900_000n, 950_000n, {
        step: {
          postState: healthyState(900_000n, 950_000n),
        },
      }),
  },
  {
    name: "initial-state-unhalted-breach",
    expectedCodes: [
      "initial-state-unhalted-breach",
      "breach-unpersisted",
      "action-executed-on-breach",
      "subsequent-action-past-breach",
    ],
    build: () => makeCleanSingleStep(1_000_000n, 840_000n),
  },
  {
    name: "state-continuity-violation",
    expectedCodes: ["state-continuity-violation"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          preState: healthyState(1_000_000n, 960_000n),
          postState: healthyState(1_000_000n, 960_000n),
        },
      }),
  },
  {
    name: "non-monotonic-slot-and-timestamp",
    expectedCodes: ["non-monotonic-slot", "non-monotonic-timestamp"],
    build: () => {
      const init = healthyState(1_000_000n, 950_000n);
      return makeCleanSingleStep(1_000_000n, 950_000n, {
        extraSteps: [
          {
            txId: "tx-2",
            slot: 99,
            timestampMs: 1_780_000_099_000,
            actor: "Trader1",
            kind: "fillOrder",
            txOutcome: "committed",
            actionExecuted: true,
            attemptedTrip: false,
            breachObserved: false,
            evaluatedEquity: init.currentEquity,
            preState: init,
            postState: init,
          },
        ],
      });
    },
  },
  {
    name: "first-step-precedes-initial-trippedAt",
    expectedCodes: ["non-monotonic-slot", "non-monotonic-timestamp"],
    build: () => {
      const halted: State = {
        halted: true,
        tripCount: 1,
        peakEquity: "1000000",
        currentEquity: "900000",
        trippedAtSlot: 200,
        trippedAtTimestampMs: 1_780_000_200_000,
        tripReason: "drawdown",
      };
      return makeCleanSingleStep(1_000_000n, 900_000n, {
        initial: halted,
        step: {
          slot: 150,
          timestampMs: 1_780_000_150_000,
          txOutcome: "reverted",
          actionExecuted: false,
          preState: halted,
          postState: halted,
        },
      });
    },
  },
  {
    name: "duplicate-tx-id",
    expectedCodes: ["duplicate-tx-id"],
    build: () => {
      const init = healthyState(1_000_000n, 950_000n);
      return makeCleanSingleStep(1_000_000n, 950_000n, {
        extraSteps: [
          {
            txId: "tx-1",
            slot: 101,
            timestampMs: 1_780_000_101_000,
            actor: "Trader1",
            kind: "fillOrder",
            txOutcome: "committed",
            actionExecuted: true,
            attemptedTrip: false,
            breachObserved: false,
            evaluatedEquity: init.currentEquity,
            preState: init,
            postState: init,
          },
        ],
      });
    },
  },
  {
    name: "trip-counter-and-metadata-mismatch-on-initial-trip",
    expectedCodes: ["trip-counter-regression", "trip-metadata-mismatch"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          txOutcome: "committed-trip",
          actionExecuted: false,
          attemptedTrip: true,
          breachObserved: true,
          evaluatedEquity: "800000",
          postState: {
            halted: true,
            tripCount: 2,
            peakEquity: "1000000",
            currentEquity: "950000",
            trippedAtSlot: 99,
            trippedAtTimestampMs: 1_780_000_099_000,
            tripReason: "drawdown",
          },
        },
      }),
  },
  {
    name: "non-trip-mutated-tripCount-while-unhalted",
    expectedCodes: ["trip-metadata-mismatch"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          postState: {
            halted: false,
            tripCount: 1,
            peakEquity: "1000000",
            currentEquity: "950000",
          },
        },
      }),
  },
  {
    name: "missing-trip-metadata-when-halted",
    expectedCodes: ["missing-trip-metadata"],
    build: () => {
      const badHalted: State = {
        halted: true,
        tripCount: 0,
        peakEquity: "1000000",
        currentEquity: "900000",
      };
      return makeCleanSingleStep(1_000_000n, 900_000n, {
        initial: badHalted,
        step: {
          txOutcome: "reverted",
          actionExecuted: false,
          preState: badHalted,
          postState: badHalted,
        },
      });
    },
  },
  {
    name: "spurious-trip-metadata-when-unhalted",
    expectedCodes: ["spurious-trip-metadata"],
    build: () => {
      const badUnhalted: State = {
        halted: false,
        tripCount: 0,
        peakEquity: "1000000",
        currentEquity: "950000",
        tripReason: "leftover",
      };
      return makeCleanSingleStep(1_000_000n, 950_000n, {
        initial: badUnhalted,
        step: {
          preState: badUnhalted,
          postState: badUnhalted,
        },
      });
    },
  },
  {
    name: "missing-required-metric",
    expectedCodes: ["missing-required-metric"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        policy: {
          additionalThresholds: [
            { metric: "maxExposure", maxValue: "5000", comparison: "gte" },
          ],
        },
      }),
  },
  {
    name: "duplicate-threshold-metric",
    expectedCodes: ["duplicate-threshold-metric"],
    build: () => {
      const init = healthyState(1_000_000n, 950_000n, { maxExposure: "100" });
      return makeCleanSingleStep(1_000_000n, 950_000n, {
        policy: {
          additionalThresholds: [
            { metric: "maxExposure", maxValue: "5000" },
            { metric: "maxExposure", maxValue: "6000" },
          ],
        },
        initial: init,
        step: {
          evaluatedMetrics: { maxExposure: "100" },
          preState: init,
          postState: init,
        },
      });
    },
  },
  {
    name: "invalid-policy-reset-without-authorities",
    expectedCodes: ["invalid-policy"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        policy: {
          allowAuthorizedReset: true,
          resetAuthorities: [],
        },
      }),
  },
  {
    name: "invalid-policy-control-action-in-guardedActions",
    expectedCodes: ["invalid-policy"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        policy: {
          guardedActions: ["fillOrder", "resetBreaker"],
        },
      }),
  },
  {
    name: "negative-invalid-and-overflow-amounts",
    expectedCodes: ["negative-amount", "invalid-amount", "integer-overflow"],
    build: () =>
      makeCleanSingleStep(1_000_000n, 950_000n, {
        step: {
          evaluatedEquity: "-50",
          postState: {
            halted: false,
            tripCount: 0,
            peakEquity: (MAX_U128 + 1n).toString(),
            currentEquity: "00950000",
          },
        },
      }),
  },
];
