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

type Input = C.RevertPersistenceSeamInput;
type State = C.CircuitBreakerState;
type Step = C.RevertPersistenceStep;
type Policy = C.CircuitBreakerPolicy;
type Code = C.RevertPersistenceViolationCode;

const BIG_EQUITY_BASE = 10_000_000_000_000_000_000n;
const MAX_U128 = (1n << 128n) - 1n;

const evaluateChecked = (input: Input): C.RevertPersistenceVerdict => {
  const v = C.evaluateRevertPersistenceSeam(input);
  const json = S.encodeSync(S.fromJsonString(C.RevertPersistenceSeamInput))(
    input
  );
  assert.deepStrictEqual(C.evaluateRevertPersistenceSeamJson(json), v);
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.RevertPersistenceVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.findings.length === 0);
  return v;
};

const codesOf = (v: C.RevertPersistenceVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

const basePolicy = (overrides?: Partial<Policy>): Policy => ({
  maxDrawdownBps: 1500,
  breachComparison: "gte",
  allowAuthorizedReset: true,
  resetAuthorities: ["RiskCouncil"],
  resetCooldownSlots: 10,
  resetCooldownMs: 60_000,
  allowPeakRebaseOnReset: true,
  ...overrides,
});

const healthyState = (
  peak: bigint,
  current: bigint,
  metrics?: Record<string, string>
): State => ({
  halted: false,
  tripCount: 0,
  peakEquity: peak.toString(),
  currentEquity: current.toString(),
  ...(metrics === undefined ? {} : { metrics }),
});

const genValidScenario = (t: Tape): Input => {
  const useMetrics = t.int(0, 1) === 1;
  const maxDrawdownBps = t.int(500, 2500);
  const peakStart = BIG_EQUITY_BASE + BigInt(t.int(100_000, 5_000_000));
  const metricLimit = 10_000n;
  const policy = basePolicy({
    maxDrawdownBps,
    ...(useMetrics
      ? {
          additionalThresholds: [
            {
              metric: "netDeltaExposure",
              maxValue: metricLimit.toString(),
              comparison: "gte",
            },
          ],
        }
      : {}),
  });

  const makeMetrics = (val: bigint): Record<string, string> | undefined =>
    useMetrics ? { netDeltaExposure: val.toString() } : undefined;

  const evidenceMetrics = (val: string): Partial<Step> =>
    useMetrics ? { evaluatedMetrics: { netDeltaExposure: val } } : {};

  let cur: State = healthyState(peakStart, peakStart, makeMetrics(1000n));
  const initialState = cur;
  const steps: Array<Step> = [];
  let slot = 1000 + t.int(0, 500);
  let ts = 1_780_000_000_000 + t.int(0, 10_000);
  let txSeq = 0;
  const nextTx = (label: string): string => {
    txSeq += 1;
    return `tx-${label}-${String(txSeq)}`;
  };

  const normalOps = t.int(1, 3);
  for (let i = 0; i < normalOps; i += 1) {
    slot += t.int(1, 4);
    ts += t.int(1_000, 10_000);
    const prevPeak = BigInt(cur.peakEquity);
    const prevCur = BigInt(cur.currentEquity);
    const gain = t.int(0, 1) === 1;
    const nextCur = gain
      ? prevCur + BigInt(t.int(1, 50_000))
      : prevPeak - (prevPeak * BigInt(maxDrawdownBps - 100)) / 10_000n;
    const nextPeak = nextCur > prevPeak ? nextCur : prevPeak;
    const next: State = {
      ...cur,
      peakEquity: nextPeak.toString(),
      currentEquity: nextCur.toString(),
      ...(useMetrics ? { metrics: { netDeltaExposure: "2500" } } : {}),
    };
    steps.push({
      txId: nextTx("fill"),
      slot,
      timestampMs: ts,
      actor: "TraderA",
      kind: i % 2 === 0 ? "fillOrder" : "openPosition",
      txOutcome: "committed",
      actionExecuted: true,
      attemptedTrip: false,
      breachObserved: false,
      evaluatedEquity: nextCur.toString(),
      ...evidenceMetrics("2500"),
      preState: cur,
      postState: next,
    });
    cur = next;
  }

  slot += t.int(1, 5);
  ts += t.int(1_000, 10_000);
  const tripPeak = BigInt(cur.peakEquity);
  const breachedEq =
    tripPeak - (tripPeak * BigInt(maxDrawdownBps + 50)) / 10_000n;
  const tripped: State = {
    halted: true,
    tripCount: cur.tripCount + 1,
    peakEquity: tripPeak.toString(),
    currentEquity:
      t.int(0, 1) === 1 ? cur.currentEquity : breachedEq.toString(),
    trippedAtSlot: slot,
    trippedAtTimestampMs: ts,
    tripReason: "drawdown-threshold-breached",
    ...(useMetrics ? { metrics: { netDeltaExposure: "5000" } } : {}),
  };
  steps.push({
    txId: nextTx("trip"),
    slot,
    timestampMs: ts,
    actor: "TraderB",
    kind: "fillOrder",
    txOutcome: "committed-trip",
    actionExecuted: false,
    attemptedTrip: true,
    breachObserved: true,
    evaluatedEquity: breachedEq.toString(),
    ...evidenceMetrics("5000"),
    preState: cur,
    postState: tripped,
  });
  cur = tripped;

  slot += t.int(1, 3);
  ts += t.int(1_000, 5_000);
  steps.push({
    txId: nextTx("blocked"),
    slot,
    timestampMs: ts,
    actor: "TraderC",
    kind: "fillOrder",
    txOutcome: "reverted",
    actionExecuted: false,
    attemptedTrip: false,
    breachObserved: false,
    preState: cur,
    postState: cur,
  });

  if (t.int(0, 1) === 1) {
    slot += t.int(1, 3);
    ts += t.int(1_000, 5_000);
    steps.push({
      txId: nextTx("idempotent-trip"),
      slot,
      timestampMs: ts,
      actor: "Keeper",
      kind: "riskCheck",
      txOutcome: "committed-trip",
      actionExecuted: false,
      attemptedTrip: true,
      breachObserved: true,
      evaluatedEquity: breachedEq.toString(),
      ...evidenceMetrics("5000"),
      preState: cur,
      postState: cur,
    });
  }

  if (t.int(0, 1) === 1) {
    slot += 15 + t.int(0, 10);
    ts += 70_000 + t.int(0, 10_000);
    const recoveredEq = BigInt(cur.currentEquity);
    const rebased: State = {
      halted: false,
      tripCount: cur.tripCount,
      peakEquity: recoveredEq.toString(),
      currentEquity: recoveredEq.toString(),
      ...(useMetrics ? { metrics: { netDeltaExposure: "1000" } } : {}),
    };
    steps.push({
      txId: nextTx("reset"),
      slot,
      timestampMs: ts,
      actor: "RiskCouncil",
      kind: "resetBreaker",
      txOutcome: "committed",
      actionExecuted: false,
      attemptedTrip: false,
      breachObserved: false,
      evaluatedEquity: recoveredEq.toString(),
      ...evidenceMetrics("1000"),
      rebasePeakEquity: true,
      preState: cur,
      postState: rebased,
    });
    cur = rebased;

    slot += 1;
    ts += 1_000;
    steps.push({
      txId: nextTx("post-reset-fill"),
      slot,
      timestampMs: ts,
      actor: "TraderA",
      kind: "fillOrder",
      txOutcome: "committed",
      actionExecuted: true,
      attemptedTrip: false,
      breachObserved: false,
      evaluatedEquity: cur.currentEquity,
      ...evidenceMetrics("1000"),
      preState: cur,
      postState: cur,
    });
  }

  return {
    schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
    seamId: "optionhouse-fillorder-breaker",
    policy,
    initialState,
    steps,
  };
};

interface AdversarialCase {
  readonly name: string;
  readonly expectedCodes: ReadonlyArray<Code>;
  readonly build: (t: Tape) => Input;
}

const makeCleanSingleStep = (
  peak: bigint,
  current: bigint,
  overrides?: {
    readonly policy?: Partial<Policy>;
    readonly initial?: Partial<State>;
    readonly step?: Partial<Step>;
    readonly extraSteps?: ReadonlyArray<Step>;
  }
): Input => {
  const init: State = {
    ...healthyState(peak, current),
    ...overrides?.initial,
  };
  const evaluatedState = overrides?.step?.postState ?? init;
  const step0: Step = {
    txId: "tx-1",
    slot: 100,
    timestampMs: 1_780_000_100_000,
    actor: "Trader1",
    kind: "fillOrder",
    txOutcome: "committed",
    actionExecuted: true,
    attemptedTrip: false,
    breachObserved: false,
    evaluatedEquity: evaluatedState.currentEquity,
    preState: init,
    postState: init,
    ...overrides?.step,
  };
  return {
    schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
    seamId: "breaker-adversarial",
    policy: basePolicy(overrides?.policy),
    initialState: init,
    steps: [step0, ...(overrides?.extraSteps ?? [])],
  };
};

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

const ADVERSARIAL_CASES: ReadonlyArray<AdversarialCase> = [
  ...Arr.map(C.MANDATORY_GUARDED_ACTIONS, (dropped): AdversarialCase => ({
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
  })),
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

const MALFORMED_JSON: ReadonlyArray<(s: string) => string> = [
  (s) => Str.slice(0, -1)(s),
  (s) => `${s} trailing`,
  (s) => Str.replace('"seamId":', '"seamId":"dup","seamId":')(s),
  (s) =>
    Str.replace('"schemaVersion":', '"excessKey":true,"schemaVersion":')(s),
  (s) =>
    Str.replace(
      `"${C.REVERT_PERSISTENCE_SCHEMA_VERSION}"`,
      '"revert-persistence-seam/999"'
    )(s),
  (s) => Str.replace('"maxDrawdownBps":1500', '"maxDrawdownBps":0')(s),
  (s) => Str.replace('"maxDrawdownBps":1500', '"maxDrawdownBps":10001')(s),
];

describe("revert-persistence-seam contract (MBT)", () => {
  it.effect(
    "accepts randomized valid circuit-breaker traces with committed trips, blocked reverts, and authorized resets",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_1001,
          runs: 48,
          gen: genValidScenario,
          prop: (input) =>
            Effect.sync(() => {
              const decoded = C.decodeRevertPersistenceSeamInput(input);
              assert.isTrue(Result.isSuccess(decoded));
              const v = evaluateChecked(input);
              assert.isTrue(v.accepted, JSON.stringify(v.findings));
              assert.strictEqual(v.evaluatedSteps, input.steps.length);
              assert.strictEqual(v.rolledBackTripCount, 0);
              assert.isAtLeast(v.persistedTripCount, 1);
              assert.isAtLeast(v.breachCount, 1);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "enforces exact bigint u128 drawdown threshold boundary under gte vs gt without float truncation",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_1002,
          runs: 24,
          gen: (t) => ({
            bps: t.int(100, 3000),
            mult: BigInt(t.int(1, 500)),
          }),
          prop: ({ bps, mult }) =>
            Effect.sync(() => {
              const peak = 10_000n * (BIG_EQUITY_BASE + mult);
              const exactLoss = (peak * BigInt(bps)) / 10_000n;
              const atThreshold = peak - exactLoss;
              const belowThreshold = atThreshold + 1n;
              const aboveThreshold = atThreshold - 1n;

              const vGteExact = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gte" },
                  step: { postState: healthyState(peak, atThreshold) },
                })
              );
              assert.isFalse(vGteExact.accepted);
              assert.deepStrictEqual(codesOf(vGteExact), [
                "action-executed-on-breach",
                "breach-unpersisted",
              ]);

              const vGtExact = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gt" },
                  step: { postState: healthyState(peak, atThreshold) },
                })
              );
              assert.isTrue(vGtExact.accepted);

              const vGtAbove = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gt" },
                  step: { postState: healthyState(peak, aboveThreshold) },
                })
              );
              assert.isFalse(vGtAbove.accepted);
              assert.isTrue(codesOf(vGtAbove).includes("breach-unpersisted"));

              const vGteBelow = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gte" },
                  step: { postState: healthyState(peak, belowThreshold) },
                })
              );
              assert.isTrue(vGteBelow.accepted);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "catches every adversarial revert-persistence, continuity, reset, and metadata violation",
    () =>
      checkTapeRuns({
        seed: 0x0288_1003,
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
              `case ${name}: ${JSON.stringify(v.findings)}`
            );
          }),
      }),
    30_000
  );

  it.effect(
    "fails closed with missing-required-field when required trace or state fields are omitted",
    () =>
      Effect.gen(function* () {
        const omitters: ReadonlyArray<(raw: Input) => unknown> = [
          (x) => {
            const { policy: _p, ...rest } = x;
            return rest;
          },
          (x) => ({
            ...x,
            policy: {},
          }),
          (x) => {
            const { halted: _h, ...restInit } = x.initialState;
            return { ...x, initialState: restInit };
          },
          (x) => {
            const s0 = Arr.getUnsafe(x.steps, 0);
            const { txOutcome: _o, ...restStep } = s0;
            return { ...x, steps: [restStep] };
          },
          (x) => {
            const s0 = Arr.getUnsafe(x.steps, 0);
            const { peakEquity: _pk, ...restPost } = s0.postState;
            return { ...x, steps: [{ ...s0, postState: restPost }] };
          },
        ];
        const verdict = yield* checkTape({
          seed: 0x0288_1004,
          runs: omitters.length * 2,
          gen: (t) => ({
            input: genValidScenario(t),
            idx: t.int(0, omitters.length - 1),
          }),
          prop: ({ input, idx }) =>
            Effect.sync(() => {
              const corrupt = Arr.getUnsafe(omitters, idx)(input);
              const vJson = C.evaluateRevertPersistenceSeamJson(
                JSON.stringify(corrupt)
              );
              assert.isFalse(vJson.accepted);
              assert.deepStrictEqual(codesOf(vJson), [
                "missing-required-field",
              ]);
              assert.isTrue(
                Result.isSuccess(
                  S.decodeResult(C.RevertPersistenceVerdict)(vJson)
                )
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses malformed, duplicate-key, excess-property, and out-of-bounds JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0288_1005,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: makeCleanSingleStep(1_000_000n, 950_000n),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
          salt: t.int(1, 10_000),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateRevertPersistenceSeamJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );
});
