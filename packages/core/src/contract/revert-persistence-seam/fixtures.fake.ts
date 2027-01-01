import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";

export type Input = C.RevertPersistenceSeamInput;
export type State = C.CircuitBreakerState;
type Step = C.RevertPersistenceStep;
export type Policy = C.CircuitBreakerPolicy;
type Code = C.RevertPersistenceViolationCode;

export interface AdversarialCase {
  readonly name: string;
  readonly expectedCodes: ReadonlyArray<Code>;
  readonly build: (t: Tape) => Input;
}

export const BIG_EQUITY_BASE = 10_000_000_000_000_000_000n;
export const MAX_U128 = (1n << 128n) - 1n;

export const evaluateChecked = (input: Input): C.RevertPersistenceVerdict => {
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

export const codesOf = (v: C.RevertPersistenceVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

export const basePolicy = (overrides?: Partial<Policy>): Policy => ({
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

export const genValidScenario = (t: Tape): Input => {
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

export const revertPersistenceOps = { healthyState, makeCleanSingleStep };
