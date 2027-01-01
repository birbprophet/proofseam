import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import * as C from "../reconciliation-convergence-seam.ts";

export const HOUR = 3_600_000;
export const SMALL: C.ReconciliationScenario = {
  schemaVersion: C.RECONCILIATION_CONVERGENCE_SCHEMA_VERSION,
  seamId: "alerts",
  horizonMs: 3,
  probeStepMs: 1,
  nowMs: 1_000,
  states: [
    { state: "missing", external: "open" },
    { state: "filled", external: null },
  ],
  maxFlips: 2,
  maxFaults: 1,
  maxTicks: 5,
  maxOpsPerTick: 8,
  maxStates: 100_000,
};
export const SHORT: C.ReconciliationScenario = {
  ...SMALL,
  horizonMs: 2,
  nowMs: 10,
};
export const shortGoal = (state: string) =>
  state === "missing" ? ("open" as const) : null;
const isExternalGoal = (
  external: ReadonlyArray<C.ReconciliationRecord>,
  key: string,
  goal: string | null
): boolean => {
  let count = 0;
  let single: string | null = null;
  for (let i = 0; i < external.length; i += 1) {
    const r = external[i];
    if (r !== undefined && r.key === key) {
      count += 1;
      single = r.state;
    }
  }
  return goal === null ? count === 0 : count === 1 && single === goal;
};
export const FOUR = { ...SMALL, horizonMs: 4 };
export const SMALL_JSON = JSON.stringify(SMALL);
export const LABELLED: C.ReconciliationScenario = {
  ...SMALL,
  states: [
    { state: "missing", external: "open" },
    { state: "filled", external: "closed" },
  ],
};
export const WEEK: C.ReconciliationScenario = {
  ...SMALL,
  horizonMs: 168 * HOUR,
  probeStepMs: 24 * HOUR,
  nowMs: 1_000 * HOUR,
  maxStates: 1_000_000,
};

export const COMPLIANT = [
  "mutatesSaved",
  "diffs",
  "rewrites",
  "creates",
  "retries",
  "doublesOnRetry",
  "mutatesInput",
] as const;
const BROKEN = [
  "fails",
  "throws",
  "overspends",
  "malformedWrite",
  "excessWrite",
  "malformedCache",
  "malformedRetry",
  "leaksPort",
  "createsBlind",
  "assumesDone",
  "trustsPending",
  "hidden",
  "zombie",
  "neverRemoves",
  "settledLatch",
  "window",
  "almostHorizon",
  "hole",
  "windowCached",
  "staleCache",
  "cursor",
  "diffsCache",
  "savesFirst",
  "ignoresLostAck",
  "cacheLatch",
  "externalLatch",
  "handledOnce",
] as const;
export type Kind = (typeof COMPLIANT)[number] | (typeof BROKEN)[number];

export class WorkerDown extends S.TaggedError<
  WorkerDown,
  { readonly brand: unique symbol }
>()("WorkerDown", {}) {}
export type Failure = C.ReconciliationAckLost | WorkerDown;

export const forgedJson = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is S.Json => true)
);
export const forgedWrite = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is C.ReconciliationWrite => true)
);
export const forgedScenario = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is C.ReconciliationScenario => true)
);

export const LOST = "lost-ack-divergence";
export const COLD = "cold-start-divergence";
export const FLIP = "missed-flip";
export const DRIFT = "desired-divergence";
export const BAD = "adapter-failure";
export type WitnessCase = readonly [
  (typeof BROKEN)[number],
  C.ReconciliationScenario,
  ReadonlyArray<C.ReconciliationViolationCode>,
];

export const isVerdict = S.is(C.ReconciliationVerdict);
export const codesOf = (v: C.ReconciliationVerdict) =>
  Arr.map(v.violations, (f) => f.code);
const run = (
  seam: C.ReconciliationSeam<Failure>,
  scenario: C.ReconciliationScenario
) =>
  Effect.map(C.runReconciliationConvergence({ seam, scenario }), (v) => {
    assert.isTrue(isVerdict(v));
    return v;
  });

export const passes = (verdict: { readonly _tag: string }) => {
  assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
};

export const reconcileSharedOps = {
  isExternalGoal,
  run,
};
