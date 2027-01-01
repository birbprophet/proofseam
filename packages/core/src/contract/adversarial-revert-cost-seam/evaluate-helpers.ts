import * as Arr from "effect/Array";

import { isNonBlankWellFormed } from "../seam-value.ts";
import { kit } from "../text.ts";
import {
  type BfsResult,
  type EffectiveLimits,
  type ModelConfig,
  modelOps,
  type ScheduleResult,
} from "./model.ts";
import {
  canonicalScheduleKey,
  canonicalSourceSpecKey,
  type FindingShape,
  type InputShape,
  MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS,
  MAX_REVERT_COST_SCHEDULES,
  type RevertCostFaultSchedule,
  type RevertCostObservedAmount,
  type RevertCostWitnessStep,
  sortStrings,
  type SourceSpecShape,
} from "./schema.ts";

const { bigMax } = modelOps;

const pushDuplicateIdentityViolations = (
  sortedRawIds: ReadonlyArray<string>,
  violations: Array<FindingShape>
): void => {
  const seen = new Set<string>();
  const dupes = new Set<string>();
  for (const id of sortedRawIds) {
    if (seen.has(id)) dupes.add(id);
    seen.add(id);
  }
  for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(dupes))
  )) {
    violations.push({
      code: "duplicate-identity",
      schedule: "<input>",
      identity: dup,
      message: `Duplicate identity ${dup} declared in identities`,
    });
  }
};

const collectScheduleAndSpecDuplicates = (
  input: InputShape,
  violations: Array<FindingShape>
): {
  readonly sortedSchedules: ReadonlyArray<RevertCostFaultSchedule>;
  readonly sortedSourceSpecs: ReadonlyArray<SourceSpecShape>;
} => {
  const sortedSchedules =
    input.schedules === undefined
      ? []
      : kit.sortBy(input.schedules, canonicalScheduleKey);
  const scheduleSeen = new Set<string>();
  const scheduleDupes = new Set<string>();
  for (const sc of sortedSchedules) {
    if (scheduleSeen.has(sc.id)) scheduleDupes.add(sc.id);
    scheduleSeen.add(sc.id);
  }
  for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(scheduleDupes))
  )) {
    violations.push({
      code: "duplicate-schedule",
      schedule: dup,
      message: `Duplicate fault schedule id ${dup}`,
    });
  }

  const sortedSourceSpecs =
    input.sources === undefined
      ? []
      : kit.sortBy(input.sources, canonicalSourceSpecKey);
  const specSeen = new Set<string>();
  const specDupes = new Set<string>();
  for (const spec of sortedSourceSpecs) {
    const key = canonicalSourceSpecKey(spec);
    if (specSeen.has(key)) specDupes.add(key);
    specSeen.add(key);
  }
  for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(specDupes))
  )) {
    violations.push({
      code: "duplicate-source-spec",
      schedule: "<sources>",
      message: `Duplicate source guard spec ${dup}`,
    });
  }

  return { sortedSchedules, sortedSourceSpecs };
};

const checkLimitViolations = (
  uniqueIds: ReadonlyArray<string>,
  epochs: number,
  input: InputShape,
  sortedSchedules: ReadonlyArray<RevertCostFaultSchedule>,
  limits: EffectiveLimits,
  violations: Array<FindingShape>
): void => {
  if (uniqueIds.length > limits.maxIdentities) {
    violations.push({
      code: "state-limit-exceeded",
      schedule: "<limits>",
      message: `Identity count ${String(uniqueIds.length)} exceeds maxIdentities limit ${String(limits.maxIdentities)}`,
    });
  }
  if (epochs > limits.maxEpochs) {
    violations.push({
      code: "state-limit-exceeded",
      schedule: "<limits>",
      message: `Epoch count ${String(epochs)} exceeds maxEpochs limit ${String(limits.maxEpochs)}`,
    });
  }
  if (input.settlement.maxConcurrentInFlight > limits.maxInFlight) {
    violations.push({
      code: "state-limit-exceeded",
      schedule: "<limits>",
      message: `maxConcurrentInFlight ${String(input.settlement.maxConcurrentInFlight)} exceeds maxInFlight limit ${String(limits.maxInFlight)}`,
    });
  }
  if (sortedSchedules.length > MAX_REVERT_COST_SCHEDULES) {
    violations.push({
      code: "step-limit-exceeded",
      schedule: "<limits>",
      message: `Schedule count ${String(sortedSchedules.length)} exceeds limit ${String(MAX_REVERT_COST_SCHEDULES)}`,
    });
  }
  for (const sc of sortedSchedules) {
    if (sc.events.length > limits.maxScheduleEvents) {
      violations.push({
        code: "step-limit-exceeded",
        schedule: sc.id,
        message: `Schedule ${sc.id} event count ${String(sc.events.length)} exceeds maxScheduleEvents limit ${String(limits.maxScheduleEvents)}`,
      });
    }
  }
};

const buildModelConfig = (
  input: InputShape,
  uniqueIds: ReadonlyArray<string>,
  epochs: number,
  limits: EffectiveLimits
): ModelConfig => ({
  identityIds: uniqueIds,
  epochs,
  pricing: {
    workerSuccessCost: BigInt(input.pricing.workerSuccessCost),
    workerRevertCost: BigInt(input.pricing.workerRevertCost),
    identitySuccessCharge: BigInt(input.pricing.identitySuccessCharge),
    identityRevertCharge: BigInt(input.pricing.identityRevertCharge),
    reservationAmount: BigInt(input.pricing.reservationAmount),
  },
  caps: {
    maxDailyCostPerIdentity: BigInt(input.caps.maxDailyCostPerIdentity),
    globalDailyBudget: BigInt(input.caps.globalDailyBudget),
    maxGlobalDailyDrain: BigInt(input.caps.maxGlobalDailyDrain),
  },
  settlement: input.settlement,
  limits,
});

export interface EvalRunTotals {
  exploredStates: number;
  exploredTransitions: number;
  maxObservedIdentityCost: bigint;
  maxObservedGlobalDrain: bigint;
  maxObservedInFlight: number;
  shortestCounterexample: ReadonlyArray<RevertCostWitnessStep> | null;
  counterexampleTruncated: boolean;
  shortestLength: number;
}

const recordCandidateWitness = (
  run: EvalRunTotals,
  steps: ReadonlyArray<RevertCostWitnessStep> | null,
  truncated: boolean,
  fullLen: number
): void => {
  if (steps === null) return;
  if (fullLen < run.shortestLength) {
    run.shortestLength = fullLen;
    run.shortestCounterexample = steps;
    run.counterexampleTruncated = truncated;
  }
};

const recordBfsResult = (
  run: EvalRunTotals,
  limits: EffectiveLimits,
  violations: Array<FindingShape>,
  scheduleName: "adversary-100pct-revert" | "adversary-mixed-fault",
  res: BfsResult,
  fmtAmount: (n: bigint) => RevertCostObservedAmount
): number | null => {
  run.exploredStates += res.exploredStates;
  run.exploredTransitions += res.exploredTransitions;
  run.maxObservedIdentityCost = bigMax(
    run.maxObservedIdentityCost,
    res.maxObservedIdentityCost
  );
  run.maxObservedGlobalDrain = bigMax(
    run.maxObservedGlobalDrain,
    res.maxObservedGlobalDrain
  );
  run.maxObservedInFlight = Math.max(
    run.maxObservedInFlight,
    res.maxObservedInFlight
  );
  if (res.limitCode !== null) {
    violations.push({
      code: res.limitCode,
      schedule: scheduleName,
      message: `${scheduleName} BFS exceeded ${res.limitCode === "state-limit-exceeded" ? `maxStates (${String(limits.maxStates)})` : `maxSteps (${String(limits.maxSteps)})`} without completing proof`,
    });
    return null;
  }
  if (res.breach !== null) {
    violations.push({
      code: res.breach.code,
      schedule: scheduleName,
      ...(res.breach.identity === undefined
        ? {}
        : { identity: res.breach.identity }),
      epoch: res.breach.epoch,
      observedCost: fmtAmount(res.breach.observedCost),
      limitCost: fmtAmount(res.breach.limitCost),
      message: res.breach.message,
    });
    if (!res.witnessReplayOk) {
      violations.push({
        code: "witness-replay-mismatch",
        schedule: scheduleName,
        message: `Reconstructed ${scheduleName} witness failed deterministic replay check`,
      });
    }
    const fullLen = res.witnessActions?.length ?? res.witnessSteps?.length ?? 0;
    recordCandidateWitness(
      run,
      res.witnessSteps,
      res.witnessTruncated,
      fullLen
    );
    return fullLen;
  }
  return null;
};

const recordScheduleOutcome = (
  run: EvalRunTotals,
  violations: Array<FindingShape>,
  scheduleId: string,
  scRes: ScheduleResult,
  fmtAmount: (n: bigint) => RevertCostObservedAmount
): void => {
  run.exploredTransitions += scRes.stepsExecuted;
  run.maxObservedIdentityCost = bigMax(
    run.maxObservedIdentityCost,
    scRes.maxObservedIdentityCost
  );
  run.maxObservedGlobalDrain = bigMax(
    run.maxObservedGlobalDrain,
    scRes.maxObservedGlobalDrain
  );
  run.maxObservedInFlight = Math.max(
    run.maxObservedInFlight,
    scRes.maxObservedInFlight
  );
  if (scRes.breach !== null) {
    violations.push({
      code:
        scRes.breach.code === "accounting-overflow"
          ? "accounting-overflow"
          : "schedule-invariant-violation",
      schedule: scheduleId,
      ...(scRes.breach.identity === undefined
        ? {}
        : { identity: scRes.breach.identity }),
      epoch: scRes.breach.epoch,
      observedCost: fmtAmount(scRes.breach.observedCost),
      limitCost: fmtAmount(scRes.breach.limitCost),
      message: scRes.breach.message,
    });
    recordCandidateWitness(
      run,
      scRes.witnessSteps,
      scRes.witnessTruncated,
      scRes.stepsExecuted
    );
  }
};

const pushMalformedSourceViolations = (
  malformedPathCount: number,
  malformedContentPaths: ReadonlySet<string>,
  malformedContentAnonCount: number,
  violations: Array<FindingShape>
): void => {
  if (malformedPathCount > 0) {
    violations.push({
      code: "invalid-input",
      schedule: "<sources>",
      message: "Supplied source path contains malformed UTF-16",
    });
  }
  for (const pathName of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(malformedContentPaths))
  )) {
    violations.push({
      code: "invalid-input",
      schedule: "<sources>",
      message: `Supplied source content for ${pathName} contains malformed UTF-16`,
    });
  }
  if (malformedContentAnonCount > 0) {
    violations.push({
      code: "invalid-input",
      schedule: "<sources>",
      message: "Supplied source content contains malformed UTF-16",
    });
  }
};

const pushDuplicateSourcePathViolations = (
  duplicatePaths: ReadonlySet<string>,
  violations: Array<FindingShape>
): void => {
  for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(duplicatePaths))
  )) {
    const label = isNonBlankWellFormed(dup) ? dup : "<path>";
    violations.push({
      code: "invalid-input",
      schedule: "<sources>",
      message: `Duplicate source path ${label} provided in sources`,
    });
  }
};

const makePolicyFinding = (
  code: FindingShape["code"],
  message: string,
  observedCost?: string,
  limitCost?: string
): FindingShape => ({
  code,
  schedule: "<policy>",
  ...(observedCost === undefined ? {} : { observedCost }),
  ...(limitCost === undefined ? {} : { limitCost }),
  message,
});

const replayAllSchedules = (
  cfg: ModelConfig,
  uniqueIds: ReadonlyArray<string>,
  sortedSchedules: ReadonlyArray<RevertCostFaultSchedule>,
  limits: EffectiveLimits,
  checkedSchedules: Array<string>,
  violations: Array<FindingShape>,
  run: EvalRunTotals,
  replaySchedule: (
    cfg: ModelConfig,
    sc: RevertCostFaultSchedule,
    idIndexMap: ReadonlyMap<string, number>,
    violations: Array<FindingShape>
  ) => ScheduleResult,
  fmtAmount: (n: bigint) => RevertCostObservedAmount
): void => {
  const idIndexMap = new Map(
    Arr.map(uniqueIds, (id, idx) => [id, idx] as const)
  );
  const schedulesToReplay =
    sortedSchedules.length <= MAX_REVERT_COST_SCHEDULES
      ? sortedSchedules
      : Arr.take(MAX_REVERT_COST_SCHEDULES)(sortedSchedules);
  for (const sc of schedulesToReplay) {
    if (sc.events.length > limits.maxScheduleEvents) continue;
    checkedSchedules.push(sc.id);
    const scRes = replaySchedule(cfg, sc, idIndexMap, violations);
    recordScheduleOutcome(run, violations, sc.id, scRes, fmtAmount);
  }
};

export const evalOps = {
  buildModelConfig,
  checkLimitViolations,
  collectScheduleAndSpecDuplicates,
  makePolicyFinding,
  pushDuplicateIdentityViolations,
  pushDuplicateSourcePathViolations,
  pushMalformedSourceViolations,
  recordBfsResult,
  recordCandidateWitness,
  recordScheduleOutcome,
  replayAllSchedules,
};
