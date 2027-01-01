import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  cloneSeamValue,
  compareSeamValues,
  encodeSeamValue,
  EXACT_SEAM_FLOAT_POLICY,
  isNonBlankWellFormed,
  safeErrorText,
  type SeamFloatPolicy,
} from "./seam-value.ts";
import {
  buildVerdict,
  EMPTY_DIRECTIONS,
  type ObservationMismatch,
  type ScheduleExecutionFailure,
  type SeekableEngine,
  type SeekDirectionSummary,
  type SeekEquivalenceFinding,
  type SeekEquivalenceVerdict,
  type SeekFailureWitness,
  type SeekObservation,
  type SeekScheduleStep,
  type SeekViolationCode,
  seekSchemaOps as sOps,
  type VerifySeekEquivalenceInput,
} from "./seek-equivalence-schema.ts";
import { seekTraceOps as traceOps } from "./seek-equivalence-trace.ts";
import { seekValidateOps as valOps } from "./seek-equivalence-validate.ts";
import { parseStrictJson } from "./strict-json.ts";
import { reviveTraceJson } from "./transcript.ts";

export {
  SEEK_EQUIVALENCE_SCHEMA_VERSION,
  type SeekableEngine,
  SeekDirectionSummary,
  SeekEquivalenceFinding,
  SeekEquivalenceTraceInput,
  SeekEquivalenceVerdict,
  SeekFailurePhase,
  SeekFailureWitness,
  SeekLoadRejection,
  SeekObservation,
  SeekRunTrace,
  SeekScheduleStep,
  SeekStepKind,
  SeekViolationCode,
  type VerifySeekEquivalenceInput,
} from "./seek-equivalence-schema.ts";

const validateSchedule = (
  rawSchedule: unknown,
  maxTick: number | undefined,
  violations: Array<SeekEquivalenceFinding>
): {
  readonly steps: ReadonlyArray<SeekScheduleStep>;
  readonly horizon: number;
  readonly directions: SeekDirectionSummary;
} | null => {
  if (!Arr.isArray(rawSchedule)) {
    violations.push({
      code: "invalid-input",
      message: "schedule must be an array",
    });
    return null;
  }
  if (rawSchedule.length === 0) {
    violations.push({
      code: "empty-schedule",
      message: "seek schedule must contain at least one operation",
    });
    return null;
  }
  const steps: Array<SeekScheduleStep> = [];
  let horizon = 0;
  let currentTick = 0;
  let forward = 0;
  let backward = 0;
  let repeated = 0;
  let zero = 0;
  let failedLoad = 0;
  let ok = true;

  for (let i = 0; i < rawSchedule.length; i += 1) {
    const parsed = valOps.parseScheduleEntry(rawSchedule[i], i, violations);
    if (!parsed.ok) {
      ok = false;
      continue;
    }
    if (parsed.extraKeyFound) ok = false;
    const {
      kind,
      faultIdRaw,
      reasonRaw,
      hasPayload,
      payload,
      targetTick,
      stepsRaw,
      endTick,
    } = parsed;
    if (maxTick !== undefined && (targetTick > maxTick || endTick > maxTick)) {
      violations.push({
        code: "tick-out-of-range",
        scheduleIndex: i,
        tick: endTick,
        message: `schedule range [${String(targetTick)}, ${String(endTick)}] exceeds maxTick ${String(maxTick)}`,
      });
      ok = false;
      continue;
    }
    if (kind === "failed-load") {
      failedLoad += 1;
    } else {
      if (targetTick === 0) zero += 1;
      if (targetTick > currentTick) forward += 1;
      else if (targetTick < currentTick) backward += 1;
      else repeated += 1;
    }
    currentTick = endTick;
    if (endTick > horizon) horizon = endTick;
    steps.push({
      ...(kind === "failed-load" ? { kind: "failed-load" as const } : {}),
      ...(faultIdRaw !== undefined && isNonBlankWellFormed(faultIdRaw)
        ? { faultId: faultIdRaw }
        : {}),
      ...(reasonRaw !== undefined && isNonBlankWellFormed(reasonRaw)
        ? { reason: reasonRaw }
        : {}),
      ...(hasPayload ? { payload } : {}),
      targetTick,
      stepsAfterSeek: stepsRaw,
    });
  }

  return ok
    ? {
        steps,
        horizon,
        directions: { forward, backward, repeated, zero, failedLoad },
      }
    : null;
};

const compareObservations = (
  expected: SeekObservation,
  observed: SeekObservation,
  expectedTick: number,
  policy: SeamFloatPolicy
): ObservationMismatch | undefined => {
  if (observed.tick !== expectedTick) {
    return {
      code: "tick-mismatch",
      expectedTick,
      observedTick: observed.tick,
      fieldPath: "tick",
      expectedValue: encodeSeamValue(expectedTick),
      observedValue: encodeSeamValue(observed.tick),
      message: `observed tick ${String(observed.tick)} does not match expected tick ${String(expectedTick)}`,
    };
  }
  const stateDiff = compareSeamValues({
    left: expected.state,
    right: observed.state,
    policy,
    rootPath: "state",
  });
  if (stateDiff !== undefined)
    return valOps.toObservationMismatch(
      "state-divergence",
      expectedTick,
      observed.tick,
      stateDiff
    );
  if (expected.events.length !== observed.events.length) {
    return {
      code: "event-count-mismatch",
      expectedTick,
      observedTick: observed.tick,
      fieldPath: "events.length",
      expectedValue: encodeSeamValue(expected.events.length),
      observedValue: encodeSeamValue(observed.events.length),
      message: `emitted event count mismatch at tick ${String(expectedTick)}: expected ${String(expected.events.length)}, observed ${String(observed.events.length)}`,
    };
  }
  const eventsDiff = compareSeamValues({
    left: expected.events,
    right: observed.events,
    policy,
    rootPath: "events",
  });
  if (eventsDiff !== undefined)
    return valOps.toObservationMismatch(
      "event-divergence",
      expectedTick,
      observed.tick,
      eventsDiff
    );
  return undefined;
};

const runFromZero = (
  createEngine: () => SeekableEngine,
  horizon: number
): Result.Result<
  ReadonlyArray<SeekObservation>,
  {
    readonly code: SeekViolationCode;
    readonly tick: number;
    readonly message: string;
  }
> => {
  const init = sOps.initRefEngine(createEngine);
  if (Result.isFailure(init)) return Result.fail(init.failure);
  const cloneObs = (obs: SeekObservation): SeekObservation => ({
    tick: obs.tick,
    state: cloneSeamValue(obs.state),
    events: Arr.map(obs.events, (e) => cloneSeamValue(e)),
  });
  return valOps.stepHorizonLoop(
    init.success.engine,
    horizon,
    [cloneObs(init.success.initObs)],
    cloneObs
  );
};

const executeSchedule = (
  createEngine: () => SeekableEngine,
  schedule: ReadonlyArray<SeekScheduleStep>,
  referenceTrace: ReadonlyArray<SeekObservation>,
  policy: SeamFloatPolicy
):
  | { readonly ok: true; readonly stepsChecked: number }
  | { readonly ok: false; readonly failure: ScheduleExecutionFailure } => {
  const init = valOps.initSutEngine(
    createEngine,
    referenceTrace,
    policy,
    compareObservations
  );
  if (!init.ok) return init;
  const { engine } = init;

  let stepsChecked = 0;
  let sawFailedLoad = false;
  for (let i = 0; i < schedule.length; i += 1) {
    const op = schedule[i];
    if (op === undefined) continue;
    if (op.kind === "failed-load") {
      sawFailedLoad = true;
      const faultId = op.faultId ?? "failed-load";
      if (typeof engine.attemptFailedLoad !== "function") {
        return sOps.execCallFail({
          code: "failed-load-not-rejected",
          phase: "failed-load",
          scheduleIndex: i,
          stepOffset: 0,
          tick: op.targetTick,
          fieldPath: "attemptFailedLoad",
          expectedValue: '["load-rejected"]',
          observedValue: '["missing-handler"]',
          message: `schedule contains failed-load step (${faultId}) but engine lacks attemptFailedLoad()`,
        });
      }
      const attempt = Result.try({
        try: () => engine.attemptFailedLoad?.(faultId, op.payload),
        catch: safeErrorText,
      });
      if (Result.isFailure(attempt)) {
        return sOps.execCallFail({
          code: "runtime-error",
          phase: "failed-load",
          scheduleIndex: i,
          stepOffset: 0,
          tick: op.targetTick,
          fieldPath: "attemptFailedLoad",
          expectedValue: '["load-rejected"]',
          observedValue: encodeSeamValue(attempt.failure),
          message: `attemptFailedLoad(${faultId}) threw unexpected exception instead of returning typed load rejection: ${attempt.failure}`,
        });
      }
      const rawReturn: unknown = attempt.success;
      const rejected =
        Result.isResult(rawReturn) && Result.isFailure(rawReturn);
      if (!rejected) {
        return sOps.execCallFail({
          code: "failed-load-not-rejected",
          phase: "failed-load",
          scheduleIndex: i,
          stepOffset: 0,
          tick: op.targetTick,
          fieldPath: "attemptFailedLoad",
          expectedValue: '["load-rejected"]',
          observedValue: '["accepted"]',
          message: `failed-load step (${faultId}) was not rejected by engine`,
        });
      }
      const validatedRejection = sOps.validateLoadRejection(
        rawReturn.failure,
        faultId
      );
      if (Result.isFailure(validatedRejection)) {
        return sOps.execCallFail({
          code: "failed-load-not-rejected",
          phase: "failed-load",
          scheduleIndex: i,
          stepOffset: 0,
          tick: op.targetTick,
          fieldPath: "attemptFailedLoad",
          expectedValue: '["load-rejected"]',
          observedValue: encodeSeamValue(rawReturn.failure),
          message: `failed-load step (${faultId}) returned invalid load rejection: ${validatedRejection.failure}`,
        });
      }
    }
    const seekRes = sOps.trySeekOrStep({
      call: () => engine.seek(op.targetTick),
      label: `seek[${String(i)}]`,
      fieldPath: "seek",
      errPrefix: `seek(${String(op.targetTick)}) threw`,
      sawFailedLoad,
      basePhase: "seek",
      scheduleIndex: i,
      stepOffset: 0,
      tick: op.targetTick,
    });
    if (!seekRes.ok) return seekRes;
    const refAtTarget = referenceTrace[op.targetTick];
    if (refAtTarget !== undefined) {
      const seekPolicy = sawFailedLoad ? EXACT_SEAM_FLOAT_POLICY : policy;
      const diff = compareObservations(
        refAtTarget,
        seekRes.obs,
        op.targetTick,
        seekPolicy
      );
      if (diff !== undefined) {
        return sOps.execFail({
          code: sawFailedLoad ? "post-failed-load-contamination" : diff.code,
          phase: sawFailedLoad ? "post-failed-load" : "seek",
          scheduleIndex: i,
          stepOffset: 0,
          expectedTick: diff.expectedTick,
          observedTick: diff.observedTick,
          fieldPath: diff.fieldPath,
          expectedValue: diff.expectedValue,
          observedValue: diff.observedValue,
          ...(diff.distance === undefined ? {} : { distance: diff.distance }),
          ...(diff.ulpDelta === undefined ? {} : { ulpDelta: diff.ulpDelta }),
          ...(diff.absDelta === undefined ? {} : { absDelta: diff.absDelta }),
          message: diff.message,
        });
      }
    }
    stepsChecked += 1;

    for (let k = 1; k <= op.stepsAfterSeek; k += 1) {
      const expectedTick = op.targetTick + k;
      const stepRes = sOps.trySeekOrStep({
        call: () => engine.step(),
        label: `seek[${String(i)}]+${String(k)}`,
        fieldPath: "step",
        errPrefix: `step() threw after seek(${String(op.targetTick)}) at offset ${String(k)}`,
        sawFailedLoad,
        basePhase: "post-step",
        scheduleIndex: i,
        stepOffset: k,
        tick: expectedTick,
      });
      if (!stepRes.ok) return stepRes;
      const refAtStep = referenceTrace[expectedTick];
      if (refAtStep !== undefined) {
        const stepPolicy = sawFailedLoad ? EXACT_SEAM_FLOAT_POLICY : policy;
        const diff = compareObservations(
          refAtStep,
          stepRes.obs,
          expectedTick,
          stepPolicy
        );
        if (diff !== undefined) {
          return sOps.execDiffFail(
            diff,
            sawFailedLoad ? "post-failed-load-contamination" : diff.code,
            sawFailedLoad ? "post-failed-load" : "post-step",
            i,
            k
          );
        }
      }
      stepsChecked += 1;
    }
  }
  return { ok: true, stepsChecked };
};

export const verifySeekEquivalence = (
  input: VerifySeekEquivalenceInput
): SeekEquivalenceVerdict => {
  const header = valOps.validateVerifyHeader(input);
  if (!header.ok) return header.verdict;
  const { seamId, target, seed, caseId, policy } = header;

  const violations: Array<SeekEquivalenceFinding> = [];
  const validatedSchedule = validateSchedule(
    input.schedule,
    input.maxTick,
    violations
  );
  if (validatedSchedule === null) {
    return buildVerdict({
      seamId,
      horizon: 0,
      operationsChecked: 0,
      stepsChecked: 0,
      directions: EMPTY_DIRECTIONS,
      failureWitness: null,
      violations,
    });
  }

  const { steps: schedule, horizon, directions } = validatedSchedule;
  const refPass1 = runFromZero(input.createEngine, horizon);
  if (Result.isFailure(refPass1)) {
    return buildVerdict({
      seamId,
      horizon,
      operationsChecked: 0,
      stepsChecked: 0,
      directions,
      failureWitness: null,
      violations: [
        {
          code: refPass1.failure.code,
          tick: refPass1.failure.tick,
          message: refPass1.failure.message,
        },
      ],
    });
  }
  const referenceTrace = refPass1.success;

  if (input.requireDeterminismCheck !== false) {
    const detVerdict = valOps.checkDeterminismPass({
      seamId,
      target,
      seed,
      caseId,
      horizon,
      directions,
      policy,
      referenceTrace,
      refPass2: runFromZero(input.createEngine, horizon),
      compareObservations,
    });
    if (detVerdict !== undefined) return detVerdict;
  }

  const runResult = executeSchedule(
    input.createEngine,
    schedule,
    referenceTrace,
    policy
  );
  if (runResult.ok) {
    return buildVerdict({
      seamId,
      horizon,
      operationsChecked: schedule.length,
      stepsChecked: runResult.stepsChecked,
      directions,
      failureWitness: null,
      violations: [],
    });
  }

  const shrunk =
    input.shrinkWitness !== false
      ? valOps.shrinkFailingSchedule({
          createEngine: input.createEngine,
          schedule,
          initialFailure: runResult.failure,
          referenceTrace,
          policy,
          executeSchedule,
        })
      : {
          minimalSchedule: schedule.slice(
            0,
            runResult.failure.scheduleIndex + 1
          ),
          failure: runResult.failure,
        };
  return traceOps.buildShrunkVerdict({
    seamId,
    target,
    seed,
    caseId,
    horizon,
    directions,
    initialFailure: runResult.failure,
    shrunk,
  });
};

export const evaluateSeekEquivalence = (
  raw: unknown
): SeekEquivalenceVerdict => {
  const header = traceOps.validateTraceHeader(raw);
  if (!header.ok) return header.verdict;
  const { record, seamId, target, seed, caseId, maxTickRaw, policy } = header;

  const violations: Array<SeekEquivalenceFinding> = [];
  const validatedSchedule = validateSchedule(
    Rec.has(record, "schedule") ? record["schedule"] : undefined,
    maxTickRaw,
    violations
  );
  if (validatedSchedule === null) {
    return buildVerdict({
      seamId,
      horizon: 0,
      operationsChecked: 0,
      stepsChecked: 0,
      directions: EMPTY_DIRECTIONS,
      failureWitness: null,
      violations,
    });
  }
  const { steps: schedule, horizon, directions } = validatedSchedule;

  const refParsed = traceOps.parseReferenceTraces({
    record,
    seamId,
    target,
    seed,
    caseId,
    horizon,
    directions,
    policy,
    compareObservations,
  });
  if (!refParsed.ok) return refParsed.verdict;
  const { refTrace } = refParsed;

  const rawSeekRuns = Rec.has(record, "seekRuns")
    ? record["seekRuns"]
    : undefined;
  if (!Arr.isArray(rawSeekRuns)) {
    return buildVerdict({
      seamId,
      horizon,
      operationsChecked: 0,
      stepsChecked: 0,
      directions,
      failureWitness: null,
      violations: [
        { code: "invalid-input", message: "seekRuns must be an array" },
      ],
    });
  }

  const runsByIndex = traceOps.parseSeekRuns(
    rawSeekRuns,
    schedule.length,
    violations
  );

  let stepsChecked = 0;
  let sawFailedLoad = false;
  let failureWitness: SeekFailureWitness | null = null;
  for (let i = 0; i < schedule.length; i += 1) {
    const op = schedule[i];
    if (op === undefined) continue;
    const isFailedLoad = op.kind === "failed-load";
    if (isFailedLoad) sawFailedLoad = true;
    const run = runsByIndex.get(i);
    if (run === undefined) {
      violations.push({
        code: "missing-seek-run",
        scheduleIndex: i,
        tick: op.targetTick,
        message: `missing seekRun for scheduleIndex ${String(i)}`,
      });
      continue;
    }
    if (!isFailedLoad && run.hasFaultRejection) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: i,
        tick: op.targetTick,
        fieldPath: "faultRejection",
        message: "faultRejection is only valid on failed-load steps",
      });
      continue;
    }
    if (isFailedLoad && run.faultRejected !== true) {
      const faultId = op.faultId ?? "failed-load";
      failureWitness = traceOps.recordFailedLoadRunFailure({
        target,
        seed,
        caseId,
        schedule,
        i,
        op,
        fieldPath: "faultRejected",
        expectedValue: '["b",true]',
        observedRaw: run.faultRejected,
        message: `failed-load step (${faultId}) must report faultRejected: true`,
        violations,
        existingWitness: failureWitness,
      });
      continue;
    }
    if (isFailedLoad) {
      const faultId = op.faultId ?? "failed-load";
      const rejRes = sOps.validateLoadRejection(run.faultRejection, faultId);
      if (Result.isFailure(rejRes)) {
        failureWitness = traceOps.recordFailedLoadRunFailure({
          target,
          seed,
          caseId,
          schedule,
          i,
          op,
          fieldPath: "faultRejection",
          expectedValue: '["load-rejected"]',
          observedRaw: run.faultRejection,
          message: `failed-load step (${faultId}) requires valid attributed faultRejection: ${rejRes.failure}`,
          violations,
          existingWitness: failureWitness,
        });
        continue;
      }
    }
    if (!traceOps.checkRunShape({ run, op, i, violations })) continue;
    for (let k = 0; k <= op.stepsAfterSeek; k += 1) {
      const expectedTick = op.targetTick + k;
      const expectedObs = refTrace[expectedTick];
      const observedObs = run.observations[k];
      if (expectedObs === undefined || observedObs === undefined) continue;
      const obsPolicy = sawFailedLoad ? EXACT_SEAM_FLOAT_POLICY : policy;
      const diff = compareObservations(
        expectedObs,
        observedObs,
        expectedTick,
        obsPolicy
      );
      if (diff !== undefined) {
        failureWitness = traceOps.recordTraceObsDiff({
          target,
          seed,
          caseId,
          schedule,
          i,
          k,
          op,
          expectedTick,
          sawFailedLoad,
          diff,
          violations,
          existingWitness: failureWitness,
        });
        break;
      }
      stepsChecked += 1;
    }
  }

  return buildVerdict({
    seamId,
    horizon,
    operationsChecked: schedule.length,
    stepsChecked,
    directions,
    failureWitness,
    violations,
  });
};

export const evaluateSeekEquivalenceJson = (
  raw: string
): SeekEquivalenceVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return sOps.refuseInput("<input>", parsed.failure.message);
  return evaluateSeekEquivalence(reviveTraceJson(parsed.success));
};
