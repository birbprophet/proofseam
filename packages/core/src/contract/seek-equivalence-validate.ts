import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  safeErrorText,
  type SeamFloatPolicy,
  type SeamSeed,
  validateSeamFloatPolicy,
} from "./seam-value.ts";
import {
  buildVerdict,
  makeSeekWitness,
  type ObservationMismatch,
  type ScheduleExecutionFailure,
  type SeekableEngine,
  type SeekDirectionSummary,
  type SeekEquivalenceFinding,
  type SeekEquivalenceVerdict,
  type SeekObservation,
  type SeekScheduleStep,
  type SeekStepKind,
  type SeekViolationCode,
  seekSchemaOps as sOps,
  type VerifySeekEquivalenceInput,
} from "./seek-equivalence-schema.ts";

const ALLOWED_SCHEDULE_KEYS = new Set<string>([
  "kind",
  "faultId",
  "reason",
  "payload",
  "targetTick",
  "stepsAfterSeek",
]);

const parseScheduleEntry = (
  rawOp: unknown,
  i: number,
  violations: Array<SeekEquivalenceFinding>
):
  | {
      readonly ok: true;
      readonly kind: SeekStepKind;
      readonly faultIdRaw: unknown;
      readonly reasonRaw: unknown;
      readonly hasPayload: boolean;
      readonly payload: unknown;
      readonly targetTick: number;
      readonly stepsRaw: number;
      readonly endTick: number;
      readonly extraKeyFound: boolean;
    }
  | { readonly ok: false } => {
  if (!isPlainRecord(rawOp)) {
    violations.push({
      code: "invalid-input",
      scheduleIndex: i,
      message: "schedule entry must be a plain object",
    });
    return { ok: false };
  }
  let extraKeyFound = false;
  for (const k of Rec.keys(rawOp)) {
    if (!ALLOWED_SCHEDULE_KEYS.has(k)) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: i,
        message: `unknown property ${k} on schedule entry`,
      });
      extraKeyFound = true;
    }
  }
  const kindRaw = Rec.has(rawOp, "kind") ? rawOp["kind"] : undefined;
  if (
    kindRaw !== undefined &&
    kindRaw !== "seek" &&
    kindRaw !== "failed-load"
  ) {
    violations.push({
      code: "invalid-input",
      scheduleIndex: i,
      fieldPath: "kind",
      message: 'schedule step kind must be "seek" or "failed-load"',
    });
    return { ok: false };
  }
  const kind: SeekStepKind = kindRaw ?? "seek";
  const faultIdRaw = Rec.has(rawOp, "faultId") ? rawOp["faultId"] : undefined;
  const reasonRaw = Rec.has(rawOp, "reason") ? rawOp["reason"] : undefined;
  const hasPayload =
    Rec.has(rawOp, "payload") && rawOp["payload"] !== undefined;
  if (kind === "seek") {
    if (faultIdRaw !== undefined || reasonRaw !== undefined || hasPayload) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: i,
        message:
          "faultId, reason, and payload are only valid on failed-load steps",
      });
      return { ok: false };
    }
  } else {
    if (faultIdRaw !== undefined && !isNonBlankWellFormed(faultIdRaw)) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: i,
        fieldPath: "faultId",
        message: "failed-load faultId must be a non-blank well-formed string",
      });
      return { ok: false };
    }
    if (reasonRaw !== undefined && !isNonBlankWellFormed(reasonRaw)) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: i,
        fieldPath: "reason",
        message: "failed-load reason must be a non-blank well-formed string",
      });
      return { ok: false };
    }
  }
  const targetTick = Rec.has(rawOp, "targetTick")
    ? rawOp["targetTick"]
    : undefined;
  const stepsRaw = Rec.has(rawOp, "stepsAfterSeek")
    ? rawOp["stepsAfterSeek"]
    : undefined;
  if (!isSafeNat(targetTick)) {
    violations.push({
      code: "invalid-tick",
      scheduleIndex: i,
      fieldPath: "targetTick",
      message: "targetTick must be a non-negative safe integer",
    });
    return { ok: false };
  }
  if (!isSafeNat(stepsRaw)) {
    violations.push({
      code: "invalid-tick",
      scheduleIndex: i,
      fieldPath: "stepsAfterSeek",
      message: "stepsAfterSeek must be a non-negative safe integer",
    });
    return { ok: false };
  }
  const endTick = targetTick + stepsRaw;
  if (!isSafeNat(endTick)) {
    violations.push({
      code: "invalid-tick",
      scheduleIndex: i,
      fieldPath: "stepsAfterSeek",
      message: "targetTick + stepsAfterSeek exceeds MAX_SAFE_INTEGER",
    });
    return { ok: false };
  }
  return {
    ok: true,
    kind,
    faultIdRaw,
    reasonRaw,
    hasPayload,
    payload: hasPayload ? rawOp["payload"] : undefined,
    targetTick,
    stepsRaw,
    endTick,
    extraKeyFound,
  };
};

const toObservationMismatch = (
  code: SeekViolationCode,
  expectedTick: number,
  observedTick: number,
  diff: {
    readonly path: string;
    readonly leftEncoded: string;
    readonly rightEncoded: string;
    readonly distance?: ObservationMismatch["distance"];
    readonly ulpDelta?: number;
    readonly absDelta?: number;
    readonly message: string;
  }
): ObservationMismatch => ({
  code,
  expectedTick,
  observedTick,
  fieldPath: diff.path,
  expectedValue: diff.leftEncoded,
  observedValue: diff.rightEncoded,
  ...(diff.distance === undefined ? {} : { distance: diff.distance }),
  ...(diff.ulpDelta !== undefined && Number.isFinite(diff.ulpDelta)
    ? { ulpDelta: diff.ulpDelta }
    : {}),
  ...(diff.absDelta !== undefined && Number.isFinite(diff.absDelta)
    ? { absDelta: diff.absDelta }
    : {}),
  message: diff.message,
});

const stepHorizonLoop = (
  engine: SeekableEngine,
  horizon: number,
  trace: Array<SeekObservation>,
  cloneObs: (obs: SeekObservation) => SeekObservation
): Result.Result<
  ReadonlyArray<SeekObservation>,
  {
    readonly code: SeekViolationCode;
    readonly tick: number;
    readonly message: string;
  }
> => {
  for (let t = 1; t <= horizon; t += 1) {
    const stepRaw = Result.try({
      try: () => engine.step(),
      catch: safeErrorText,
    });
    if (Result.isFailure(stepRaw))
      return Result.fail({
        code: "runtime-error",
        tick: t,
        message: `step() threw at tick ${String(t)}: ${stepRaw.failure}`,
      });
    const obs = sOps.validateObservation(
      stepRaw.success,
      `reference[${String(t)}]`
    );
    if (Result.isFailure(obs))
      return Result.fail({
        code: "invalid-observation",
        tick: t,
        message: obs.failure,
      });
    if (obs.success.tick !== t)
      return Result.fail({
        code: "tick-mismatch",
        tick: t,
        message: `reference step() returned tick ${String(obs.success.tick)} instead of ${String(t)}`,
      });
    trace.push(cloneObs(obs.success));
  }
  return Result.succeed(trace);
};

const initSutEngine = (
  createEngine: () => SeekableEngine,
  referenceTrace: ReadonlyArray<SeekObservation>,
  policy: SeamFloatPolicy,
  compareObservations: (
    expected: SeekObservation,
    observed: SeekObservation,
    expectedTick: number,
    policy: SeamFloatPolicy
  ) => ObservationMismatch | undefined
):
  | { readonly ok: true; readonly engine: SeekableEngine }
  | { readonly ok: false; readonly failure: ScheduleExecutionFailure } => {
  const created = Result.try({ try: createEngine, catch: safeErrorText });
  if (Result.isFailure(created)) {
    return {
      ok: false,
      failure: {
        code: "runtime-error",
        phase: "seek",
        scheduleIndex: 0,
        stepOffset: 0,
        expectedTick: 0,
        observedTick: 0,
        fieldPath: "engine",
        expectedValue: '["ok"]',
        observedValue: encodeSeamValue(created.failure),
        message: `createEngine threw: ${created.failure}`,
      },
    };
  }
  const engine = created.success;
  const initRaw = Result.try({
    try: () => engine.observe(),
    catch: safeErrorText,
  });
  if (Result.isFailure(initRaw)) {
    return {
      ok: false,
      failure: {
        code: "runtime-error",
        phase: "determinism",
        scheduleIndex: 0,
        stepOffset: 0,
        expectedTick: 0,
        observedTick: 0,
        fieldPath: "observe",
        expectedValue: '["ok"]',
        observedValue: encodeSeamValue(initRaw.failure),
        message: `observe() threw: ${initRaw.failure}`,
      },
    };
  }
  const initObs = sOps.validateObservation(initRaw.success, "sut[0]");
  if (Result.isFailure(initObs)) {
    return {
      ok: false,
      failure: {
        code: "invalid-observation",
        phase: "determinism",
        scheduleIndex: 0,
        stepOffset: 0,
        expectedTick: 0,
        observedTick: 0,
        fieldPath: "observe",
        expectedValue: '["valid-observation"]',
        observedValue: encodeSeamValue(initRaw.success),
        message: initObs.failure,
      },
    };
  }
  const refZero = referenceTrace[0];
  if (refZero !== undefined) {
    const initDiff = compareObservations(refZero, initObs.success, 0, policy);
    if (initDiff !== undefined) {
      return {
        ok: false,
        failure: {
          code: "non-deterministic-replay",
          phase: "determinism",
          scheduleIndex: 0,
          stepOffset: 0,
          expectedTick: initDiff.expectedTick,
          observedTick: initDiff.observedTick,
          fieldPath: initDiff.fieldPath,
          expectedValue: initDiff.expectedValue,
          observedValue: initDiff.observedValue,
          ...(initDiff.ulpDelta === undefined
            ? {}
            : { ulpDelta: initDiff.ulpDelta }),
          ...(initDiff.absDelta === undefined
            ? {}
            : { absDelta: initDiff.absDelta }),
          message: `fresh engine initial state diverged from reference: ${initDiff.message}`,
        },
      };
    }
  }
  return { ok: true, engine };
};

const shrinkFailingSchedule = (args: {
  readonly createEngine: () => SeekableEngine;
  readonly schedule: ReadonlyArray<SeekScheduleStep>;
  readonly initialFailure: ScheduleExecutionFailure;
  readonly referenceTrace: ReadonlyArray<SeekObservation>;
  readonly policy: SeamFloatPolicy;
  readonly executeSchedule: (
    createEngine: () => SeekableEngine,
    schedule: ReadonlyArray<SeekScheduleStep>,
    referenceTrace: ReadonlyArray<SeekObservation>,
    policy: SeamFloatPolicy
  ) =>
    | { readonly ok: true; readonly stepsChecked: number }
    | { readonly ok: false; readonly failure: ScheduleExecutionFailure };
}): {
  readonly minimalSchedule: ReadonlyArray<SeekScheduleStep>;
  readonly failure: ScheduleExecutionFailure;
} => {
  const {
    createEngine,
    schedule,
    initialFailure,
    referenceTrace,
    policy,
    executeSchedule,
  } = args;
  const failingOp = schedule[initialFailure.scheduleIndex];
  if (failingOp === undefined) {
    return { minimalSchedule: schedule, failure: initialFailure };
  }
  let best: Array<SeekScheduleStep> = [
    ...schedule.slice(0, initialFailure.scheduleIndex),
    sOps.withSteps(failingOp, initialFailure.stepOffset),
  ];
  let bestFailure = initialFailure;

  if (best.length > 1) {
    const lastOnly = best.slice(-1);
    const tryLast = executeSchedule(
      createEngine,
      lastOnly,
      referenceTrace,
      policy
    );
    if (!tryLast.ok) {
      best = lastOnly;
      bestFailure = tryLast.failure;
    }
  }

  let idx = 0;
  while (idx < best.length - 1) {
    const candidate = [...best.slice(0, idx), ...best.slice(idx + 1)];
    const attempt = executeSchedule(
      createEngine,
      candidate,
      referenceTrace,
      policy
    );
    if (!attempt.ok) {
      best = candidate;
      bestFailure = attempt.failure;
    } else {
      idx += 1;
    }
  }

  for (let i = 0; i < best.length - 1; i += 1) {
    const op = best[i];
    if (op === undefined || op.stepsAfterSeek === 0) continue;
    const tryZero = Arr.map(best, (item, j) =>
      j === i ? sOps.withSteps(item, 0) : item
    );
    const attemptZero = executeSchedule(
      createEngine,
      tryZero,
      referenceTrace,
      policy
    );
    if (!attemptZero.ok) {
      best = tryZero;
      bestFailure = attemptZero.failure;
      continue;
    }
    let lo = 1;
    let hi = op.stepsAfterSeek;
    while (lo < hi) {
      const mid = Math.floor((lo + hi) / 2);
      const tryMid = Arr.map(best, (item, j) =>
        j === i ? sOps.withSteps(item, mid) : item
      );
      const attemptMid = executeSchedule(
        createEngine,
        tryMid,
        referenceTrace,
        policy
      );
      if (!attemptMid.ok) {
        best = tryMid;
        bestFailure = attemptMid.failure;
        hi = mid;
      } else {
        lo = mid + 1;
      }
    }
  }

  return { minimalSchedule: best, failure: bestFailure };
};

const validateVerifyHeader = (
  input: VerifySeekEquivalenceInput
):
  | { readonly ok: false; readonly verdict: SeekEquivalenceVerdict }
  | {
      readonly ok: true;
      readonly seamId: string;
      readonly target: string;
      readonly seed: SeamSeed;
      readonly caseId: string;
      readonly policy: SeamFloatPolicy;
    } => {
  if (!isPlainRecord(input))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        "<input>",
        "seek equivalence input must be a plain object"
      ),
    };
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  if (!isNonBlankWellFormed(input.seamId))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "seamId must be a non-blank well-formed string"
      ),
    };
  if (input.target !== undefined && !isNonBlankWellFormed(input.target))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "target must be a non-blank well-formed string"
      ),
    };
  if (input.seed !== undefined && !isSafeSeed(input.seed))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "seed must be a safe integer (not -0) or non-blank string"
      ),
    };
  if (input.caseId !== undefined && !isNonBlankWellFormed(input.caseId))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "caseId must be a non-blank well-formed string"
      ),
    };
  const target = isNonBlankWellFormed(input.target) ? input.target : seamId;
  const seed: SeamSeed = isSafeSeed(input.seed) ? input.seed : 0;
  const caseId = isNonBlankWellFormed(input.caseId) ? input.caseId : seamId;
  if (typeof input.createEngine !== "function")
    return {
      ok: false,
      verdict: sOps.refuseInput(seamId, "createEngine must be a function"),
    };
  if (input.maxTick !== undefined && !isSafeNat(input.maxTick))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "maxTick must be a non-negative safe integer",
        "invalid-tick"
      ),
    };
  const tolRes = validateSeamFloatPolicy(input.tolerance);
  if (Result.isFailure(tolRes))
    return { ok: false, verdict: sOps.refuseInput(seamId, tolRes.failure) };
  if (
    input.requireDeterminismCheck !== undefined &&
    typeof input.requireDeterminismCheck !== "boolean"
  )
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "requireDeterminismCheck must be a boolean"
      ),
    };
  if (
    input.shrinkWitness !== undefined &&
    typeof input.shrinkWitness !== "boolean"
  )
    return {
      ok: false,
      verdict: sOps.refuseInput(seamId, "shrinkWitness must be a boolean"),
    };
  return { ok: true, seamId, target, seed, caseId, policy: tolRes.success };
};

const checkDeterminismPass = (args: {
  readonly seamId: string;
  readonly target: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly horizon: number;
  readonly directions: SeekDirectionSummary;
  readonly policy: SeamFloatPolicy;
  readonly referenceTrace: ReadonlyArray<SeekObservation>;
  readonly refPass2: Result.Result<
    ReadonlyArray<SeekObservation>,
    {
      readonly code: SeekViolationCode;
      readonly tick: number;
      readonly message: string;
    }
  >;
  readonly compareObservations: (
    expected: SeekObservation,
    observed: SeekObservation,
    expectedTick: number,
    policy: SeamFloatPolicy
  ) => ObservationMismatch | undefined;
}): SeekEquivalenceVerdict | undefined => {
  const {
    seamId,
    target,
    seed,
    caseId,
    horizon,
    directions,
    policy,
    referenceTrace,
    refPass2,
    compareObservations,
  } = args;
  if (Result.isFailure(refPass2)) {
    return buildVerdict({
      seamId,
      horizon,
      operationsChecked: 0,
      stepsChecked: 0,
      directions,
      failureWitness: null,
      violations: [
        {
          code: "non-deterministic-replay",
          tick: refPass2.failure.tick,
          message: `second reference run failed: ${refPass2.failure.message}`,
        },
      ],
    });
  }
  const replayTrace = refPass2.success;
  for (let t = 0; t <= horizon; t += 1) {
    const r1 = referenceTrace[t];
    const r2 = replayTrace[t];
    if (r1 === undefined || r2 === undefined) continue;
    const diff = compareObservations(r1, r2, t, policy);
    if (diff !== undefined) {
      const message = `non-deterministic replay at tick ${String(t)}: ${diff.message}`;
      return buildVerdict({
        seamId,
        horizon,
        operationsChecked: 0,
        stepsChecked: t,
        directions,
        failureWitness: makeSeekWitness({
          target,
          seed,
          caseId,
          phase: "determinism",
          scheduleIndex: 0,
          stepOffset: t,
          expectedTick: t,
          observedTick: diff.observedTick,
          fieldPath: diff.fieldPath,
          expectedValue: diff.expectedValue,
          observedValue: diff.observedValue,
          ...(diff.distance === undefined ? {} : { distance: diff.distance }),
          ...(diff.ulpDelta === undefined ? {} : { ulpDelta: diff.ulpDelta }),
          ...(diff.absDelta === undefined ? {} : { absDelta: diff.absDelta }),
          minimalFailingSchedule: [{ targetTick: 0, stepsAfterSeek: t }],
          message,
        }),
        violations: [
          {
            code: "non-deterministic-replay",
            tick: t,
            fieldPath: diff.fieldPath,
            message,
          },
        ],
      });
    }
  }
  return undefined;
};

export const seekValidateOps = {
  parseScheduleEntry,
  toObservationMismatch,
  stepHorizonLoop,
  initSutEngine,
  shrinkFailingSchedule,
  validateVerifyHeader,
  checkDeterminismPass,
};
