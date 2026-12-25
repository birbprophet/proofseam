import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  cloneSeamValue,
  compareSeamValues,
  digestSeamValue,
  encodeSeamValue,
  EXACT_SEAM_FLOAT_POLICY,
  extractEntityAndField,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  NonBlankWellFormedString as NB,
  safeErrorText,
  SeamDistance,
  SeamFloatPolicy,
  SeamSeed,
  validateSeamFloatPolicy,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { kit, Nat, Sha256Digest as H } from "./text.ts";
import { reviveTraceJson } from "./transcript.ts";

export const SEEK_EQUIVALENCE_SCHEMA_VERSION = "seek-equivalence/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "value cannot be -0")
);

export const SeekStepKind = Lit(["seek", "failed-load"]);
export type SeekStepKind = typeof SeekStepKind.Type;

export const SeekLoadRejection = St({
  _tag: L("load-rejected"),
  faultId: NB,
  reason: NB,
  code: Opt(NB),
});
export type SeekLoadRejection = typeof SeekLoadRejection.Type;

export const SeekScheduleStep = St({
  kind: Opt(SeekStepKind),
  faultId: Opt(NB),
  reason: Opt(NB),
  payload: Opt(S.Unknown),
  targetTick: StrictNat,
  stepsAfterSeek: StrictNat,
});
export type SeekScheduleStep = typeof SeekScheduleStep.Type;

export const SeekObservation = St({
  tick: StrictNat,
  state: S.Unknown,
  events: A(S.Unknown),
});
export type SeekObservation = typeof SeekObservation.Type;

export const SeekRunTrace = St({
  scheduleIndex: StrictNat,
  targetTick: StrictNat,
  faultRejected: Opt(S.Boolean),
  faultRejection: Opt(SeekLoadRejection),
  observations: A(SeekObservation),
});
export type SeekRunTrace = typeof SeekRunTrace.Type;

export const SeekEquivalenceTraceInput = St({
  schemaVersion: L(SEEK_EQUIVALENCE_SCHEMA_VERSION),
  seamId: NB,
  target: Opt(NB),
  seed: Opt(SeamSeed),
  caseId: Opt(NB),
  maxTick: Opt(StrictNat),
  tolerance: Opt(SeamFloatPolicy),
  referenceTrace: A(SeekObservation),
  referenceReplayTrace: Opt(A(SeekObservation)),
  schedule: A(SeekScheduleStep),
  seekRuns: A(SeekRunTrace),
});
export type SeekEquivalenceTraceInput = typeof SeekEquivalenceTraceInput.Type;

export const SeekDirectionSummary = St({
  forward: StrictNat,
  backward: StrictNat,
  repeated: StrictNat,
  zero: StrictNat,
  failedLoad: StrictNat,
});
export type SeekDirectionSummary = typeof SeekDirectionSummary.Type;

export const SeekViolationCode = Lit([
  "invalid-input",
  "empty-schedule",
  "invalid-tick",
  "tick-out-of-range",
  "invalid-observation",
  "tick-mismatch",
  "non-deterministic-replay",
  "state-divergence",
  "event-count-mismatch",
  "event-divergence",
  "missing-seek-run",
  "failed-load-not-rejected",
  "post-failed-load-contamination",
  "runtime-error",
]);
export type SeekViolationCode = typeof SeekViolationCode.Type;

export const SeekFailurePhase = Lit([
  "determinism",
  "seek",
  "post-step",
  "failed-load",
  "post-failed-load",
]);
export type SeekFailurePhase = typeof SeekFailurePhase.Type;

export const SeekFailureWitness = St({
  target: NB,
  tick: StrictNat,
  entity: NB,
  field: NB,
  expected: S.String,
  actual: S.String,
  seed: SeamSeed,
  caseId: NB,
  distance: Opt(SeamDistance),
  phase: SeekFailurePhase,
  scheduleIndex: StrictNat,
  stepOffset: StrictNat,
  expectedTick: StrictNat,
  observedTick: StrictNat,
  fieldPath: NB,
  expectedValue: S.String,
  observedValue: S.String,
  ulpDelta: Opt(S.Finite),
  absDelta: Opt(S.Finite),
  minimalFailingSchedule: A(SeekScheduleStep),
  message: NB,
});
export type SeekFailureWitness = typeof SeekFailureWitness.Type;

export const SeekEquivalenceFinding = St({
  code: SeekViolationCode,
  scheduleIndex: Opt(StrictNat),
  tick: Opt(StrictNat),
  fieldPath: Opt(NB),
  message: NB,
});
export type SeekEquivalenceFinding = typeof SeekEquivalenceFinding.Type;

export const SeekEquivalenceVerdict = St({
  schemaVersion: L(SEEK_EQUIVALENCE_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  horizon: StrictNat,
  operationsChecked: StrictNat,
  stepsChecked: StrictNat,
  directions: SeekDirectionSummary,
  failureWitness: S.NullOr(SeekFailureWitness),
  violations: A(SeekEquivalenceFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0) &&
    (!v.accepted || v.failureWitness === null)
      ? undefined
      : "accepted iff zero violations and no failure witness"
  )
);
export type SeekEquivalenceVerdict = typeof SeekEquivalenceVerdict.Type;

export interface SeekableEngine {
  readonly observe: () => SeekObservation;
  readonly step: () => SeekObservation;
  readonly seek: (targetTick: number) => SeekObservation;
  readonly attemptFailedLoad?: (
    faultId: string,
    payload?: unknown
  ) => Result.Result<void, SeekLoadRejection>;
}

export interface VerifySeekEquivalenceInput {
  readonly seamId: string;
  readonly target?: string;
  readonly seed?: SeamSeed;
  readonly caseId?: string;
  readonly createEngine: () => SeekableEngine;
  readonly schedule: ReadonlyArray<SeekScheduleStep>;
  readonly maxTick?: number;
  readonly tolerance?: SeamFloatPolicy;
  readonly requireDeterminismCheck?: boolean;
  readonly shrinkWitness?: boolean;
}

const EMPTY_DIRECTIONS: SeekDirectionSummary = {
  forward: 0,
  backward: 0,
  repeated: 0,
  zero: 0,
  failedLoad: 0,
};

const findingSortKey = (f: SeekEquivalenceFinding): string =>
  canonicalJson([
    f.code,
    f.scheduleIndex ?? -1,
    f.tick ?? -1,
    f.fieldPath ?? "",
    f.message,
  ]);

const buildVerdict = (input: {
  readonly seamId: string;
  readonly horizon: number;
  readonly operationsChecked: number;
  readonly stepsChecked: number;
  readonly directions: SeekDirectionSummary;
  readonly failureWitness: SeekFailureWitness | null;
  readonly violations: ReadonlyArray<SeekEquivalenceFinding>;
}): SeekEquivalenceVerdict => {
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const violations = kit.sortBy(input.violations, findingSortKey);
  const accepted = violations.length === 0;
  const horizon = isSafeNat(input.horizon) ? input.horizon : 0;
  const operationsChecked = isSafeNat(input.operationsChecked)
    ? input.operationsChecked
    : 0;
  const stepsChecked = isSafeNat(input.stepsChecked) ? input.stepsChecked : 0;
  const failureWitness = accepted ? null : input.failureWitness;
  return {
    schemaVersion: SEEK_EQUIVALENCE_SCHEMA_VERSION,
    seamId,
    accepted,
    horizon,
    operationsChecked,
    stepsChecked,
    directions: input.directions,
    failureWitness,
    violations,
    verdictDigest: digestSeamValue("seek-equivalence-verdict/1", {
      schemaVersion: SEEK_EQUIVALENCE_SCHEMA_VERSION,
      seamId,
      accepted,
      horizon,
      operationsChecked,
      stepsChecked,
      directions: input.directions,
      failureWitness,
      violations,
    }),
  };
};

const refuseInput = (
  seamId: string,
  message: string,
  code: SeekViolationCode = "invalid-input"
): SeekEquivalenceVerdict =>
  buildVerdict({
    seamId,
    horizon: 0,
    operationsChecked: 0,
    stepsChecked: 0,
    directions: EMPTY_DIRECTIONS,
    failureWitness: null,
    violations: [{ code, message }],
  });

const ALLOWED_SCHEDULE_KEYS = new Set<string>([
  "kind",
  "faultId",
  "reason",
  "payload",
  "targetTick",
  "stepsAfterSeek",
]);

const ALLOWED_OBS_KEYS = new Set<string>(["tick", "state", "events"]);

const ALLOWED_TRACE_INPUT_KEYS = new Set<string>([
  "schemaVersion",
  "seamId",
  "target",
  "seed",
  "caseId",
  "maxTick",
  "tolerance",
  "referenceTrace",
  "referenceReplayTrace",
  "schedule",
  "seekRuns",
]);

const ALLOWED_SEEK_RUN_KEYS = new Set<string>([
  "scheduleIndex",
  "targetTick",
  "faultRejected",
  "faultRejection",
  "observations",
]);

const ALLOWED_LOAD_REJECTION_KEYS = new Set<string>([
  "_tag",
  "faultId",
  "reason",
  "code",
]);

const validateLoadRejection = (
  raw: unknown,
  expectedFaultId: string
): Result.Result<SeekLoadRejection, string> => {
  if (!isPlainRecord(raw))
    return Result.fail(
      "load rejection must be a plain SeekLoadRejection object"
    );
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_LOAD_REJECTION_KEYS.has(k))
      return Result.fail(`unknown property ${k} on SeekLoadRejection`);
  }
  if (raw["_tag"] !== "load-rejected")
    return Result.fail('SeekLoadRejection._tag must be "load-rejected"');
  const faultId = Rec.has(raw, "faultId") ? raw["faultId"] : undefined;
  if (!isNonBlankWellFormed(faultId))
    return Result.fail(
      "SeekLoadRejection.faultId must be a non-blank well-formed string"
    );
  if (faultId !== expectedFaultId)
    return Result.fail(
      `SeekLoadRejection.faultId (${faultId}) does not match expected faultId (${expectedFaultId})`
    );
  const reason = Rec.has(raw, "reason") ? raw["reason"] : undefined;
  if (!isNonBlankWellFormed(reason))
    return Result.fail(
      "SeekLoadRejection.reason must be a non-blank well-formed string"
    );
  const code = Rec.has(raw, "code") ? raw["code"] : undefined;
  if (code !== undefined && !isNonBlankWellFormed(code))
    return Result.fail(
      "SeekLoadRejection.code must be a non-blank well-formed string"
    );
  return Result.succeed({
    _tag: "load-rejected",
    faultId,
    reason,
    ...(code === undefined ? {} : { code }),
  });
};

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
    const rawOp: unknown = rawSchedule[i];
    if (!isPlainRecord(rawOp)) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: i,
        message: "schedule entry must be a plain object",
      });
      ok = false;
      continue;
    }
    for (const k of Rec.keys(rawOp)) {
      if (!ALLOWED_SCHEDULE_KEYS.has(k)) {
        violations.push({
          code: "invalid-input",
          scheduleIndex: i,
          message: `unknown property ${k} on schedule entry`,
        });
        ok = false;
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
      ok = false;
      continue;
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
        ok = false;
        continue;
      }
    } else {
      if (faultIdRaw !== undefined && !isNonBlankWellFormed(faultIdRaw)) {
        violations.push({
          code: "invalid-input",
          scheduleIndex: i,
          fieldPath: "faultId",
          message: "failed-load faultId must be a non-blank well-formed string",
        });
        ok = false;
        continue;
      }
      if (reasonRaw !== undefined && !isNonBlankWellFormed(reasonRaw)) {
        violations.push({
          code: "invalid-input",
          scheduleIndex: i,
          fieldPath: "reason",
          message: "failed-load reason must be a non-blank well-formed string",
        });
        ok = false;
        continue;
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
      ok = false;
      continue;
    }
    if (!isSafeNat(stepsRaw)) {
      violations.push({
        code: "invalid-tick",
        scheduleIndex: i,
        fieldPath: "stepsAfterSeek",
        message: "stepsAfterSeek must be a non-negative safe integer",
      });
      ok = false;
      continue;
    }
    const endTick = targetTick + stepsRaw;
    if (!isSafeNat(endTick)) {
      violations.push({
        code: "invalid-tick",
        scheduleIndex: i,
        fieldPath: "stepsAfterSeek",
        message: "targetTick + stepsAfterSeek exceeds MAX_SAFE_INTEGER",
      });
      ok = false;
      continue;
    }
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
      ...(hasPayload ? { payload: rawOp["payload"] } : {}),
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

const validateObservation = (
  raw: unknown,
  label: string
): Result.Result<SeekObservation, string> => {
  if (!isPlainRecord(raw))
    return Result.fail(`${label} observation must be a plain object`);
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_OBS_KEYS.has(k))
      return Result.fail(`${label} observation has unknown property ${k}`);
  }
  const tick = Rec.has(raw, "tick") ? raw["tick"] : undefined;
  if (!isSafeNat(tick))
    return Result.fail(
      `${label} observation tick must be a non-negative safe integer`
    );
  if (!Rec.has(raw, "state"))
    return Result.fail(`${label} observation must include state`);
  const events = Rec.has(raw, "events") ? raw["events"] : undefined;
  if (!Arr.isArray(events))
    return Result.fail(`${label} observation events must be an array`);
  return Result.succeed({ tick, state: raw["state"], events });
};

interface ObservationMismatch {
  readonly code: SeekViolationCode;
  readonly expectedTick: number;
  readonly observedTick: number;
  readonly fieldPath: string;
  readonly expectedValue: string;
  readonly observedValue: string;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
  readonly distance?: SeamDistance;
  readonly message: string;
}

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
  if (stateDiff !== undefined) {
    return {
      code: "state-divergence",
      expectedTick,
      observedTick: observed.tick,
      fieldPath: stateDiff.path,
      expectedValue: stateDiff.leftEncoded,
      observedValue: stateDiff.rightEncoded,
      ...(stateDiff.distance === undefined
        ? {}
        : { distance: stateDiff.distance }),
      ...(stateDiff.ulpDelta !== undefined &&
      Number.isFinite(stateDiff.ulpDelta)
        ? { ulpDelta: stateDiff.ulpDelta }
        : {}),
      ...(stateDiff.absDelta !== undefined &&
      Number.isFinite(stateDiff.absDelta)
        ? { absDelta: stateDiff.absDelta }
        : {}),
      message: stateDiff.message,
    };
  }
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
  if (eventsDiff !== undefined) {
    return {
      code: "event-divergence",
      expectedTick,
      observedTick: observed.tick,
      fieldPath: eventsDiff.path,
      expectedValue: eventsDiff.leftEncoded,
      observedValue: eventsDiff.rightEncoded,
      ...(eventsDiff.distance === undefined
        ? {}
        : { distance: eventsDiff.distance }),
      ...(eventsDiff.ulpDelta !== undefined &&
      Number.isFinite(eventsDiff.ulpDelta)
        ? { ulpDelta: eventsDiff.ulpDelta }
        : {}),
      ...(eventsDiff.absDelta !== undefined &&
      Number.isFinite(eventsDiff.absDelta)
        ? { absDelta: eventsDiff.absDelta }
        : {}),
      message: eventsDiff.message,
    };
  }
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
  const created = Result.try({ try: createEngine, catch: safeErrorText });
  if (Result.isFailure(created))
    return Result.fail({
      code: "runtime-error",
      tick: 0,
      message: `createEngine threw: ${created.failure}`,
    });
  const engine = created.success;
  if (
    !isPlainRecord(engine) ||
    typeof engine.observe !== "function" ||
    typeof engine.step !== "function" ||
    typeof engine.seek !== "function"
  )
    return Result.fail({
      code: "invalid-input",
      tick: 0,
      message: "engine must implement observe(), step(), and seek(targetTick)",
    });

  const trace: Array<SeekObservation> = [];
  const initRaw = Result.try({
    try: () => engine.observe(),
    catch: safeErrorText,
  });
  if (Result.isFailure(initRaw))
    return Result.fail({
      code: "runtime-error",
      tick: 0,
      message: `observe() threw at tick 0: ${initRaw.failure}`,
    });
  const initObs = validateObservation(initRaw.success, "reference[0]");
  if (Result.isFailure(initObs))
    return Result.fail({
      code: "invalid-observation",
      tick: 0,
      message: initObs.failure,
    });
  if (initObs.success.tick !== 0)
    return Result.fail({
      code: "tick-mismatch",
      tick: 0,
      message: `fresh engine observe() returned tick ${String(initObs.success.tick)} instead of 0`,
    });
  const cloneObs = (obs: SeekObservation): SeekObservation => ({
    tick: obs.tick,
    state: cloneSeamValue(obs.state),
    events: Arr.map(obs.events, (e) => cloneSeamValue(e)),
  });
  trace.push(cloneObs(initObs.success));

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
    const obs = validateObservation(stepRaw.success, `reference[${String(t)}]`);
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

interface ScheduleExecutionFailure {
  readonly code: SeekViolationCode;
  readonly phase: SeekFailurePhase;
  readonly scheduleIndex: number;
  readonly stepOffset: number;
  readonly expectedTick: number;
  readonly observedTick: number;
  readonly fieldPath: string;
  readonly expectedValue: string;
  readonly observedValue: string;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
  readonly distance?: SeamDistance;
  readonly message: string;
}

const makeSeekWitness = (args: {
  readonly target: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly phase: SeekFailurePhase;
  readonly scheduleIndex: number;
  readonly stepOffset: number;
  readonly expectedTick: number;
  readonly observedTick: number;
  readonly fieldPath: string;
  readonly expectedValue: string;
  readonly observedValue: string;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
  readonly distance?: SeamDistance;
  readonly minimalFailingSchedule: ReadonlyArray<SeekScheduleStep>;
  readonly message: string;
}): SeekFailureWitness => {
  const { entity, field } = extractEntityAndField(args.fieldPath);
  return {
    target: args.target,
    tick: args.expectedTick,
    entity,
    field,
    expected: args.expectedValue,
    actual: args.observedValue,
    seed: args.seed,
    caseId: args.caseId,
    ...(args.distance === undefined ? {} : { distance: args.distance }),
    phase: args.phase,
    scheduleIndex: args.scheduleIndex,
    stepOffset: args.stepOffset,
    expectedTick: args.expectedTick,
    observedTick: args.observedTick,
    fieldPath: args.fieldPath,
    expectedValue: args.expectedValue,
    observedValue: args.observedValue,
    ...(args.ulpDelta !== undefined && Number.isFinite(args.ulpDelta)
      ? { ulpDelta: args.ulpDelta }
      : {}),
    ...(args.absDelta !== undefined && Number.isFinite(args.absDelta)
      ? { absDelta: args.absDelta }
      : {}),
    minimalFailingSchedule: [...args.minimalFailingSchedule],
    message: args.message,
  };
};

const withSteps = (
  op: SeekScheduleStep,
  stepsAfterSeek: number
): SeekScheduleStep => ({
  ...op,
  stepsAfterSeek,
});

const executeSchedule = (
  createEngine: () => SeekableEngine,
  schedule: ReadonlyArray<SeekScheduleStep>,
  referenceTrace: ReadonlyArray<SeekObservation>,
  policy: SeamFloatPolicy
):
  | { readonly ok: true; readonly stepsChecked: number }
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
  const initObs = validateObservation(initRaw.success, "sut[0]");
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

  let stepsChecked = 0;
  let sawFailedLoad = false;
  for (let i = 0; i < schedule.length; i += 1) {
    const op = schedule[i];
    if (op === undefined) continue;
    if (op.kind === "failed-load") {
      sawFailedLoad = true;
      const faultId = op.faultId ?? "failed-load";
      if (typeof engine.attemptFailedLoad !== "function") {
        return {
          ok: false,
          failure: {
            code: "failed-load-not-rejected",
            phase: "failed-load",
            scheduleIndex: i,
            stepOffset: 0,
            expectedTick: op.targetTick,
            observedTick: op.targetTick,
            fieldPath: "attemptFailedLoad",
            expectedValue: '["load-rejected"]',
            observedValue: '["missing-handler"]',
            message: `schedule contains failed-load step (${faultId}) but engine lacks attemptFailedLoad()`,
          },
        };
      }
      const attempt = Result.try({
        try: () => engine.attemptFailedLoad?.(faultId, op.payload),
        catch: safeErrorText,
      });
      if (Result.isFailure(attempt)) {
        return {
          ok: false,
          failure: {
            code: "runtime-error",
            phase: "failed-load",
            scheduleIndex: i,
            stepOffset: 0,
            expectedTick: op.targetTick,
            observedTick: op.targetTick,
            fieldPath: "attemptFailedLoad",
            expectedValue: '["load-rejected"]',
            observedValue: encodeSeamValue(attempt.failure),
            message: `attemptFailedLoad(${faultId}) threw unexpected exception instead of returning typed load rejection: ${attempt.failure}`,
          },
        };
      }
      const rawReturn: unknown = attempt.success;
      const rejected =
        Result.isResult(rawReturn) && Result.isFailure(rawReturn);
      if (!rejected) {
        return {
          ok: false,
          failure: {
            code: "failed-load-not-rejected",
            phase: "failed-load",
            scheduleIndex: i,
            stepOffset: 0,
            expectedTick: op.targetTick,
            observedTick: op.targetTick,
            fieldPath: "attemptFailedLoad",
            expectedValue: '["load-rejected"]',
            observedValue: '["accepted"]',
            message: `failed-load step (${faultId}) was not rejected by engine`,
          },
        };
      }
      const validatedRejection = validateLoadRejection(
        rawReturn.failure,
        faultId
      );
      if (Result.isFailure(validatedRejection)) {
        return {
          ok: false,
          failure: {
            code: "failed-load-not-rejected",
            phase: "failed-load",
            scheduleIndex: i,
            stepOffset: 0,
            expectedTick: op.targetTick,
            observedTick: op.targetTick,
            fieldPath: "attemptFailedLoad",
            expectedValue: '["load-rejected"]',
            observedValue: encodeSeamValue(rawReturn.failure),
            message: `failed-load step (${faultId}) returned invalid load rejection: ${validatedRejection.failure}`,
          },
        };
      }
    }
    const seekRaw = Result.try({
      try: () => engine.seek(op.targetTick),
      catch: safeErrorText,
    });
    if (Result.isFailure(seekRaw)) {
      return {
        ok: false,
        failure: {
          code: "runtime-error",
          phase: sawFailedLoad ? "post-failed-load" : "seek",
          scheduleIndex: i,
          stepOffset: 0,
          expectedTick: op.targetTick,
          observedTick: op.targetTick,
          fieldPath: "seek",
          expectedValue: '["ok"]',
          observedValue: encodeSeamValue(seekRaw.failure),
          message: `seek(${String(op.targetTick)}) threw: ${seekRaw.failure}`,
        },
      };
    }
    const seekObs = validateObservation(seekRaw.success, `seek[${String(i)}]`);
    if (Result.isFailure(seekObs)) {
      return {
        ok: false,
        failure: {
          code: "invalid-observation",
          phase: sawFailedLoad ? "post-failed-load" : "seek",
          scheduleIndex: i,
          stepOffset: 0,
          expectedTick: op.targetTick,
          observedTick: op.targetTick,
          fieldPath: "seek",
          expectedValue: '["valid-observation"]',
          observedValue: encodeSeamValue(seekRaw.success),
          message: seekObs.failure,
        },
      };
    }
    const refAtTarget = referenceTrace[op.targetTick];
    if (refAtTarget !== undefined) {
      const seekPolicy = sawFailedLoad ? EXACT_SEAM_FLOAT_POLICY : policy;
      const diff = compareObservations(
        refAtTarget,
        seekObs.success,
        op.targetTick,
        seekPolicy
      );
      if (diff !== undefined) {
        return {
          ok: false,
          failure: {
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
          },
        };
      }
    }
    stepsChecked += 1;

    for (let k = 1; k <= op.stepsAfterSeek; k += 1) {
      const expectedTick = op.targetTick + k;
      const stepRaw = Result.try({
        try: () => engine.step(),
        catch: safeErrorText,
      });
      if (Result.isFailure(stepRaw)) {
        return {
          ok: false,
          failure: {
            code: "runtime-error",
            phase: sawFailedLoad ? "post-failed-load" : "post-step",
            scheduleIndex: i,
            stepOffset: k,
            expectedTick,
            observedTick: expectedTick,
            fieldPath: "step",
            expectedValue: '["ok"]',
            observedValue: encodeSeamValue(stepRaw.failure),
            message: `step() threw after seek(${String(op.targetTick)}) at offset ${String(k)}: ${stepRaw.failure}`,
          },
        };
      }
      const stepObs = validateObservation(
        stepRaw.success,
        `seek[${String(i)}]+${String(k)}`
      );
      if (Result.isFailure(stepObs)) {
        return {
          ok: false,
          failure: {
            code: "invalid-observation",
            phase: sawFailedLoad ? "post-failed-load" : "post-step",
            scheduleIndex: i,
            stepOffset: k,
            expectedTick,
            observedTick: expectedTick,
            fieldPath: "step",
            expectedValue: '["valid-observation"]',
            observedValue: encodeSeamValue(stepRaw.success),
            message: stepObs.failure,
          },
        };
      }
      const refAtStep = referenceTrace[expectedTick];
      if (refAtStep !== undefined) {
        const stepPolicy = sawFailedLoad ? EXACT_SEAM_FLOAT_POLICY : policy;
        const diff = compareObservations(
          refAtStep,
          stepObs.success,
          expectedTick,
          stepPolicy
        );
        if (diff !== undefined) {
          return {
            ok: false,
            failure: {
              code: sawFailedLoad
                ? "post-failed-load-contamination"
                : diff.code,
              phase: sawFailedLoad ? "post-failed-load" : "post-step",
              scheduleIndex: i,
              stepOffset: k,
              expectedTick: diff.expectedTick,
              observedTick: diff.observedTick,
              fieldPath: diff.fieldPath,
              expectedValue: diff.expectedValue,
              observedValue: diff.observedValue,
              ...(diff.distance === undefined
                ? {}
                : { distance: diff.distance }),
              ...(diff.ulpDelta === undefined
                ? {}
                : { ulpDelta: diff.ulpDelta }),
              ...(diff.absDelta === undefined
                ? {}
                : { absDelta: diff.absDelta }),
              message: diff.message,
            },
          };
        }
      }
      stepsChecked += 1;
    }
  }
  return { ok: true, stepsChecked };
};

const shrinkFailingSchedule = (
  createEngine: () => SeekableEngine,
  schedule: ReadonlyArray<SeekScheduleStep>,
  initialFailure: ScheduleExecutionFailure,
  referenceTrace: ReadonlyArray<SeekObservation>,
  policy: SeamFloatPolicy
): {
  readonly minimalSchedule: ReadonlyArray<SeekScheduleStep>;
  readonly failure: ScheduleExecutionFailure;
} => {
  const failingOp = schedule[initialFailure.scheduleIndex];
  if (failingOp === undefined) {
    return { minimalSchedule: schedule, failure: initialFailure };
  }
  let best: Array<SeekScheduleStep> = [
    ...schedule.slice(0, initialFailure.scheduleIndex),
    withSteps(failingOp, initialFailure.stepOffset),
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
      j === i ? withSteps(item, 0) : item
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
        j === i ? withSteps(item, mid) : item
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

export const verifySeekEquivalence = (
  input: VerifySeekEquivalenceInput
): SeekEquivalenceVerdict => {
  if (!isPlainRecord(input))
    return refuseInput(
      "<input>",
      "seek equivalence input must be a plain object"
    );
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  if (!isNonBlankWellFormed(input.seamId))
    return refuseInput(seamId, "seamId must be a non-blank well-formed string");
  if (input.target !== undefined && !isNonBlankWellFormed(input.target))
    return refuseInput(seamId, "target must be a non-blank well-formed string");
  if (input.seed !== undefined && !isSafeSeed(input.seed))
    return refuseInput(
      seamId,
      "seed must be a safe integer (not -0) or non-blank string"
    );
  if (input.caseId !== undefined && !isNonBlankWellFormed(input.caseId))
    return refuseInput(seamId, "caseId must be a non-blank well-formed string");
  const target = isNonBlankWellFormed(input.target) ? input.target : seamId;
  const seed: SeamSeed = isSafeSeed(input.seed) ? input.seed : 0;
  const caseId = isNonBlankWellFormed(input.caseId) ? input.caseId : seamId;
  if (typeof input.createEngine !== "function")
    return refuseInput(seamId, "createEngine must be a function");
  if (input.maxTick !== undefined && !isSafeNat(input.maxTick))
    return refuseInput(
      seamId,
      "maxTick must be a non-negative safe integer",
      "invalid-tick"
    );
  const tolRes = validateSeamFloatPolicy(input.tolerance);
  if (Result.isFailure(tolRes)) return refuseInput(seamId, tolRes.failure);
  const policy = tolRes.success;
  if (
    input.requireDeterminismCheck !== undefined &&
    typeof input.requireDeterminismCheck !== "boolean"
  )
    return refuseInput(seamId, "requireDeterminismCheck must be a boolean");
  if (
    input.shrinkWitness !== undefined &&
    typeof input.shrinkWitness !== "boolean"
  )
    return refuseInput(seamId, "shrinkWitness must be a boolean");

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
    const refPass2 = runFromZero(input.createEngine, horizon);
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
      ? shrinkFailingSchedule(
          input.createEngine,
          schedule,
          runResult.failure,
          referenceTrace,
          policy
        )
      : {
          minimalSchedule: schedule.slice(
            0,
            runResult.failure.scheduleIndex + 1
          ),
          failure: runResult.failure,
        };
  const f = shrunk.failure;
  return buildVerdict({
    seamId,
    horizon,
    operationsChecked: runResult.failure.scheduleIndex + 1,
    stepsChecked: runResult.failure.stepOffset,
    directions,
    failureWitness: makeSeekWitness({
      target,
      seed,
      caseId,
      phase: f.phase,
      scheduleIndex: f.scheduleIndex,
      stepOffset: f.stepOffset,
      expectedTick: f.expectedTick,
      observedTick: f.observedTick,
      fieldPath: f.fieldPath,
      expectedValue: f.expectedValue,
      observedValue: f.observedValue,
      ...(f.distance === undefined ? {} : { distance: f.distance }),
      ...(f.ulpDelta === undefined ? {} : { ulpDelta: f.ulpDelta }),
      ...(f.absDelta === undefined ? {} : { absDelta: f.absDelta }),
      minimalFailingSchedule: [...shrunk.minimalSchedule],
      message: f.message,
    }),
    violations: [
      {
        code: f.code,
        scheduleIndex: f.scheduleIndex,
        tick: f.expectedTick,
        fieldPath: f.fieldPath,
        message: f.message,
      },
    ],
  });
};

export const evaluateSeekEquivalence = (
  raw: unknown
): SeekEquivalenceVerdict => {
  if (!isPlainRecord(raw))
    return refuseInput(
      "<input>",
      "seek equivalence trace input must be a plain object"
    );
  const seamIdRaw = Rec.has(raw, "seamId") ? raw["seamId"] : undefined;
  const seamId = isNonBlankWellFormed(seamIdRaw) ? seamIdRaw : "<input>";
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_TRACE_INPUT_KEYS.has(k))
      return refuseInput(seamId, `unknown property ${k} on seek trace input`);
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== SEEK_EQUIVALENCE_SCHEMA_VERSION
  )
    return refuseInput(
      seamId,
      `schemaVersion must equal ${SEEK_EQUIVALENCE_SCHEMA_VERSION}`
    );
  if (!isNonBlankWellFormed(seamIdRaw))
    return refuseInput(seamId, "seamId must be a non-blank well-formed string");
  const targetRaw = Rec.has(raw, "target") ? raw["target"] : undefined;
  if (targetRaw !== undefined && !isNonBlankWellFormed(targetRaw))
    return refuseInput(seamId, "target must be a non-blank well-formed string");
  const seedRaw = Rec.has(raw, "seed") ? raw["seed"] : undefined;
  if (seedRaw !== undefined && !isSafeSeed(seedRaw))
    return refuseInput(
      seamId,
      "seed must be a safe integer (not -0) or non-blank string"
    );
  const caseIdRaw = Rec.has(raw, "caseId") ? raw["caseId"] : undefined;
  if (caseIdRaw !== undefined && !isNonBlankWellFormed(caseIdRaw))
    return refuseInput(seamId, "caseId must be a non-blank well-formed string");
  const target = isNonBlankWellFormed(targetRaw) ? targetRaw : seamId;
  const seed: SeamSeed = isSafeSeed(seedRaw) ? seedRaw : 0;
  const caseId = isNonBlankWellFormed(caseIdRaw) ? caseIdRaw : seamId;
  const maxTickRaw = Rec.has(raw, "maxTick") ? raw["maxTick"] : undefined;
  if (maxTickRaw !== undefined && !isSafeNat(maxTickRaw))
    return refuseInput(
      seamId,
      "maxTick must be a non-negative safe integer",
      "invalid-tick"
    );
  const tolRes = validateSeamFloatPolicy(
    Rec.has(raw, "tolerance") ? raw["tolerance"] : undefined
  );
  if (Result.isFailure(tolRes)) return refuseInput(seamId, tolRes.failure);
  const policy = tolRes.success;

  const violations: Array<SeekEquivalenceFinding> = [];
  const validatedSchedule = validateSchedule(
    Rec.has(raw, "schedule") ? raw["schedule"] : undefined,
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

  const rawRef = Rec.has(raw, "referenceTrace")
    ? raw["referenceTrace"]
    : undefined;
  if (!Arr.isArray(rawRef) || rawRef.length <= horizon) {
    return buildVerdict({
      seamId,
      horizon,
      operationsChecked: 0,
      stepsChecked: 0,
      directions,
      failureWitness: null,
      violations: [
        {
          code: "tick-out-of-range",
          message: `referenceTrace must cover ticks 0..${String(horizon)}`,
        },
      ],
    });
  }

  const refTrace: Array<SeekObservation> = [];
  for (let t = 0; t < rawRef.length; t += 1) {
    const obsRes = validateObservation(
      rawRef[t],
      `referenceTrace[${String(t)}]`
    );
    if (Result.isFailure(obsRes)) {
      return buildVerdict({
        seamId,
        horizon,
        operationsChecked: 0,
        stepsChecked: 0,
        directions,
        failureWitness: null,
        violations: [
          { code: "invalid-observation", tick: t, message: obsRes.failure },
        ],
      });
    }
    if (obsRes.success.tick !== t) {
      return buildVerdict({
        seamId,
        horizon,
        operationsChecked: 0,
        stepsChecked: 0,
        directions,
        failureWitness: null,
        violations: [
          {
            code: "tick-mismatch",
            tick: t,
            fieldPath: "tick",
            message: `referenceTrace[${String(t)}] has tick ${String(obsRes.success.tick)}`,
          },
        ],
      });
    }
    refTrace.push(obsRes.success);
  }

  const rawReplay = Rec.has(raw, "referenceReplayTrace")
    ? raw["referenceReplayTrace"]
    : undefined;
  if (rawReplay !== undefined) {
    if (!Arr.isArray(rawReplay) || rawReplay.length <= horizon) {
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
            message: `referenceReplayTrace must cover ticks 0..${String(horizon)}`,
          },
        ],
      });
    }
    for (let t = 0; t <= horizon; t += 1) {
      const obsRes = validateObservation(
        rawReplay[t],
        `referenceReplayTrace[${String(t)}]`
      );
      if (Result.isFailure(obsRes)) {
        return buildVerdict({
          seamId,
          horizon,
          operationsChecked: 0,
          stepsChecked: t,
          directions,
          failureWitness: null,
          violations: [
            { code: "invalid-observation", tick: t, message: obsRes.failure },
          ],
        });
      }
      const refObs = refTrace[t];
      if (refObs === undefined) continue;
      const diff = compareObservations(refObs, obsRes.success, t, policy);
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
  }

  const rawSeekRuns = Rec.has(raw, "seekRuns") ? raw["seekRuns"] : undefined;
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

  const runsByIndex = new Map<
    number,
    {
      readonly targetTick: number;
      readonly faultRejected?: boolean;
      readonly faultRejection?: unknown;
      readonly hasFaultRejection: boolean;
      readonly observations: ReadonlyArray<SeekObservation>;
    }
  >();
  for (let i = 0; i < rawSeekRuns.length; i += 1) {
    const rawRun: unknown = rawSeekRuns[i];
    if (!isPlainRecord(rawRun)) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: i,
        message: "seekRun entry must be a plain object",
      });
      continue;
    }
    for (const k of Rec.keys(rawRun)) {
      if (!ALLOWED_SEEK_RUN_KEYS.has(k)) {
        violations.push({
          code: "invalid-input",
          scheduleIndex: i,
          message: `unknown property ${k} on seekRun`,
        });
      }
    }
    const schedIdx = Rec.has(rawRun, "scheduleIndex")
      ? rawRun["scheduleIndex"]
      : undefined;
    const targetTick = Rec.has(rawRun, "targetTick")
      ? rawRun["targetTick"]
      : undefined;
    const faultRejectedRaw = Rec.has(rawRun, "faultRejected")
      ? rawRun["faultRejected"]
      : undefined;
    const hasFaultRejection =
      Rec.has(rawRun, "faultRejection") &&
      rawRun["faultRejection"] !== undefined;
    const faultRejectionRaw = hasFaultRejection
      ? rawRun["faultRejection"]
      : undefined;
    const rawObsList = Rec.has(rawRun, "observations")
      ? rawRun["observations"]
      : undefined;
    if (!isSafeNat(schedIdx) || schedIdx >= schedule.length) {
      violations.push({
        code: "invalid-input",
        message: "seekRun scheduleIndex is out of schedule range",
      });
      continue;
    }
    if (runsByIndex.has(schedIdx)) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: schedIdx,
        message: `duplicate seekRun for scheduleIndex ${String(schedIdx)}`,
      });
      continue;
    }
    if (!isSafeNat(targetTick)) {
      violations.push({
        code: "invalid-tick",
        scheduleIndex: schedIdx,
        message: "seekRun targetTick must be a non-negative safe integer",
      });
      continue;
    }
    if (
      faultRejectedRaw !== undefined &&
      typeof faultRejectedRaw !== "boolean"
    ) {
      violations.push({
        code: "invalid-input",
        scheduleIndex: schedIdx,
        message: "seekRun faultRejected must be a boolean",
      });
      continue;
    }
    if (!Arr.isArray(rawObsList)) {
      violations.push({
        code: "invalid-observation",
        scheduleIndex: schedIdx,
        message: "seekRun observations must be an array",
      });
      continue;
    }
    const obsList: Array<SeekObservation> = [];
    let validObs = true;
    for (let k = 0; k < rawObsList.length; k += 1) {
      const obsRes = validateObservation(
        rawObsList[k],
        `seekRuns[${String(schedIdx)}].observations[${String(k)}]`
      );
      if (Result.isFailure(obsRes)) {
        violations.push({
          code: "invalid-observation",
          scheduleIndex: schedIdx,
          message: obsRes.failure,
        });
        validObs = false;
        break;
      }
      obsList.push(obsRes.success);
    }
    if (validObs) {
      runsByIndex.set(schedIdx, {
        targetTick,
        ...(faultRejectedRaw === undefined
          ? {}
          : { faultRejected: faultRejectedRaw }),
        hasFaultRejection,
        ...(hasFaultRejection ? { faultRejection: faultRejectionRaw } : {}),
        observations: obsList,
      });
    }
  }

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
      const message = `failed-load step (${faultId}) must report faultRejected: true`;
      violations.push({
        code: "failed-load-not-rejected",
        scheduleIndex: i,
        tick: op.targetTick,
        fieldPath: "faultRejected",
        message,
      });
      failureWitness ??= makeSeekWitness({
        target,
        seed,
        caseId,
        phase: "failed-load",
        scheduleIndex: i,
        stepOffset: 0,
        expectedTick: op.targetTick,
        observedTick: op.targetTick,
        fieldPath: "faultRejected",
        expectedValue: '["b",true]',
        observedValue: encodeSeamValue(run.faultRejected),
        minimalFailingSchedule: [...schedule.slice(0, i), withSteps(op, 0)],
        message,
      });
      continue;
    }
    if (isFailedLoad) {
      const faultId = op.faultId ?? "failed-load";
      const rejRes = validateLoadRejection(run.faultRejection, faultId);
      if (Result.isFailure(rejRes)) {
        const message = `failed-load step (${faultId}) requires valid attributed faultRejection: ${rejRes.failure}`;
        violations.push({
          code: "failed-load-not-rejected",
          scheduleIndex: i,
          tick: op.targetTick,
          fieldPath: "faultRejection",
          message,
        });
        failureWitness ??= makeSeekWitness({
          target,
          seed,
          caseId,
          phase: "failed-load",
          scheduleIndex: i,
          stepOffset: 0,
          expectedTick: op.targetTick,
          observedTick: op.targetTick,
          fieldPath: "faultRejection",
          expectedValue: '["load-rejected"]',
          observedValue: encodeSeamValue(run.faultRejection),
          minimalFailingSchedule: [...schedule.slice(0, i), withSteps(op, 0)],
          message,
        });
        continue;
      }
    }
    if (run.targetTick !== op.targetTick) {
      violations.push({
        code: "tick-mismatch",
        scheduleIndex: i,
        tick: op.targetTick,
        fieldPath: "targetTick",
        message: `seekRun targetTick ${String(run.targetTick)} does not match schedule targetTick ${String(op.targetTick)}`,
      });
      continue;
    }
    const expectedLen = op.stepsAfterSeek + 1;
    if (run.observations.length !== expectedLen) {
      violations.push({
        code: "invalid-observation",
        scheduleIndex: i,
        tick: op.targetTick,
        message: `seekRun observations length ${String(run.observations.length)} does not match expected ${String(expectedLen)}`,
      });
      continue;
    }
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
        const code: SeekViolationCode = sawFailedLoad
          ? "post-failed-load-contamination"
          : diff.code;
        let phase: SeekFailurePhase = k === 0 ? "seek" : "post-step";
        if (sawFailedLoad) phase = "post-failed-load";
        violations.push({
          code,
          scheduleIndex: i,
          tick: expectedTick,
          fieldPath: diff.fieldPath,
          message: diff.message,
        });
        failureWitness ??= makeSeekWitness({
          target,
          seed,
          caseId,
          phase,
          scheduleIndex: i,
          stepOffset: k,
          expectedTick,
          observedTick: diff.observedTick,
          fieldPath: diff.fieldPath,
          expectedValue: diff.expectedValue,
          observedValue: diff.observedValue,
          ...(diff.distance === undefined ? {} : { distance: diff.distance }),
          ...(diff.ulpDelta === undefined ? {} : { ulpDelta: diff.ulpDelta }),
          ...(diff.absDelta === undefined ? {} : { absDelta: diff.absDelta }),
          minimalFailingSchedule: [...schedule.slice(0, i), withSteps(op, k)],
          message: diff.message,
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
    return refuseInput("<input>", parsed.failure.message);
  return evaluateSeekEquivalence(reviveTraceJson(parsed.success));
};
