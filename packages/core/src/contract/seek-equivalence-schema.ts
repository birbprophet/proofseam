import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  digestSeamValue,
  encodeSeamValue,
  extractEntityAndField,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  NonBlankWellFormedString as NB,
  safeErrorText,
  SeamDistance,
  SeamFloatPolicy,
  SeamSeed,
} from "./seam-value.ts";
import { kit, Nat, Sha256Digest as H } from "./text.ts";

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

export interface ObservationMismatch {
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

export interface ScheduleExecutionFailure {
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

export const EMPTY_DIRECTIONS: SeekDirectionSummary = {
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

export const buildVerdict = (input: {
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

const ALLOWED_OBS_KEYS = new Set<string>(["tick", "state", "events"]);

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

export const makeSeekWitness = (args: {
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

const initRefEngine = (
  createEngine: () => SeekableEngine
): Result.Result<
  { readonly engine: SeekableEngine; readonly initObs: SeekObservation },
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
  return Result.succeed({ engine, initObs: initObs.success });
};

const execFail = (
  failure: ScheduleExecutionFailure
): { readonly ok: false; readonly failure: ScheduleExecutionFailure } => ({
  ok: false,
  failure,
});

const execCallFail = (args: {
  readonly code: SeekViolationCode;
  readonly phase: SeekFailurePhase;
  readonly scheduleIndex: number;
  readonly stepOffset: number;
  readonly tick: number;
  readonly fieldPath: string;
  readonly expectedValue: string;
  readonly observedValue: string;
  readonly message: string;
}): { readonly ok: false; readonly failure: ScheduleExecutionFailure } => ({
  ok: false,
  failure: {
    code: args.code,
    phase: args.phase,
    scheduleIndex: args.scheduleIndex,
    stepOffset: args.stepOffset,
    expectedTick: args.tick,
    observedTick: args.tick,
    fieldPath: args.fieldPath,
    expectedValue: args.expectedValue,
    observedValue: args.observedValue,
    message: args.message,
  },
});

const execDiffFail = (
  diff: ObservationMismatch,
  code: SeekViolationCode,
  phase: SeekFailurePhase,
  scheduleIndex: number,
  stepOffset: number
): { readonly ok: false; readonly failure: ScheduleExecutionFailure } => ({
  ok: false,
  failure: {
    code,
    phase,
    scheduleIndex,
    stepOffset,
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
});

const trySeekOrStep = (args: {
  readonly call: () => SeekObservation;
  readonly label: string;
  readonly fieldPath: "seek" | "step";
  readonly errPrefix: string;
  readonly sawFailedLoad: boolean;
  readonly basePhase: "seek" | "post-step";
  readonly scheduleIndex: number;
  readonly stepOffset: number;
  readonly tick: number;
}):
  | { readonly ok: true; readonly obs: SeekObservation }
  | { readonly ok: false; readonly failure: ScheduleExecutionFailure } => {
  const phase: SeekFailurePhase = args.sawFailedLoad
    ? "post-failed-load"
    : args.basePhase;
  const raw = Result.try({ try: args.call, catch: safeErrorText });
  if (Result.isFailure(raw))
    return execCallFail({
      code: "runtime-error",
      phase,
      scheduleIndex: args.scheduleIndex,
      stepOffset: args.stepOffset,
      tick: args.tick,
      fieldPath: args.fieldPath,
      expectedValue: '["ok"]',
      observedValue: encodeSeamValue(raw.failure),
      message: `${args.errPrefix}: ${raw.failure}`,
    });
  const obs = validateObservation(raw.success, args.label);
  if (Result.isFailure(obs))
    return execCallFail({
      code: "invalid-observation",
      phase,
      scheduleIndex: args.scheduleIndex,
      stepOffset: args.stepOffset,
      tick: args.tick,
      fieldPath: args.fieldPath,
      expectedValue: '["valid-observation"]',
      observedValue: encodeSeamValue(raw.success),
      message: obs.failure,
    });
  return { ok: true, obs: obs.success };
};

export const seekSchemaOps = {
  refuseInput,
  validateLoadRejection,
  validateObservation,
  withSteps,
  initRefEngine,
  execFail,
  execCallFail,
  execDiffFail,
  trySeekOrStep,
};
