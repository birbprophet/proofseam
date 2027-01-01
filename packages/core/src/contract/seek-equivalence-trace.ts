import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  type SeamFloatPolicy,
  type SeamSeed,
  validateSeamFloatPolicy,
} from "./seam-value.ts";
import {
  buildVerdict,
  makeSeekWitness,
  type ObservationMismatch,
  type ScheduleExecutionFailure,
  SEEK_EQUIVALENCE_SCHEMA_VERSION,
  type SeekDirectionSummary,
  type SeekEquivalenceFinding,
  type SeekEquivalenceVerdict,
  type SeekFailurePhase,
  type SeekFailureWitness,
  type SeekObservation,
  type SeekScheduleStep,
  type SeekViolationCode,
  seekSchemaOps as sOps,
} from "./seek-equivalence-schema.ts";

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

interface ParsedSeekRun {
  readonly targetTick: number;
  readonly faultRejected?: boolean;
  readonly faultRejection?: unknown;
  readonly hasFaultRejection: boolean;
  readonly observations: ReadonlyArray<SeekObservation>;
}

const validateTraceHeader = (
  raw: unknown
):
  | { readonly ok: false; readonly verdict: SeekEquivalenceVerdict }
  | {
      readonly ok: true;
      readonly record: Record<string, unknown>;
      readonly seamId: string;
      readonly target: string;
      readonly seed: SeamSeed;
      readonly caseId: string;
      readonly maxTickRaw: number | undefined;
      readonly policy: SeamFloatPolicy;
    } => {
  if (!isPlainRecord(raw))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        "<input>",
        "seek equivalence trace input must be a plain object"
      ),
    };
  const seamIdRaw = Rec.has(raw, "seamId") ? raw["seamId"] : undefined;
  const seamId = isNonBlankWellFormed(seamIdRaw) ? seamIdRaw : "<input>";
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_TRACE_INPUT_KEYS.has(k))
      return {
        ok: false,
        verdict: sOps.refuseInput(
          seamId,
          `unknown property ${k} on seek trace input`
        ),
      };
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== SEEK_EQUIVALENCE_SCHEMA_VERSION
  )
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        `schemaVersion must equal ${SEEK_EQUIVALENCE_SCHEMA_VERSION}`
      ),
    };
  if (!isNonBlankWellFormed(seamIdRaw))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "seamId must be a non-blank well-formed string"
      ),
    };
  const targetRaw = Rec.has(raw, "target") ? raw["target"] : undefined;
  if (targetRaw !== undefined && !isNonBlankWellFormed(targetRaw))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "target must be a non-blank well-formed string"
      ),
    };
  const seedRaw = Rec.has(raw, "seed") ? raw["seed"] : undefined;
  if (seedRaw !== undefined && !isSafeSeed(seedRaw))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "seed must be a safe integer (not -0) or non-blank string"
      ),
    };
  const caseIdRaw = Rec.has(raw, "caseId") ? raw["caseId"] : undefined;
  if (caseIdRaw !== undefined && !isNonBlankWellFormed(caseIdRaw))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "caseId must be a non-blank well-formed string"
      ),
    };
  const target = isNonBlankWellFormed(targetRaw) ? targetRaw : seamId;
  const seed: SeamSeed = isSafeSeed(seedRaw) ? seedRaw : 0;
  const caseId = isNonBlankWellFormed(caseIdRaw) ? caseIdRaw : seamId;
  const maxTickRaw = Rec.has(raw, "maxTick") ? raw["maxTick"] : undefined;
  if (maxTickRaw !== undefined && !isSafeNat(maxTickRaw))
    return {
      ok: false,
      verdict: sOps.refuseInput(
        seamId,
        "maxTick must be a non-negative safe integer",
        "invalid-tick"
      ),
    };
  const tolRes = validateSeamFloatPolicy(
    Rec.has(raw, "tolerance") ? raw["tolerance"] : undefined
  );
  if (Result.isFailure(tolRes))
    return { ok: false, verdict: sOps.refuseInput(seamId, tolRes.failure) };
  return {
    ok: true,
    record: raw,
    seamId,
    target,
    seed,
    caseId,
    maxTickRaw,
    policy: tolRes.success,
  };
};

const parseReferenceTraces = (args: {
  readonly record: Record<string, unknown>;
  readonly seamId: string;
  readonly target: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly horizon: number;
  readonly directions: SeekDirectionSummary;
  readonly policy: SeamFloatPolicy;
  readonly compareObservations: (
    expected: SeekObservation,
    observed: SeekObservation,
    expectedTick: number,
    policy: SeamFloatPolicy
  ) => ObservationMismatch | undefined;
}):
  | { readonly ok: false; readonly verdict: SeekEquivalenceVerdict }
  | {
      readonly ok: true;
      readonly refTrace: ReadonlyArray<SeekObservation>;
    } => {
  const {
    record,
    seamId,
    target,
    seed,
    caseId,
    horizon,
    directions,
    policy,
    compareObservations,
  } = args;
  const rawRef = Rec.has(record, "referenceTrace")
    ? record["referenceTrace"]
    : undefined;
  if (!Arr.isArray(rawRef) || rawRef.length <= horizon) {
    return {
      ok: false,
      verdict: buildVerdict({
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
      }),
    };
  }

  const refTrace: Array<SeekObservation> = [];
  for (let t = 0; t < rawRef.length; t += 1) {
    const obsRes = sOps.validateObservation(
      rawRef[t],
      `referenceTrace[${String(t)}]`
    );
    if (Result.isFailure(obsRes)) {
      return {
        ok: false,
        verdict: buildVerdict({
          seamId,
          horizon,
          operationsChecked: 0,
          stepsChecked: 0,
          directions,
          failureWitness: null,
          violations: [
            { code: "invalid-observation", tick: t, message: obsRes.failure },
          ],
        }),
      };
    }
    if (obsRes.success.tick !== t) {
      return {
        ok: false,
        verdict: buildVerdict({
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
        }),
      };
    }
    refTrace.push(obsRes.success);
  }

  const rawReplay = Rec.has(record, "referenceReplayTrace")
    ? record["referenceReplayTrace"]
    : undefined;
  if (rawReplay !== undefined) {
    if (!Arr.isArray(rawReplay) || rawReplay.length <= horizon) {
      return {
        ok: false,
        verdict: buildVerdict({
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
        }),
      };
    }
    for (let t = 0; t <= horizon; t += 1) {
      const obsRes = sOps.validateObservation(
        rawReplay[t],
        `referenceReplayTrace[${String(t)}]`
      );
      if (Result.isFailure(obsRes)) {
        return {
          ok: false,
          verdict: buildVerdict({
            seamId,
            horizon,
            operationsChecked: 0,
            stepsChecked: t,
            directions,
            failureWitness: null,
            violations: [
              { code: "invalid-observation", tick: t, message: obsRes.failure },
            ],
          }),
        };
      }
      const refObs = refTrace[t];
      if (refObs === undefined) continue;
      const diff = compareObservations(refObs, obsRes.success, t, policy);
      if (diff !== undefined) {
        const message = `non-deterministic replay at tick ${String(t)}: ${diff.message}`;
        return {
          ok: false,
          verdict: buildVerdict({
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
              ...(diff.distance === undefined
                ? {}
                : { distance: diff.distance }),
              ...(diff.ulpDelta === undefined
                ? {}
                : { ulpDelta: diff.ulpDelta }),
              ...(diff.absDelta === undefined
                ? {}
                : { absDelta: diff.absDelta }),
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
          }),
        };
      }
    }
  }
  return { ok: true, refTrace };
};

const parseSeekRuns = (
  rawSeekRuns: ReadonlyArray<unknown>,
  scheduleLen: number,
  violations: Array<SeekEquivalenceFinding>
): ReadonlyMap<number, ParsedSeekRun> => {
  const runsByIndex = new Map<number, ParsedSeekRun>();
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
    if (!isSafeNat(schedIdx) || schedIdx >= scheduleLen) {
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
      const obsRes = sOps.validateObservation(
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
  return runsByIndex;
};

const buildShrunkVerdict = (args: {
  readonly seamId: string;
  readonly target: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly horizon: number;
  readonly directions: SeekDirectionSummary;
  readonly initialFailure: ScheduleExecutionFailure;
  readonly shrunk: {
    readonly minimalSchedule: ReadonlyArray<SeekScheduleStep>;
    readonly failure: ScheduleExecutionFailure;
  };
}): SeekEquivalenceVerdict => {
  const f = args.shrunk.failure;
  return buildVerdict({
    seamId: args.seamId,
    horizon: args.horizon,
    operationsChecked: args.initialFailure.scheduleIndex + 1,
    stepsChecked: args.initialFailure.stepOffset,
    directions: args.directions,
    failureWitness: makeSeekWitness({
      target: args.target,
      seed: args.seed,
      caseId: args.caseId,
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
      minimalFailingSchedule: [...args.shrunk.minimalSchedule],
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

const recordFailedLoadRunFailure = (args: {
  readonly target: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly schedule: ReadonlyArray<SeekScheduleStep>;
  readonly i: number;
  readonly op: SeekScheduleStep;
  readonly fieldPath: "faultRejected" | "faultRejection";
  readonly expectedValue: string;
  readonly observedRaw: unknown;
  readonly message: string;
  readonly violations: Array<SeekEquivalenceFinding>;
  readonly existingWitness: SeekFailureWitness | null;
}): SeekFailureWitness => {
  args.violations.push({
    code: "failed-load-not-rejected",
    scheduleIndex: args.i,
    tick: args.op.targetTick,
    fieldPath: args.fieldPath,
    message: args.message,
  });
  return (
    args.existingWitness ??
    makeSeekWitness({
      target: args.target,
      seed: args.seed,
      caseId: args.caseId,
      phase: "failed-load",
      scheduleIndex: args.i,
      stepOffset: 0,
      expectedTick: args.op.targetTick,
      observedTick: args.op.targetTick,
      fieldPath: args.fieldPath,
      expectedValue: args.expectedValue,
      observedValue: encodeSeamValue(args.observedRaw),
      minimalFailingSchedule: [
        ...args.schedule.slice(0, args.i),
        sOps.withSteps(args.op, 0),
      ],
      message: args.message,
    })
  );
};

const checkRunShape = (args: {
  readonly run: ParsedSeekRun;
  readonly op: SeekScheduleStep;
  readonly i: number;
  readonly violations: Array<SeekEquivalenceFinding>;
}): boolean => {
  if (args.run.targetTick !== args.op.targetTick) {
    args.violations.push({
      code: "tick-mismatch",
      scheduleIndex: args.i,
      tick: args.op.targetTick,
      fieldPath: "targetTick",
      message: `seekRun targetTick ${String(args.run.targetTick)} does not match schedule targetTick ${String(args.op.targetTick)}`,
    });
    return false;
  }
  const expectedLen = args.op.stepsAfterSeek + 1;
  if (args.run.observations.length !== expectedLen) {
    args.violations.push({
      code: "invalid-observation",
      scheduleIndex: args.i,
      tick: args.op.targetTick,
      message: `seekRun observations length ${String(args.run.observations.length)} does not match expected ${String(expectedLen)}`,
    });
    return false;
  }
  return true;
};

const recordTraceObsDiff = (args: {
  readonly target: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly schedule: ReadonlyArray<SeekScheduleStep>;
  readonly i: number;
  readonly k: number;
  readonly op: SeekScheduleStep;
  readonly expectedTick: number;
  readonly sawFailedLoad: boolean;
  readonly diff: ObservationMismatch;
  readonly violations: Array<SeekEquivalenceFinding>;
  readonly existingWitness: SeekFailureWitness | null;
}): SeekFailureWitness => {
  const code: SeekViolationCode = args.sawFailedLoad
    ? "post-failed-load-contamination"
    : args.diff.code;
  let phase: SeekFailurePhase = args.k === 0 ? "seek" : "post-step";
  if (args.sawFailedLoad) phase = "post-failed-load";
  args.violations.push({
    code,
    scheduleIndex: args.i,
    tick: args.expectedTick,
    fieldPath: args.diff.fieldPath,
    message: args.diff.message,
  });
  return (
    args.existingWitness ??
    makeSeekWitness({
      target: args.target,
      seed: args.seed,
      caseId: args.caseId,
      phase,
      scheduleIndex: args.i,
      stepOffset: args.k,
      expectedTick: args.expectedTick,
      observedTick: args.diff.observedTick,
      fieldPath: args.diff.fieldPath,
      expectedValue: args.diff.expectedValue,
      observedValue: args.diff.observedValue,
      ...(args.diff.distance === undefined
        ? {}
        : { distance: args.diff.distance }),
      ...(args.diff.ulpDelta === undefined
        ? {}
        : { ulpDelta: args.diff.ulpDelta }),
      ...(args.diff.absDelta === undefined
        ? {}
        : { absDelta: args.diff.absDelta }),
      minimalFailingSchedule: [
        ...args.schedule.slice(0, args.i),
        sOps.withSteps(args.op, args.k),
      ],
      message: args.diff.message,
    })
  );
};

export const seekTraceOps = {
  validateTraceHeader,
  parseReferenceTraces,
  parseSeekRuns,
  buildShrunkVerdict,
  recordFailedLoadRunFailure,
  checkRunShape,
  recordTraceObsDiff,
};
