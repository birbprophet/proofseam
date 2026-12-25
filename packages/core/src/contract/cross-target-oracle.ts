import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  compareSeamValues,
  digestSeamValue,
  encodeSeamValue,
  EXACT_SEAM_FLOAT_POLICY,
  extractEntityAndField,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafePos,
  isSafeSeed,
  NonBlankWellFormedString as NB,
  ownKeysSorted,
  safeErrorText,
  SeamDistance,
  SeamFloatPolicy,
  SeamSeed,
  validateSeamFloatPolicy,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { kit, Nat, Pos, Sha256Digest as H } from "./text.ts";
import { reviveTraceJson } from "./transcript.ts";

export const CROSS_TARGET_ORACLE_SCHEMA_VERSION =
  "cross-target-oracle/1" as const;

export const STANDARD_SEAM_TARGETS = ["native-rust", "wasm", "wgsl"] as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "value cannot be -0")
);

export const CrossTargetStatus = Lit(["ok", "skipped", "error", "timeout"]);
export type CrossTargetStatus = typeof CrossTargetStatus.Type;

export const CrossTargetComparisonTopology = Lit(["all-pairs", "reference"]);
export type CrossTargetComparisonTopology =
  typeof CrossTargetComparisonTopology.Type;

export const CrossTargetStep = St({
  tick: StrictNat,
  state: S.Unknown,
  events: A(S.Unknown),
  actions: Opt(S.Unknown),
});
export type CrossTargetStep = typeof CrossTargetStep.Type;

export const CrossTargetTrace = St({
  target: NB,
  status: CrossTargetStatus,
  steps: A(CrossTargetStep),
  errorMessage: Opt(NB),
});
export type CrossTargetTrace = typeof CrossTargetTrace.Type;

const PositiveFinite = S.Finite.check(
  S.makeFilter((n: number) => (Number.isFinite(n) && n > 0) || "must be > 0")
);

const NonNegFinite = S.Finite.check(
  S.makeFilter(
    (n: number) =>
      (Number.isFinite(n) && n >= 0 && !Object.is(n, -0)) ||
      "must be finite >= 0"
  )
);

export const CrossTargetBoundaryCheck = S.TaggedUnion({
  "endpoint-coverage": {
    name: NB,
    fieldPath: NB,
    limit: PositiveFinite,
    boundaryEpsilon: Opt(NonNegFinite),
  },
  "min-entities": {
    name: NB,
    fieldPath: NB,
    minCount: Pos,
  },
});
export type CrossTargetBoundaryCheck = typeof CrossTargetBoundaryCheck.Type;

export const CrossTargetOracleInput = St({
  schemaVersion: L(CROSS_TARGET_ORACLE_SCHEMA_VERSION),
  seamId: NB,
  seed: Opt(SeamSeed),
  caseId: Opt(NB),
  declaredTargets: A(NB),
  referenceTarget: Opt(NB),
  minSteps: Opt(Pos),
  requireMonotonicTicks: Opt(S.Boolean),
  tolerance: Opt(SeamFloatPolicy),
  topology: Opt(CrossTargetComparisonTopology),
  boundaryChecks: Opt(A(CrossTargetBoundaryCheck)),
  traces: A(CrossTargetTrace),
});
export type CrossTargetOracleInput = typeof CrossTargetOracleInput.Type;

export const CrossTargetViolationCode = Lit([
  "invalid-input",
  "insufficient-targets",
  "duplicate-target",
  "missing-target",
  "undeclared-target",
  "target-incomplete",
  "empty-trace",
  "insufficient-steps",
  "invalid-step",
  "non-monotonic-tick",
  "step-count-mismatch",
  "event-count-mismatch",
  "trace-divergence",
  "invalid-boundary-check",
  "boundary-check-failed",
  "runtime-error",
]);
export type CrossTargetViolationCode = typeof CrossTargetViolationCode.Type;

export const CrossTargetMismatchPhase = Lit([
  "tick",
  "actions",
  "state",
  "events",
  "length",
]);
export type CrossTargetMismatchPhase = typeof CrossTargetMismatchPhase.Type;

export const CrossTargetMismatchWitness = St({
  target: NB,
  leftTarget: NB,
  rightTarget: NB,
  stepIndex: StrictNat,
  tick: StrictNat,
  entity: NB,
  field: NB,
  phase: CrossTargetMismatchPhase,
  fieldPath: NB,
  expected: S.String,
  actual: S.String,
  leftValue: S.String,
  rightValue: S.String,
  seed: SeamSeed,
  caseId: NB,
  distance: Opt(SeamDistance),
  ulpDelta: Opt(S.Finite),
  absDelta: Opt(S.Finite),
  message: NB,
});
export type CrossTargetMismatchWitness = typeof CrossTargetMismatchWitness.Type;

export const CrossTargetOracleFinding = St({
  code: CrossTargetViolationCode,
  target: NB,
  stepIndex: Opt(StrictNat),
  fieldPath: Opt(NB),
  message: NB,
});
export type CrossTargetOracleFinding = typeof CrossTargetOracleFinding.Type;

export const CrossTargetPair = St({
  left: NB,
  right: NB,
});
export type CrossTargetPair = typeof CrossTargetPair.Type;

export const CrossTargetOracleVerdict = St({
  schemaVersion: L(CROSS_TARGET_ORACLE_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  declaredTargets: A(NB),
  comparedPairs: A(CrossTargetPair),
  stepsChecked: StrictNat,
  firstMismatch: S.NullOr(CrossTargetMismatchWitness),
  violations: A(CrossTargetOracleFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0) &&
    (!v.accepted || v.firstMismatch === null)
      ? undefined
      : "accepted iff zero violations and no mismatch witness"
  )
);
export type CrossTargetOracleVerdict = typeof CrossTargetOracleVerdict.Type;

const findingSortKey = (f: CrossTargetOracleFinding): string =>
  canonicalJson([
    f.code,
    f.target,
    f.stepIndex ?? -1,
    f.fieldPath ?? "",
    f.message,
  ]);

const buildVerdict = (input: {
  readonly seamId: string;
  readonly declaredTargets: ReadonlyArray<string>;
  readonly comparedPairs: ReadonlyArray<CrossTargetPair>;
  readonly stepsChecked: number;
  readonly firstMismatch: CrossTargetMismatchWitness | null;
  readonly violations: ReadonlyArray<CrossTargetOracleFinding>;
}): CrossTargetOracleVerdict => {
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const violations = kit.sortBy(input.violations, findingSortKey);
  const accepted = violations.length === 0;
  const stepsChecked = isSafeNat(input.stepsChecked) ? input.stepsChecked : 0;
  const firstMismatch = accepted ? null : input.firstMismatch;
  return {
    schemaVersion: CROSS_TARGET_ORACLE_SCHEMA_VERSION,
    seamId,
    accepted,
    declaredTargets: [...input.declaredTargets],
    comparedPairs: [...input.comparedPairs],
    stepsChecked,
    firstMismatch,
    violations,
    verdictDigest: digestSeamValue("cross-target-oracle-verdict/1", {
      schemaVersion: CROSS_TARGET_ORACLE_SCHEMA_VERSION,
      seamId,
      accepted,
      declaredTargets: input.declaredTargets,
      comparedPairs: input.comparedPairs,
      stepsChecked,
      firstMismatch,
      violations,
    }),
  };
};

const refuseInput = (
  seamId: string,
  message: string,
  code: CrossTargetViolationCode = "invalid-input"
): CrossTargetOracleVerdict =>
  buildVerdict({
    seamId,
    declaredTargets: [],
    comparedPairs: [],
    stepsChecked: 0,
    firstMismatch: null,
    violations: [{ code, target: "<input>", message }],
  });

const ALLOWED_TOP_KEYS = new Set<string>([
  "schemaVersion",
  "seamId",
  "seed",
  "caseId",
  "declaredTargets",
  "referenceTarget",
  "minSteps",
  "requireMonotonicTicks",
  "tolerance",
  "topology",
  "boundaryChecks",
  "traces",
]);

const ALLOWED_TRACE_KEYS = new Set<string>([
  "target",
  "status",
  "steps",
  "errorMessage",
]);

const ALLOWED_STEP_KEYS = new Set<string>([
  "tick",
  "state",
  "events",
  "actions",
]);

const ALLOWED_ENDPOINT_CHECK_KEYS = new Set<string>([
  "_tag",
  "name",
  "fieldPath",
  "limit",
  "boundaryEpsilon",
]);

const ALLOWED_MIN_ENTITIES_CHECK_KEYS = new Set<string>([
  "_tag",
  "name",
  "fieldPath",
  "minCount",
]);

const VALID_STATUSES = new Set<string>(["ok", "skipped", "error", "timeout"]);

interface ValidatedStep {
  readonly tick: number;
  readonly state: unknown;
  readonly events: ReadonlyArray<unknown>;
  readonly hasActions: boolean;
  readonly actions: unknown;
}

interface ValidatedTrace {
  readonly target: string;
  readonly status: CrossTargetStatus;
  readonly steps: ReadonlyArray<ValidatedStep>;
}

const parsePathTokens = (
  fieldPath: string
): ReadonlyArray<{
  readonly kind: "key" | "wildcard";
  readonly key: string;
}> | null => {
  const tokens: Array<{
    readonly kind: "key" | "wildcard";
    readonly key: string;
  }> = [];
  for (const part of Str.split(".")(fieldPath)) {
    if (part === "") return null;
    const bracketOpt = Str.indexOf("[")(part);
    if (Option.isNone(bracketOpt)) {
      if (Str.includes("]")(part)) return null;
      tokens.push(
        part === "*"
          ? { kind: "wildcard", key: "*" }
          : { kind: "key", key: part }
      );
      continue;
    }
    const head = Str.slice(0, bracketOpt.value)(part);
    if (head !== "") tokens.push({ kind: "key", key: head });
    let rest = Str.slice(bracketOpt.value)(part);
    while (rest.length > 0) {
      if (!Str.startsWith("[")(rest)) return null;
      const closeOpt = Str.indexOf("]")(rest);
      if (Option.isNone(closeOpt)) return null;
      const inner = Str.slice(1, closeOpt.value)(rest);
      if (inner === "") return null;
      tokens.push(
        inner === "*"
          ? { kind: "wildcard", key: "*" }
          : { kind: "key", key: inner }
      );
      rest = Str.slice(closeOpt.value + 1)(rest);
    }
  }
  return tokens.length === 0 ? null : tokens;
};

const rootValuesForStep = (
  step: ValidatedStep,
  first: { readonly kind: "key" | "wildcard"; readonly key: string } | undefined
): { readonly values: ReadonlyArray<unknown>; readonly startIndex: number } => {
  if (first === undefined || first.kind !== "key")
    return { values: [step.state], startIndex: 0 };
  if (first.key === "state") return { values: [step.state], startIndex: 1 };
  if (first.key === "events") return { values: [step.events], startIndex: 1 };
  if (first.key === "actions")
    return {
      values: step.hasActions ? [step.actions] : [],
      startIndex: 1,
    };
  return { values: [step.state], startIndex: 0 };
};

const resolvePathValues = (
  step: ValidatedStep,
  tokens: ReadonlyArray<{
    readonly kind: "key" | "wildcard";
    readonly key: string;
  }>
): ReadonlyArray<unknown> => {
  if (tokens.length === 0) return [];
  const root = rootValuesForStep(step, tokens[0]);
  let current = root.values;
  for (let i = root.startIndex; i < tokens.length; i += 1) {
    const tok = tokens[i];
    if (tok === undefined) break;
    const next: Array<unknown> = [];
    for (const val of current) {
      if (tok.kind === "wildcard") {
        if (Arr.isArray(val)) {
          for (const item of val) next.push(item);
        } else if (isPlainRecord(val)) {
          for (const key of ownKeysSorted(val)) next.push(val[key]);
        }
        continue;
      }
      if (Arr.isArray(val)) {
        if (/^(?:0|[1-9]\d*)$/u.test(tok.key)) {
          const idx = Number.parseInt(tok.key, 10);
          if (idx >= 0 && idx < val.length) next.push(val[idx]);
        }
        continue;
      }
      if (isPlainRecord(val) && Rec.has(val, tok.key)) {
        next.push(val[tok.key]);
      }
    }
    current = next;
    if (current.length === 0) break;
  }
  return current;
};

const formatMissingEndpoints = (
  hitNeg: boolean,
  hitPos: boolean,
  limit: number
): string => {
  if (!hitNeg && !hitPos) return `both -${String(limit)} and +${String(limit)}`;
  if (!hitNeg) return `-${String(limit)}`;
  return `+${String(limit)}`;
};

const evaluateBoundaryChecks = (
  rawChecks: unknown,
  referenceTrace: ValidatedTrace | undefined,
  violations: Array<CrossTargetOracleFinding>
): void => {
  if (rawChecks === undefined) return;
  if (!Arr.isArray(rawChecks)) {
    violations.push({
      code: "invalid-boundary-check",
      target: "boundaryChecks",
      message: "boundaryChecks must be an array",
    });
    return;
  }
  const seenNames = new Set<string>();
  for (let i = 0; i < rawChecks.length; i += 1) {
    const raw: unknown = rawChecks[i];
    const loc = `boundaryChecks[${String(i)}]`;
    if (!isPlainRecord(raw)) {
      violations.push({
        code: "invalid-boundary-check",
        target: loc,
        message: "boundary check must be a plain object",
      });
      continue;
    }
    const name = Rec.has(raw, "name") ? raw["name"] : undefined;
    const fieldPath = Rec.has(raw, "fieldPath") ? raw["fieldPath"] : undefined;
    const tag = Rec.has(raw, "_tag") ? raw["_tag"] : undefined;
    if (!isNonBlankWellFormed(name)) {
      violations.push({
        code: "invalid-boundary-check",
        target: loc,
        message: "boundary check requires non-blank well-formed name",
      });
      continue;
    }
    if (seenNames.has(name)) {
      violations.push({
        code: "invalid-boundary-check",
        target: name,
        message: `duplicate boundary check name ${name}`,
      });
      continue;
    }
    seenNames.add(name);
    if (!isNonBlankWellFormed(fieldPath)) {
      violations.push({
        code: "invalid-boundary-check",
        target: name,
        message: "boundary check requires non-blank well-formed fieldPath",
      });
      continue;
    }
    const pathTokens = parsePathTokens(fieldPath);
    if (pathTokens === null) {
      violations.push({
        code: "invalid-boundary-check",
        target: name,
        fieldPath,
        message: `malformed boundary check fieldPath ${fieldPath}`,
      });
      continue;
    }
    if (tag === "endpoint-coverage") {
      let badKey = false;
      for (const k of Rec.keys(raw)) {
        if (!ALLOWED_ENDPOINT_CHECK_KEYS.has(k)) {
          violations.push({
            code: "invalid-boundary-check",
            target: name,
            message: `unknown property ${k} on endpoint-coverage check`,
          });
          badKey = true;
        }
      }
      const limit = Rec.has(raw, "limit") ? raw["limit"] : undefined;
      const epsRaw = Rec.has(raw, "boundaryEpsilon")
        ? raw["boundaryEpsilon"]
        : undefined;
      if (typeof limit !== "number" || !Number.isFinite(limit) || limit <= 0) {
        violations.push({
          code: "invalid-boundary-check",
          target: name,
          fieldPath,
          message: "endpoint-coverage limit must be a finite positive number",
        });
        continue;
      }
      if (
        epsRaw !== undefined &&
        (typeof epsRaw !== "number" ||
          !Number.isFinite(epsRaw) ||
          epsRaw < 0 ||
          Object.is(epsRaw, -0))
      ) {
        violations.push({
          code: "invalid-boundary-check",
          target: name,
          fieldPath,
          message: "boundaryEpsilon must be a finite non-negative number",
        });
        continue;
      }
      if (badKey || referenceTrace === undefined) continue;
      const eps = epsRaw ?? 0;
      let hitNeg = false;
      let hitPos = false;
      for (const step of referenceTrace.steps) {
        for (const val of resolvePathValues(step, pathTokens)) {
          if (typeof val !== "number" || !Number.isFinite(val)) continue;
          if (Math.abs(val - -limit) <= eps) hitNeg = true;
          if (Math.abs(val - limit) <= eps) hitPos = true;
        }
      }
      if (!hitNeg || !hitPos) {
        const missing = formatMissingEndpoints(hitNeg, hitPos, limit);
        violations.push({
          code: "boundary-check-failed",
          target: name,
          fieldPath,
          message: `endpoint-coverage check failed: trace did not exercise ${missing} at ${fieldPath}`,
        });
      }
      continue;
    }
    if (tag === "min-entities") {
      let badKey = false;
      for (const k of Rec.keys(raw)) {
        if (!ALLOWED_MIN_ENTITIES_CHECK_KEYS.has(k)) {
          violations.push({
            code: "invalid-boundary-check",
            target: name,
            message: `unknown property ${k} on min-entities check`,
          });
          badKey = true;
        }
      }
      const minCount = Rec.has(raw, "minCount") ? raw["minCount"] : undefined;
      if (!isSafePos(minCount)) {
        violations.push({
          code: "invalid-boundary-check",
          target: name,
          fieldPath,
          message: "min-entities minCount must be a positive safe integer",
        });
        continue;
      }
      if (badKey || referenceTrace === undefined) continue;
      let maxObserved = 0;
      for (const step of referenceTrace.steps) {
        for (const val of resolvePathValues(step, pathTokens)) {
          if (Arr.isArray(val) && val.length > maxObserved)
            maxObserved = val.length;
          else if (isPlainRecord(val)) {
            const count = Rec.keys(val).length;
            if (count > maxObserved) maxObserved = count;
          }
        }
      }
      if (maxObserved < minCount) {
        violations.push({
          code: "boundary-check-failed",
          target: name,
          fieldPath,
          message: `min-entities check failed: observed at most ${String(maxObserved)} entities at ${fieldPath}, required ${String(minCount)}`,
        });
      }
      continue;
    }
    violations.push({
      code: "invalid-boundary-check",
      target: name,
      message:
        'boundary check _tag must be "endpoint-coverage" or "min-entities"',
    });
  }
};

const validateSteps = (
  target: string,
  rawSteps: unknown,
  minSteps: number,
  requireMonotonicTicks: boolean,
  violations: Array<CrossTargetOracleFinding>
): ReadonlyArray<ValidatedStep> | undefined => {
  if (!Arr.isArray(rawSteps)) {
    violations.push({
      code: "invalid-step",
      target,
      message: "trace steps must be an array",
    });
    return undefined;
  }
  if (rawSteps.length === 0) {
    violations.push({
      code: "empty-trace",
      target,
      message: `target ${target} produced an empty trace`,
    });
    return undefined;
  }
  if (rawSteps.length < minSteps) {
    violations.push({
      code: "insufficient-steps",
      target,
      message: `target ${target} produced ${String(rawSteps.length)} steps, below required minSteps ${String(minSteps)}`,
    });
  }
  const steps: Array<ValidatedStep> = [];
  let valid = true;
  let prevTick: number | undefined;
  for (let i = 0; i < rawSteps.length; i += 1) {
    const rawStep: unknown = rawSteps[i];
    if (!isPlainRecord(rawStep)) {
      violations.push({
        code: "invalid-step",
        target,
        stepIndex: i,
        message: "trace step must be a plain object",
      });
      valid = false;
      continue;
    }
    for (const k of Rec.keys(rawStep)) {
      if (!ALLOWED_STEP_KEYS.has(k)) {
        violations.push({
          code: "invalid-step",
          target,
          stepIndex: i,
          message: `unknown property ${k} on trace step`,
        });
        valid = false;
      }
    }
    const tick = Rec.has(rawStep, "tick") ? rawStep["tick"] : undefined;
    if (!isSafeNat(tick)) {
      violations.push({
        code: "invalid-step",
        target,
        stepIndex: i,
        fieldPath: "tick",
        message: "step tick must be a non-negative safe integer",
      });
      valid = false;
      continue;
    }
    if (requireMonotonicTicks && prevTick !== undefined && tick <= prevTick) {
      violations.push({
        code: "non-monotonic-tick",
        target,
        stepIndex: i,
        fieldPath: "tick",
        message: `step tick ${String(tick)} is not strictly greater than previous tick ${String(prevTick)}`,
      });
      valid = false;
    }
    prevTick = tick;
    if (!Rec.has(rawStep, "state")) {
      violations.push({
        code: "invalid-step",
        target,
        stepIndex: i,
        fieldPath: "state",
        message: "step must include state",
      });
      valid = false;
      continue;
    }
    const events = Rec.has(rawStep, "events") ? rawStep["events"] : undefined;
    if (!Arr.isArray(events)) {
      violations.push({
        code: "invalid-step",
        target,
        stepIndex: i,
        fieldPath: "events",
        message: "step events must be an array",
      });
      valid = false;
      continue;
    }
    const hasActions = Rec.has(rawStep, "actions");
    steps.push({
      tick,
      state: rawStep["state"],
      events,
      hasActions,
      actions: hasActions ? rawStep["actions"] : undefined,
    });
  }
  return valid ? steps : undefined;
};

const makeWitness = (args: {
  readonly leftTarget: string;
  readonly rightTarget: string;
  readonly stepIndex: number;
  readonly tick: number;
  readonly phase: CrossTargetMismatchPhase;
  readonly fieldPath: string;
  readonly leftValue: string;
  readonly rightValue: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
  readonly distance?: SeamDistance;
  readonly message: string;
}): CrossTargetMismatchWitness => {
  const { entity, field } = extractEntityAndField(args.fieldPath);
  return {
    target: args.rightTarget,
    leftTarget: args.leftTarget,
    rightTarget: args.rightTarget,
    stepIndex: args.stepIndex,
    tick: args.tick,
    entity,
    field,
    phase: args.phase,
    fieldPath: args.fieldPath,
    expected: args.leftValue,
    actual: args.rightValue,
    leftValue: args.leftValue,
    rightValue: args.rightValue,
    seed: args.seed,
    caseId: args.caseId,
    ...(args.distance === undefined ? {} : { distance: args.distance }),
    ...(args.ulpDelta !== undefined && Number.isFinite(args.ulpDelta)
      ? { ulpDelta: args.ulpDelta }
      : {}),
    ...(args.absDelta !== undefined && Number.isFinite(args.absDelta)
      ? { absDelta: args.absDelta }
      : {}),
    message: args.message,
  };
};

const compareStepPair = (
  left: ValidatedTrace,
  right: ValidatedTrace,
  policy: SeamFloatPolicy,
  seed: SeamSeed,
  caseId: string,
  violations: Array<CrossTargetOracleFinding>
): CrossTargetMismatchWitness | null => {
  if (left.steps.length !== right.steps.length) {
    const minLen = Math.min(left.steps.length, right.steps.length);
    const tick =
      left.steps[minLen]?.tick ??
      right.steps[minLen]?.tick ??
      left.steps[minLen - 1]?.tick ??
      0;
    const message = `step count mismatch between ${left.target} (${String(left.steps.length)}) and ${right.target} (${String(right.steps.length)})`;
    violations.push({
      code: "step-count-mismatch",
      target: `${left.target}::${right.target}`,
      stepIndex: minLen,
      fieldPath: "steps.length",
      message,
    });
    return makeWitness({
      leftTarget: left.target,
      rightTarget: right.target,
      stepIndex: minLen,
      tick,
      phase: "length",
      fieldPath: "steps.length",
      leftValue: encodeSeamValue(left.steps.length),
      rightValue: encodeSeamValue(right.steps.length),
      seed,
      caseId,
      message,
    });
  }
  for (let i = 0; i < left.steps.length; i += 1) {
    const ls = left.steps[i];
    const rs = right.steps[i];
    if (ls === undefined || rs === undefined) continue;
    if (ls.tick !== rs.tick) {
      const message = `tick mismatch at step ${String(i)}: ${left.target}=${String(ls.tick)} vs ${right.target}=${String(rs.tick)}`;
      violations.push({
        code: "trace-divergence",
        target: `${left.target}::${right.target}`,
        stepIndex: i,
        fieldPath: "tick",
        message,
      });
      return makeWitness({
        leftTarget: left.target,
        rightTarget: right.target,
        stepIndex: i,
        tick: ls.tick,
        phase: "tick",
        fieldPath: "tick",
        leftValue: encodeSeamValue(ls.tick),
        rightValue: encodeSeamValue(rs.tick),
        seed,
        caseId,
        message,
      });
    }
    if (ls.hasActions !== rs.hasActions) {
      const message = `actions presence mismatch at step ${String(i)} between ${left.target} and ${right.target}`;
      violations.push({
        code: "trace-divergence",
        target: `${left.target}::${right.target}`,
        stepIndex: i,
        fieldPath: "actions",
        message,
      });
      return makeWitness({
        leftTarget: left.target,
        rightTarget: right.target,
        stepIndex: i,
        tick: ls.tick,
        phase: "actions",
        fieldPath: "actions",
        leftValue: ls.hasActions ? encodeSeamValue(ls.actions) : '["missing"]',
        rightValue: rs.hasActions ? encodeSeamValue(rs.actions) : '["missing"]',
        seed,
        caseId,
        message,
      });
    }
    if (ls.hasActions && rs.hasActions) {
      const actDiff = compareSeamValues({
        left: ls.actions,
        right: rs.actions,
        policy,
        rootPath: "actions",
      });
      if (actDiff !== undefined) {
        violations.push({
          code: "trace-divergence",
          target: `${left.target}::${right.target}`,
          stepIndex: i,
          fieldPath: actDiff.path,
          message: actDiff.message,
        });
        return makeWitness({
          leftTarget: left.target,
          rightTarget: right.target,
          stepIndex: i,
          tick: ls.tick,
          phase: "actions",
          fieldPath: actDiff.path,
          leftValue: actDiff.leftEncoded,
          rightValue: actDiff.rightEncoded,
          seed,
          caseId,
          ...(actDiff.distance === undefined
            ? {}
            : { distance: actDiff.distance }),
          ...(actDiff.ulpDelta === undefined
            ? {}
            : { ulpDelta: actDiff.ulpDelta }),
          ...(actDiff.absDelta === undefined
            ? {}
            : { absDelta: actDiff.absDelta }),
          message: actDiff.message,
        });
      }
    }
    const stateDiff = compareSeamValues({
      left: ls.state,
      right: rs.state,
      policy,
      rootPath: "state",
    });
    if (stateDiff !== undefined) {
      violations.push({
        code: "trace-divergence",
        target: `${left.target}::${right.target}`,
        stepIndex: i,
        fieldPath: stateDiff.path,
        message: stateDiff.message,
      });
      return makeWitness({
        leftTarget: left.target,
        rightTarget: right.target,
        stepIndex: i,
        tick: ls.tick,
        phase: "state",
        fieldPath: stateDiff.path,
        leftValue: stateDiff.leftEncoded,
        rightValue: stateDiff.rightEncoded,
        seed,
        caseId,
        ...(stateDiff.distance === undefined
          ? {}
          : { distance: stateDiff.distance }),
        ...(stateDiff.ulpDelta === undefined
          ? {}
          : { ulpDelta: stateDiff.ulpDelta }),
        ...(stateDiff.absDelta === undefined
          ? {}
          : { absDelta: stateDiff.absDelta }),
        message: stateDiff.message,
      });
    }
    if (ls.events.length !== rs.events.length) {
      const message = `event count mismatch at step ${String(i)}: ${left.target}=${String(ls.events.length)} vs ${right.target}=${String(rs.events.length)}`;
      violations.push({
        code: "event-count-mismatch",
        target: `${left.target}::${right.target}`,
        stepIndex: i,
        fieldPath: "events.length",
        message,
      });
      return makeWitness({
        leftTarget: left.target,
        rightTarget: right.target,
        stepIndex: i,
        tick: ls.tick,
        phase: "events",
        fieldPath: "events.length",
        leftValue: encodeSeamValue(ls.events.length),
        rightValue: encodeSeamValue(rs.events.length),
        seed,
        caseId,
        message,
      });
    }
    const eventsDiff = compareSeamValues({
      left: ls.events,
      right: rs.events,
      policy,
      rootPath: "events",
    });
    if (eventsDiff !== undefined) {
      violations.push({
        code: "trace-divergence",
        target: `${left.target}::${right.target}`,
        stepIndex: i,
        fieldPath: eventsDiff.path,
        message: eventsDiff.message,
      });
      return makeWitness({
        leftTarget: left.target,
        rightTarget: right.target,
        stepIndex: i,
        tick: ls.tick,
        phase: "events",
        fieldPath: eventsDiff.path,
        leftValue: eventsDiff.leftEncoded,
        rightValue: eventsDiff.rightEncoded,
        seed,
        caseId,
        ...(eventsDiff.distance === undefined
          ? {}
          : { distance: eventsDiff.distance }),
        ...(eventsDiff.ulpDelta === undefined
          ? {}
          : { ulpDelta: eventsDiff.ulpDelta }),
        ...(eventsDiff.absDelta === undefined
          ? {}
          : { absDelta: eventsDiff.absDelta }),
        message: eventsDiff.message,
      });
    }
  }
  return null;
};

export const evaluateCrossTargetOracle = (
  raw: unknown
): CrossTargetOracleVerdict => {
  if (!isPlainRecord(raw))
    return refuseInput(
      "<input>",
      "cross-target oracle input must be a plain object"
    );
  const seamIdRaw = Rec.has(raw, "seamId") ? raw["seamId"] : undefined;
  const seamId = isNonBlankWellFormed(seamIdRaw) ? seamIdRaw : "<input>";
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_TOP_KEYS.has(k))
      return refuseInput(seamId, `unknown property ${k} on oracle input`);
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== CROSS_TARGET_ORACLE_SCHEMA_VERSION
  )
    return refuseInput(
      seamId,
      `schemaVersion must equal ${CROSS_TARGET_ORACLE_SCHEMA_VERSION}`
    );
  if (!isNonBlankWellFormed(seamIdRaw))
    return refuseInput(seamId, "seamId must be a non-blank well-formed string");

  const seedRaw = Rec.has(raw, "seed") ? raw["seed"] : undefined;
  if (seedRaw !== undefined && !isSafeSeed(seedRaw))
    return refuseInput(
      seamId,
      "seed must be a safe integer (not -0) or non-blank string"
    );
  const seed: SeamSeed = isSafeSeed(seedRaw) ? seedRaw : 0;

  const caseIdRaw = Rec.has(raw, "caseId") ? raw["caseId"] : undefined;
  if (caseIdRaw !== undefined && !isNonBlankWellFormed(caseIdRaw))
    return refuseInput(seamId, "caseId must be a non-blank well-formed string");
  const caseId = isNonBlankWellFormed(caseIdRaw) ? caseIdRaw : seamId;

  const rawDeclared = Rec.has(raw, "declaredTargets")
    ? raw["declaredTargets"]
    : undefined;
  if (!Arr.isArray(rawDeclared))
    return refuseInput(seamId, "declaredTargets must be an array");

  const violations: Array<CrossTargetOracleFinding> = [];
  const declaredSet = new Set<string>();
  const declaredTargets: Array<string> = [];
  for (let i = 0; i < rawDeclared.length; i += 1) {
    const t: unknown = rawDeclared[i];
    if (!isNonBlankWellFormed(t)) {
      violations.push({
        code: "invalid-input",
        target: `declaredTargets[${String(i)}]`,
        message: "declared target name must be a non-blank well-formed string",
      });
      continue;
    }
    if (declaredSet.has(t)) {
      violations.push({
        code: "duplicate-target",
        target: t,
        message: `duplicate declared target ${t}`,
      });
      continue;
    }
    declaredSet.add(t);
    declaredTargets.push(t);
  }
  if (declaredTargets.length < 2) {
    violations.push({
      code: "insufficient-targets",
      target: "declaredTargets",
      message: `cross-target oracle requires at least 2 distinct declared targets (got ${String(declaredTargets.length)})`,
    });
  }

  const refRaw = Rec.has(raw, "referenceTarget")
    ? raw["referenceTarget"]
    : undefined;
  if (refRaw !== undefined) {
    if (!isNonBlankWellFormed(refRaw) || !declaredSet.has(refRaw)) {
      violations.push({
        code: "invalid-input",
        target: "referenceTarget",
        message: "referenceTarget must name one of declaredTargets",
      });
    }
  }
  const referenceTarget =
    isNonBlankWellFormed(refRaw) && declaredSet.has(refRaw)
      ? refRaw
      : declaredTargets[0];

  const minStepsRaw = Rec.has(raw, "minSteps") ? raw["minSteps"] : undefined;
  let minSteps = 1;
  if (minStepsRaw !== undefined) {
    if (!isSafePos(minStepsRaw)) {
      violations.push({
        code: "invalid-input",
        target: "minSteps",
        message: "minSteps must be a positive safe integer",
      });
    } else {
      minSteps = minStepsRaw;
    }
  }

  const monoRaw = Rec.has(raw, "requireMonotonicTicks")
    ? raw["requireMonotonicTicks"]
    : undefined;
  if (monoRaw !== undefined && typeof monoRaw !== "boolean") {
    violations.push({
      code: "invalid-input",
      target: "requireMonotonicTicks",
      message: "requireMonotonicTicks must be a boolean",
    });
  }
  const requireMonotonicTicks = monoRaw !== false;

  const topoRaw = Rec.has(raw, "topology") ? raw["topology"] : undefined;
  let topology: CrossTargetComparisonTopology = "all-pairs";
  if (topoRaw !== undefined) {
    if (topoRaw !== "all-pairs" && topoRaw !== "reference") {
      violations.push({
        code: "invalid-input",
        target: "topology",
        message: 'topology must be "all-pairs" or "reference"',
      });
    } else {
      topology = topoRaw;
    }
  }

  const tolRes = validateSeamFloatPolicy(
    Rec.has(raw, "tolerance") ? raw["tolerance"] : undefined
  );
  const policy = Result.isSuccess(tolRes)
    ? tolRes.success
    : EXACT_SEAM_FLOAT_POLICY;
  if (Result.isFailure(tolRes)) {
    violations.push({
      code: "invalid-input",
      target: "tolerance",
      message: tolRes.failure,
    });
  }

  const rawTraces = Rec.has(raw, "traces") ? raw["traces"] : undefined;
  if (!Arr.isArray(rawTraces)) {
    violations.push({
      code: "invalid-input",
      target: "traces",
      message: "traces must be an array",
    });
    return buildVerdict({
      seamId,
      declaredTargets: Arr.sort(declaredTargets, Order.String),
      comparedPairs: [],
      stepsChecked: 0,
      firstMismatch: null,
      violations,
    });
  }

  const tracesByTarget = new Map<string, ValidatedTrace>();
  const seenTraceTargets = new Set<string>();
  for (let i = 0; i < rawTraces.length; i += 1) {
    const rt: unknown = rawTraces[i];
    const loc = `traces[${String(i)}]`;
    if (!isPlainRecord(rt)) {
      violations.push({
        code: "invalid-input",
        target: loc,
        message: "trace entry must be a plain object",
      });
      continue;
    }
    for (const k of Rec.keys(rt)) {
      if (!ALLOWED_TRACE_KEYS.has(k)) {
        violations.push({
          code: "invalid-input",
          target: loc,
          message: `unknown property ${k} on trace entry`,
        });
      }
    }
    const target = Rec.has(rt, "target") ? rt["target"] : undefined;
    if (!isNonBlankWellFormed(target)) {
      violations.push({
        code: "invalid-input",
        target: loc,
        message: "trace target must be a non-blank well-formed string",
      });
      continue;
    }
    if (!declaredSet.has(target)) {
      violations.push({
        code: "undeclared-target",
        target,
        message: `trace provided for undeclared target ${target}`,
      });
      continue;
    }
    if (seenTraceTargets.has(target)) {
      violations.push({
        code: "duplicate-target",
        target,
        message: `duplicate trace provided for target ${target}`,
      });
      continue;
    }
    seenTraceTargets.add(target);
    const status = Rec.has(rt, "status") ? rt["status"] : undefined;
    if (typeof status !== "string" || !VALID_STATUSES.has(status)) {
      violations.push({
        code: "invalid-input",
        target,
        message: 'trace status must be "ok", "skipped", "error", or "timeout"',
      });
      continue;
    }
    const errMsg = Rec.has(rt, "errorMessage") ? rt["errorMessage"] : undefined;
    if (errMsg !== undefined && !isNonBlankWellFormed(errMsg)) {
      violations.push({
        code: "invalid-input",
        target,
        message: "errorMessage must be a non-blank well-formed string",
      });
    }
    if (status !== "ok") {
      violations.push({
        code: "target-incomplete",
        target,
        message: isNonBlankWellFormed(errMsg)
          ? `target ${target} did not complete (${status}): ${errMsg}`
          : `target ${target} did not complete (${status})`,
      });
      continue;
    }
    const validatedSteps = validateSteps(
      target,
      Rec.has(rt, "steps") ? rt["steps"] : undefined,
      minSteps,
      requireMonotonicTicks,
      violations
    );
    if (validatedSteps !== undefined) {
      tracesByTarget.set(target, {
        target,
        status: "ok",
        steps: validatedSteps,
      });
    }
  }

  const sortedDeclared = Arr.sort(declaredTargets, Order.String);
  for (const target of sortedDeclared) {
    if (!seenTraceTargets.has(target)) {
      violations.push({
        code: "missing-target",
        target,
        message: `declared target ${target} is missing a trace`,
      });
    }
  }

  const comparedPairs: Array<CrossTargetPair> = [];
  if (sortedDeclared.length >= 2) {
    if (topology === "all-pairs") {
      for (let i = 0; i < sortedDeclared.length; i += 1) {
        const left = sortedDeclared[i];
        if (left === undefined) continue;
        for (let j = i + 1; j < sortedDeclared.length; j += 1) {
          const right = sortedDeclared[j];
          if (right === undefined) continue;
          comparedPairs.push({ left, right });
        }
      }
    } else if (referenceTarget !== undefined) {
      for (const other of sortedDeclared) {
        if (other !== referenceTarget) {
          comparedPairs.push({ left: referenceTarget, right: other });
        }
      }
    }
  }

  let firstMismatch: CrossTargetMismatchWitness | null = null;
  let stepsChecked = 0;
  for (const pair of comparedPairs) {
    const left = tracesByTarget.get(pair.left);
    const right = tracesByTarget.get(pair.right);
    if (left === undefined || right === undefined) continue;
    const mismatch = compareStepPair(
      left,
      right,
      policy,
      seed,
      caseId,
      violations
    );
    if (mismatch !== null) {
      firstMismatch ??= mismatch;
    }
    if (mismatch === null) {
      stepsChecked =
        stepsChecked === 0
          ? left.steps.length
          : Math.min(stepsChecked, left.steps.length);
    }
  }

  const refTrace =
    referenceTarget !== undefined
      ? tracesByTarget.get(referenceTarget)
      : undefined;
  evaluateBoundaryChecks(
    Rec.has(raw, "boundaryChecks") ? raw["boundaryChecks"] : undefined,
    refTrace,
    violations
  );

  return buildVerdict({
    seamId,
    declaredTargets: sortedDeclared,
    comparedPairs,
    stepsChecked,
    firstMismatch,
    violations,
  });
};

export const evaluateCrossTargetOracleJson = (
  raw: string
): CrossTargetOracleVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseInput("<input>", parsed.failure.message);
  return evaluateCrossTargetOracle(reviveTraceJson(parsed.success));
};

export interface CrossTargetRunner {
  readonly target: string;
  readonly run: () => ReadonlyArray<CrossTargetStep>;
}

export interface RunCrossTargetOracleInput {
  readonly seamId: string;
  readonly seed?: SeamSeed;
  readonly caseId?: string;
  readonly declaredTargets: ReadonlyArray<string>;
  readonly referenceTarget?: string;
  readonly minSteps?: number;
  readonly requireMonotonicTicks?: boolean;
  readonly tolerance?: SeamFloatPolicy;
  readonly topology?: CrossTargetComparisonTopology;
  readonly boundaryChecks?: ReadonlyArray<CrossTargetBoundaryCheck>;
  readonly runners: ReadonlyArray<CrossTargetRunner>;
}

export const runCrossTargetOracle = (
  input: RunCrossTargetOracleInput
): CrossTargetOracleVerdict => {
  if (!isPlainRecord(input))
    return refuseInput("<input>", "runner input must be a plain object");
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  if (!Arr.isArray(input.runners))
    return refuseInput(seamId, "runners must be an array");
  const traces: Array<CrossTargetTrace> = [];
  for (const runner of input.runners) {
    if (!isPlainRecord(runner))
      return refuseInput(seamId, "runner entry must be a plain object");
    if (typeof runner.run !== "function") {
      traces.push({
        target: runner.target,
        status: "error",
        steps: [],
        errorMessage: "runner.run must be a function",
      });
      continue;
    }
    const executed = Result.try({
      try: () => runner.run(),
      catch: safeErrorText,
    });
    if (Result.isFailure(executed)) {
      traces.push({
        target: runner.target,
        status: "error",
        steps: [],
        errorMessage: executed.failure,
      });
      continue;
    }
    traces.push({
      target: runner.target,
      status: "ok",
      steps: executed.success,
    });
  }
  return evaluateCrossTargetOracle({
    schemaVersion: CROSS_TARGET_ORACLE_SCHEMA_VERSION,
    seamId: input.seamId,
    ...(input.seed === undefined ? {} : { seed: input.seed }),
    ...(input.caseId === undefined ? {} : { caseId: input.caseId }),
    declaredTargets: input.declaredTargets,
    ...(input.referenceTarget === undefined
      ? {}
      : { referenceTarget: input.referenceTarget }),
    ...(input.minSteps === undefined ? {} : { minSteps: input.minSteps }),
    ...(input.requireMonotonicTicks === undefined
      ? {}
      : { requireMonotonicTicks: input.requireMonotonicTicks }),
    ...(input.tolerance === undefined ? {} : { tolerance: input.tolerance }),
    ...(input.topology === undefined ? {} : { topology: input.topology }),
    ...(input.boundaryChecks === undefined
      ? {}
      : { boundaryChecks: input.boundaryChecks }),
    traces,
  });
};
