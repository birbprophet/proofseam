import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  digestSeamValue,
  extractEntityAndField,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  NonBlankWellFormedString as NB,
  ownKeysSorted,
  SeamDistance,
  SeamFloatPolicy,
  SeamSeed,
} from "./seam-value.ts";
import { Sha256Digest as H, kit, Nat, Pos } from "./text.ts";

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

export interface ValidatedStep {
  readonly tick: number;
  readonly state: unknown;
  readonly events: ReadonlyArray<unknown>;
  readonly hasActions: boolean;
  readonly actions: unknown;
}

export interface ValidatedTrace {
  readonly target: string;
  readonly status: CrossTargetStatus;
  readonly steps: ReadonlyArray<ValidatedStep>;
}

export const ALLOWED_TOP_KEYS = new Set<string>([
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

export const ALLOWED_TRACE_KEYS = new Set<string>([
  "target",
  "status",
  "steps",
  "errorMessage",
]);

export const ALLOWED_STEP_KEYS = new Set<string>([
  "tick",
  "state",
  "events",
  "actions",
]);

export const ALLOWED_ENDPOINT_CHECK_KEYS = new Set<string>([
  "_tag",
  "name",
  "fieldPath",
  "limit",
  "boundaryEpsilon",
]);

export const ALLOWED_MIN_ENTITIES_CHECK_KEYS = new Set<string>([
  "_tag",
  "name",
  "fieldPath",
  "minCount",
]);

export const VALID_STATUSES = new Set<string>([
  "ok",
  "skipped",
  "error",
  "timeout",
]);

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

export const crossTargetSchemaOps = {
  buildVerdict,
  refuseInput,
  parsePathTokens,
  resolvePathValues,
  formatMissingEndpoints,
  makeWitness,
};
