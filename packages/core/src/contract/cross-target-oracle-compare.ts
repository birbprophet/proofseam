import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  CROSS_TARGET_ORACLE_SCHEMA_VERSION,
  type CrossTargetComparisonTopology,
  type CrossTargetMismatchWitness,
  type CrossTargetOracleFinding,
  type CrossTargetOracleVerdict,
  crossTargetSchemaOps,
  type CrossTargetTrace,
  type RunCrossTargetOracleInput,
  type ValidatedStep,
  type ValidatedTrace,
} from "./cross-target-oracle-schema.ts";
import {
  compareSeamValues,
  encodeSeamValue,
  EXACT_SEAM_FLOAT_POLICY,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafePos,
  isSafeSeed,
  safeErrorText,
  type SeamFloatPolicy,
  type SeamSeed,
  validateSeamFloatPolicy,
} from "./seam-value.ts";

const compareStepTickActionsState = (i: {
  readonly left: ValidatedTrace;
  readonly right: ValidatedTrace;
  readonly stepIndex: number;
  readonly ls: ValidatedStep;
  readonly rs: ValidatedStep;
  readonly policy: SeamFloatPolicy;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly violations: Array<CrossTargetOracleFinding>;
}): CrossTargetMismatchWitness | null => {
  const {
    left,
    right,
    stepIndex,
    ls,
    rs,
    policy,
    seed,
    caseId,
    violations,
  } = i;
  if (ls.tick !== rs.tick) {
    const message = `tick mismatch at step ${String(stepIndex)}: ${left.target}=${String(ls.tick)} vs ${right.target}=${String(rs.tick)}`;
    violations.push({
      code: "trace-divergence",
      target: `${left.target}::${right.target}`,
      stepIndex,
      fieldPath: "tick",
      message,
    });
    return crossTargetSchemaOps.makeWitness({
      leftTarget: left.target,
      rightTarget: right.target,
      stepIndex,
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
    const message = `actions presence mismatch at step ${String(stepIndex)} between ${left.target} and ${right.target}`;
    violations.push({
      code: "trace-divergence",
      target: `${left.target}::${right.target}`,
      stepIndex,
      fieldPath: "actions",
      message,
    });
    return crossTargetSchemaOps.makeWitness({
      leftTarget: left.target,
      rightTarget: right.target,
      stepIndex,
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
        stepIndex,
        fieldPath: actDiff.path,
        message: actDiff.message,
      });
      return crossTargetSchemaOps.makeWitness({
        leftTarget: left.target,
        rightTarget: right.target,
        stepIndex,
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
      stepIndex,
      fieldPath: stateDiff.path,
      message: stateDiff.message,
    });
    return crossTargetSchemaOps.makeWitness({
      leftTarget: left.target,
      rightTarget: right.target,
      stepIndex,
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
  return null;
};

const parseOracleOptions = (i: {
  readonly raw: Record<string, unknown>;
  readonly declaredTargets: ReadonlyArray<string>;
  readonly declaredSet: ReadonlySet<string>;
  readonly violations: Array<CrossTargetOracleFinding>;
}) => {
  const { raw, declaredTargets, declaredSet, violations } = i;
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

  return {
    referenceTarget,
    minSteps,
    requireMonotonicTicks,
    topology,
    policy,
  };
};

const runOracle = (
  input: RunCrossTargetOracleInput,
  evaluate: (raw: unknown) => CrossTargetOracleVerdict
): CrossTargetOracleVerdict => {
  if (!isPlainRecord(input))
    return crossTargetSchemaOps.refuseInput(
      "<input>",
      "runner input must be a plain object"
    );
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  if (!Arr.isArray(input.runners))
    return crossTargetSchemaOps.refuseInput(
      seamId,
      "runners must be an array"
    );
  const traces: Array<CrossTargetTrace> = [];
  for (const runner of input.runners) {
    if (!isPlainRecord(runner))
      return crossTargetSchemaOps.refuseInput(
        seamId,
        "runner entry must be a plain object"
      );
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
  return evaluate({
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

const validateOracleHeader = (
  raw: unknown,
  allowedTopKeys: ReadonlySet<string>
):
  | { readonly ok: false; readonly verdict: CrossTargetOracleVerdict }
  | {
      readonly ok: true;
      readonly raw: Record<string, unknown>;
      readonly seamId: string;
      readonly seed: SeamSeed;
      readonly caseId: string;
      readonly rawDeclared: ReadonlyArray<unknown>;
    } => {
  if (!isPlainRecord(raw))
    return {
      ok: false,
      verdict: crossTargetSchemaOps.refuseInput(
        "<input>",
        "cross-target oracle input must be a plain object"
      ),
    };
  const seamIdRaw = Rec.has(raw, "seamId") ? raw["seamId"] : undefined;
  const seamId = isNonBlankWellFormed(seamIdRaw) ? seamIdRaw : "<input>";
  for (const k of Rec.keys(raw)) {
    if (!allowedTopKeys.has(k))
      return {
        ok: false,
        verdict: crossTargetSchemaOps.refuseInput(
          seamId,
          `unknown property ${k} on oracle input`
        ),
      };
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== CROSS_TARGET_ORACLE_SCHEMA_VERSION
  )
    return {
      ok: false,
      verdict: crossTargetSchemaOps.refuseInput(
        seamId,
        `schemaVersion must equal ${CROSS_TARGET_ORACLE_SCHEMA_VERSION}`
      ),
    };
  if (!isNonBlankWellFormed(seamIdRaw))
    return {
      ok: false,
      verdict: crossTargetSchemaOps.refuseInput(
        seamId,
        "seamId must be a non-blank well-formed string"
      ),
    };
  const seedRaw = Rec.has(raw, "seed") ? raw["seed"] : undefined;
  if (seedRaw !== undefined && !isSafeSeed(seedRaw))
    return {
      ok: false,
      verdict: crossTargetSchemaOps.refuseInput(
        seamId,
        "seed must be a safe integer (not -0) or non-blank string"
      ),
    };
  const seed: SeamSeed = isSafeSeed(seedRaw) ? seedRaw : 0;
  const caseIdRaw = Rec.has(raw, "caseId") ? raw["caseId"] : undefined;
  if (caseIdRaw !== undefined && !isNonBlankWellFormed(caseIdRaw))
    return {
      ok: false,
      verdict: crossTargetSchemaOps.refuseInput(
        seamId,
        "caseId must be a non-blank well-formed string"
      ),
    };
  const caseId = isNonBlankWellFormed(caseIdRaw) ? caseIdRaw : seamId;
  const rawDeclared = Rec.has(raw, "declaredTargets")
    ? raw["declaredTargets"]
    : undefined;
  if (!Arr.isArray(rawDeclared))
    return {
      ok: false,
      verdict: crossTargetSchemaOps.refuseInput(
        seamId,
        "declaredTargets must be an array"
      ),
    };
  return { ok: true, raw, seamId, seed, caseId, rawDeclared };
};

const compareEventsDiff = (i: {
  readonly left: ValidatedTrace;
  readonly right: ValidatedTrace;
  readonly stepIndex: number;
  readonly ls: ValidatedStep;
  readonly rs: ValidatedStep;
  readonly policy: SeamFloatPolicy;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly violations: Array<CrossTargetOracleFinding>;
}): CrossTargetMismatchWitness | null => {
  const {
    left,
    right,
    stepIndex,
    ls,
    rs,
    policy,
    seed,
    caseId,
    violations,
  } = i;
  const eventsDiff = compareSeamValues({
    left: ls.events,
    right: rs.events,
    policy,
    rootPath: "events",
  });
  if (eventsDiff === undefined) return null;
  violations.push({
    code: "trace-divergence",
    target: `${left.target}::${right.target}`,
    stepIndex,
    fieldPath: eventsDiff.path,
    message: eventsDiff.message,
  });
  return crossTargetSchemaOps.makeWitness({
    leftTarget: left.target,
    rightTarget: right.target,
    stepIndex,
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
};

const validateDeclaredTargetList = (
  rawDeclared: ReadonlyArray<unknown>,
  violations: Array<CrossTargetOracleFinding>
) => {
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
  return { declaredSet, declaredTargets };
};

const validateEndpointCheckConfig = (i: {
  readonly raw: Record<string, unknown>;
  readonly name: string;
  readonly fieldPath: string;
  readonly allowedKeys: ReadonlySet<string>;
  readonly violations: Array<CrossTargetOracleFinding>;
}):
  | { readonly ok: false }
  | { readonly ok: true; readonly limit: number; readonly eps: number } => {
  const { raw, name, fieldPath, allowedKeys, violations } = i;
  let badKey = false;
  for (const k of Rec.keys(raw)) {
    if (!allowedKeys.has(k)) {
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
    return { ok: false };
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
    return { ok: false };
  }
  if (badKey) return { ok: false };
  return { ok: true, limit, eps: epsRaw ?? 0 };
};

export const crossTargetCompareOps = {
  compareStepTickActionsState,
  compareEventsDiff,
  validateOracleHeader,
  validateDeclaredTargetList,
  validateEndpointCheckConfig,
  parseOracleOptions,
  runOracle,
};
