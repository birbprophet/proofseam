import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import { crossTargetCompareOps } from "./cross-target-oracle-compare.ts";
import {
  ALLOWED_ENDPOINT_CHECK_KEYS,
  ALLOWED_MIN_ENTITIES_CHECK_KEYS,
  ALLOWED_STEP_KEYS,
  ALLOWED_TOP_KEYS,
  ALLOWED_TRACE_KEYS,
  CROSS_TARGET_ORACLE_SCHEMA_VERSION,
  CrossTargetBoundaryCheck,
  CrossTargetComparisonTopology,
  CrossTargetMismatchPhase,
  CrossTargetMismatchWitness,
  CrossTargetOracleFinding,
  CrossTargetOracleInput,
  CrossTargetOracleVerdict,
  CrossTargetPair,
  type CrossTargetRunner,
  crossTargetSchemaOps,
  CrossTargetStatus,
  CrossTargetStep,
  CrossTargetTrace,
  CrossTargetViolationCode,
  type RunCrossTargetOracleInput,
  STANDARD_SEAM_TARGETS,
  VALID_STATUSES,
  type ValidatedStep,
  type ValidatedTrace,
} from "./cross-target-oracle-schema.ts";
import {
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafePos,
  type SeamFloatPolicy,
  type SeamSeed,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { reviveTraceJson } from "./transcript.ts";

export {
  CROSS_TARGET_ORACLE_SCHEMA_VERSION,
  CrossTargetBoundaryCheck,
  CrossTargetComparisonTopology,
  CrossTargetMismatchPhase,
  CrossTargetMismatchWitness,
  CrossTargetOracleFinding,
  CrossTargetOracleInput,
  CrossTargetOracleVerdict,
  CrossTargetPair,
  type CrossTargetRunner,
  CrossTargetStatus,
  CrossTargetStep,
  CrossTargetTrace,
  CrossTargetViolationCode,
  type RunCrossTargetOracleInput,
  STANDARD_SEAM_TARGETS,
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
    const pathTokens = crossTargetSchemaOps.parsePathTokens(fieldPath);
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
      const cfg = crossTargetCompareOps.validateEndpointCheckConfig({
        raw,
        name,
        fieldPath,
        allowedKeys: ALLOWED_ENDPOINT_CHECK_KEYS,
        violations,
      });
      if (!cfg.ok || referenceTrace === undefined) continue;
      const { limit, eps } = cfg;
      let hitNeg = false;
      let hitPos = false;
      for (const step of referenceTrace.steps) {
        for (const val of crossTargetSchemaOps.resolvePathValues(
          step,
          pathTokens
        )) {
          if (typeof val !== "number" || !Number.isFinite(val)) continue;
          if (Math.abs(val - -limit) <= eps) hitNeg = true;
          if (Math.abs(val - limit) <= eps) hitPos = true;
        }
      }
      if (!hitNeg || !hitPos) {
        const missing = crossTargetSchemaOps.formatMissingEndpoints(
          hitNeg,
          hitPos,
          limit
        );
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
        for (const val of crossTargetSchemaOps.resolvePathValues(
          step,
          pathTokens
        )) {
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
    return crossTargetSchemaOps.makeWitness({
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
    const preEvents = crossTargetCompareOps.compareStepTickActionsState({
      left,
      right,
      stepIndex: i,
      ls,
      rs,
      policy,
      seed,
      caseId,
      violations,
    });
    if (preEvents !== null) return preEvents;
    if (ls.events.length !== rs.events.length) {
      const message = `event count mismatch at step ${String(i)}: ${left.target}=${String(ls.events.length)} vs ${right.target}=${String(rs.events.length)}`;
      violations.push({
        code: "event-count-mismatch",
        target: `${left.target}::${right.target}`,
        stepIndex: i,
        fieldPath: "events.length",
        message,
      });
      return crossTargetSchemaOps.makeWitness({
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
    const evMismatch = crossTargetCompareOps.compareEventsDiff({
      left,
      right,
      stepIndex: i,
      ls,
      rs,
      policy,
      seed,
      caseId,
      violations,
    });
    if (evMismatch !== null) return evMismatch;
  }
  return null;
};

export const evaluateCrossTargetOracle = (
  rawInput: unknown
): CrossTargetOracleVerdict => {
  const header = crossTargetCompareOps.validateOracleHeader(
    rawInput,
    ALLOWED_TOP_KEYS
  );
  if (!header.ok) return header.verdict;
  const { raw, seamId, seed, caseId, rawDeclared } = header;

  const violations: Array<CrossTargetOracleFinding> = [];
  const { declaredSet, declaredTargets } =
    crossTargetCompareOps.validateDeclaredTargetList(rawDeclared, violations);
  if (declaredTargets.length < 2) {
    violations.push({
      code: "insufficient-targets",
      target: "declaredTargets",
      message: `cross-target oracle requires at least 2 distinct declared targets (got ${String(declaredTargets.length)})`,
    });
  }

  const {
    referenceTarget,
    minSteps,
    requireMonotonicTicks,
    topology,
    policy,
  } = crossTargetCompareOps.parseOracleOptions({
    raw,
    declaredTargets,
    declaredSet,
    violations,
  });

  const rawTraces = Rec.has(raw, "traces") ? raw["traces"] : undefined;
  if (!Arr.isArray(rawTraces)) {
    violations.push({
      code: "invalid-input",
      target: "traces",
      message: "traces must be an array",
    });
    return crossTargetSchemaOps.buildVerdict({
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

  return crossTargetSchemaOps.buildVerdict({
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
    return crossTargetSchemaOps.refuseInput("<input>", parsed.failure.message);
  return evaluateCrossTargetOracle(reviveTraceJson(parsed.success));
};

export const runCrossTargetOracle = (
  input: RunCrossTargetOracleInput
): CrossTargetOracleVerdict =>
  crossTargetCompareOps.runOracle(input, evaluateCrossTargetOracle);
