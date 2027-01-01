import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { revertPersistenceCheckOps as checkOps } from "./revert-persistence-seam-checks.ts";
import { revertPersistenceParseOps as parseOps } from "./revert-persistence-seam-parse.ts";
import {
  type CircuitBreakerPolicy,
  type CircuitBreakerState,
  INPUT_CTX,
  MANDATORY_GUARDED_ACTIONS,
  MAX_DRAWDOWN_BPS,
  type ParsedPolicy,
  type ParsedState,
  type RevertPersistenceActionKind,
  type RevertPersistenceFinding,
  RevertPersistenceSeamInput,
  type RevertPersistenceVerdict,
  type StepContext,
  type ThresholdComparison,
} from "./revert-persistence-seam-schema.ts";
import { parseStrictJson } from "./strict-json.ts";
import { strict } from "./text.ts";

export {
  CircuitBreakerPolicy,
  CircuitBreakerState,
  CircuitBreakerThresholdRule,
  decodeRevertPersistenceSeamInput,
  MANDATORY_GUARDED_ACTIONS,
  REVERT_PERSISTENCE_SCHEMA_VERSION,
  RevertPersistenceActionKind,
  RevertPersistenceFinding,
  RevertPersistenceSeamInput,
  RevertPersistenceStep,
  RevertPersistenceTxOutcome,
  RevertPersistenceVerdict,
  RevertPersistenceViolationCode,
  ThresholdComparison,
} from "./revert-persistence-seam-schema.ts";

const refuseInput = (
  seamId: string,
  findings: ReadonlyArray<RevertPersistenceFinding>
): RevertPersistenceVerdict =>
  parseOps.buildVerdict({
    seamId,
    evaluatedSteps: 0,
    breachCount: 0,
    persistedTripCount: 0,
    rolledBackTripCount: 0,
    finalHalted: false,
    finalState: null,
    findings,
  });

const parsePolicy = (
  raw: CircuitBreakerPolicy,
  push: (f: RevertPersistenceFinding) => void
): ParsedPolicy => {
  const breachComparison: ThresholdComparison = raw.breachComparison ?? "gte";
  const guardedList = raw.guardedActions ?? MANDATORY_GUARDED_ACTIONS;
  const declaredGuardedActions = checkOps.collectDeclaredGuardedActions(
    guardedList,
    push
  );
  for (const action of MANDATORY_GUARDED_ACTIONS) {
    if (!declaredGuardedActions.has(action))
      push({
        ...INPUT_CTX,
        field: "policy.guardedActions",
        expected: `mandatory guarded action ${action}`,
        actual: "<missing>",
        code: "invalid-policy",
        message: `Mandatory guarded action ${action} cannot be dropped by policy.guardedActions`,
      });
  }
  const guardedActions = new Set<RevertPersistenceActionKind>([
    ...MANDATORY_GUARDED_ACTIONS,
    ...declaredGuardedActions,
  ]);
  const { additionalThresholds, allowAuthorizedReset, resetAuthorities } =
    checkOps.parsePolicyThresholdsAndAuthorities(
      raw.additionalThresholds ?? [],
      raw.allowAuthorizedReset ?? false,
      raw.resetAuthorities ?? [],
      breachComparison,
      push
    );
  return {
    maxDrawdownBps: raw.maxDrawdownBps,
    breachComparison,
    guardedActions,
    additionalThresholds,
    allowAuthorizedReset,
    resetAuthorities,
    resetCooldownSlots: raw.resetCooldownSlots ?? 0,
    resetCooldownMs: raw.resetCooldownMs ?? 0,
    allowPeakRebaseOnReset: raw.allowPeakRebaseOnReset ?? false,
  };
};

const isDrawdownBreached = (
  peakEquity: bigint,
  currentEquity: bigint,
  maxDrawdownBps: number,
  comparison: ThresholdComparison
): boolean => {
  if (peakEquity === 0n || currentEquity >= peakEquity) return false;
  const loss = peakEquity - currentEquity;
  const lhs = loss * BigInt(MAX_DRAWDOWN_BPS);
  const rhs = BigInt(maxDrawdownBps) * peakEquity;
  return comparison === "gt" ? lhs > rhs : lhs >= rhs;
};

const statesEqual = (left: ParsedState, right: ParsedState): boolean =>
  parseOps.stateCanonical(left) === parseOps.stateCanonical(right);

const evaluateDecoded = (
  input: RevertPersistenceSeamInput
): RevertPersistenceVerdict => {
  const findings: Array<RevertPersistenceFinding> = [];
  const push = (f: RevertPersistenceFinding): void => {
    findings.push(f);
  };

  const policy = parsePolicy(input.policy, push);
  const initial = parseOps.parseState(
    input.initialState,
    INPUT_CTX,
    "initialState",
    push
  );
  checkOps.checkEmptySteps(input.steps.length, push);

  if (initial === undefined)
    return parseOps.buildVerdict({
      seamId: input.seamId,
      evaluatedSteps: 0,
      breachCount: 0,
      persistedTripCount: 0,
      rolledBackTripCount: 0,
      finalHalted: input.initialState.halted,
      finalState: input.initialState,
      findings,
    });

  const initMetricsBreached = parseOps.checkThresholdMetrics(
    initial.metrics,
    policy.additionalThresholds,
    INPUT_CTX,
    "initialState.metrics",
    true,
    push
  );
  const initDrawdownBreached = isDrawdownBreached(
    initial.peakEquity,
    initial.currentEquity,
    policy.maxDrawdownBps,
    policy.breachComparison
  );
  let latchedBreach = initial.halted;
  if (!initial.halted && (initDrawdownBreached || initMetricsBreached)) {
    latchedBreach = true;
    push({
      ...INPUT_CTX,
      field: "initialState.halted",
      expected: "true",
      actual: "false",
      code: "initial-state-unhalted-breach",
      message:
        "Initial state already breaches circuit-breaker threshold with halted=false",
    });
  }

  let prevState = initial;
  let prevSlot = initial.trippedAtSlot ?? 0;
  let prevTimestampMs = initial.trippedAtTimestampMs ?? 0;
  let hasPrevStep = false;
  let breachCount = 0;
  let persistedTripCount = 0;
  let rolledBackTripCount = 0;
  let finalRaw: CircuitBreakerState = input.initialState;
  let finalHalted = initial.halted;
  const seenTxIds = new Set<string>();

  for (let stepIndex = 0; stepIndex < input.steps.length; stepIndex += 1) {
    const step = input.steps[stepIndex];
    if (step === undefined) continue;
    const ctx: StepContext = {
      stepIndex,
      slot: step.slot,
      timestampMs: step.timestampMs,
      txId: step.txId,
      action: step.kind,
      txOutcome: step.txOutcome,
    };

    checkOps.checkStepOrdering({
      step,
      stepIndex,
      ctx,
      initial,
      seenTxIds,
      hasPrevStep,
      prevSlot,
      prevTimestampMs,
      push,
    });
    prevSlot = step.slot;
    prevTimestampMs = step.timestampMs;
    hasPrevStep = true;

    const pre = parseOps.parseState(step.preState, ctx, "preState", push);
    const post = parseOps.parseState(step.postState, ctx, "postState", push);
    const evaluatedEquity =
      step.evaluatedEquity === undefined
        ? undefined
        : parseOps.parseUint128(
            step.evaluatedEquity,
            ctx,
            "evaluatedEquity",
            push
          );
    const evaluatedMetrics = parseOps.parseMetricsMap(
      step.evaluatedMetrics,
      ctx,
      "evaluatedMetrics",
      push
    );

    if (pre === undefined || post === undefined) {
      finalRaw = step.postState;
      finalHalted = step.postState.halted;
      continue;
    }

    if (!statesEqual(prevState, pre))
      push({
        ...ctx,
        field: "preState",
        expected: parseOps.stateCanonical(prevState),
        actual: parseOps.stateCanonical(pre),
        code: "state-continuity-violation",
        message: `Step ${String(stepIndex)} preState does not match prior persisted state`,
      });

    const evidenceRequired =
      step.kind !== "tripBreaker" &&
      !(pre.halted && step.txOutcome === "reverted");
    if (evidenceRequired && step.evaluatedEquity === undefined)
      push({
        ...ctx,
        field: "evaluatedEquity",
        expected: "evaluated equity evidence",
        actual: "<missing>",
        code: "missing-evaluation-evidence",
        message: `Risk-evaluating ${step.kind} step omitted evaluatedEquity, so its breach outcome cannot be checked`,
      });

    const preMetricsBreached = parseOps.checkThresholdMetrics(
      pre.metrics,
      policy.additionalThresholds,
      ctx,
      "preState.metrics",
      true,
      push
    );
    const postMetricsBreached = parseOps.checkThresholdMetrics(
      post.metrics,
      policy.additionalThresholds,
      ctx,
      "postState.metrics",
      true,
      push
    );
    const evalMetricsBreached = parseOps.checkThresholdMetrics(
      evaluatedMetrics,
      policy.additionalThresholds,
      ctx,
      "evaluatedMetrics",
      evidenceRequired,
      push
    );

    const isAuthorizedPeakRebase =
      step.kind === "resetBreaker" &&
      step.txOutcome === "committed" &&
      policy.allowAuthorizedReset &&
      policy.resetAuthorities.has(step.actor) &&
      policy.allowPeakRebaseOnReset &&
      step.rebasePeakEquity === true;
    const effectivePeak =
      isAuthorizedPeakRebase || post.peakEquity > pre.peakEquity
        ? post.peakEquity
        : pre.peakEquity;
    const preDrawdownBreached = isDrawdownBreached(
      pre.peakEquity,
      pre.currentEquity,
      policy.maxDrawdownBps,
      policy.breachComparison
    );
    const postDrawdownBreached = isDrawdownBreached(
      post.peakEquity,
      post.currentEquity,
      policy.maxDrawdownBps,
      policy.breachComparison
    );
    const evalDrawdownBreached =
      evaluatedEquity !== undefined &&
      isDrawdownBreached(
        effectivePeak,
        evaluatedEquity,
        policy.maxDrawdownBps,
        policy.breachComparison
      );

    const stepBreached =
      step.breachObserved ||
      preDrawdownBreached ||
      postDrawdownBreached ||
      evalDrawdownBreached ||
      preMetricsBreached ||
      postMetricsBreached ||
      evalMetricsBreached;

    if (stepBreached) breachCount += 1;

    const isGuarded = policy.guardedActions.has(step.kind);
    const wasLatchedBeforeStep = latchedBreach;

    if (post.peakEquity < pre.peakEquity) {
      if (!isAuthorizedPeakRebase)
        push({
          ...ctx,
          field: "postState.peakEquity",
          expected: `>= ${pre.peakEquity.toString()}`,
          actual: post.peakEquity.toString(),
          code: "peak-equity-regression",
          message: `High-water mark peakEquity decreased from ${pre.peakEquity.toString()} to ${post.peakEquity.toString()}`,
        });
    }

    if (step.txOutcome === "reverted") {
      if (step.actionExecuted)
        push({
          ...ctx,
          field: "actionExecuted",
          expected: "false",
          actual: "true",
          code: "reverted-action-executed",
          message: "Reverted transaction cannot report actionExecuted=true",
        });

      if (!statesEqual(pre, post))
        push({
          ...ctx,
          field: "postState",
          expected: parseOps.stateCanonical(pre),
          actual: parseOps.stateCanonical(post),
          code: "reverted-state-mutation",
          message:
            "Reverted transaction must roll back postState identically to preState",
        });

      checkOps.checkRevertedBreakerClear(pre, post, ctx, push);

      if (
        !pre.halted &&
        (step.attemptedTrip || stepBreached || step.kind === "tripBreaker")
      ) {
        rolledBackTripCount += 1;
        latchedBreach = true;
        push({
          ...ctx,
          field: "postState.halted",
          expected: "committed-trip with persisted halted=true",
          actual: `txOutcome=reverted,postState.halted=${String(post.halted)}`,
          code: "trip-rolled-back-on-revert",
          message:
            "Circuit-breaker trip was rolled back inside an atomic transaction revert",
        });
        if (stepBreached)
          push({
            ...ctx,
            field: "postState.halted",
            expected: "true (persisted across boundary)",
            actual: String(post.halted),
            code: "breach-unpersisted",
            message:
              "Threshold breach left circuit breaker unpersisted after revert",
          });
      }
    } else if (step.txOutcome === "committed-trip") {
      checkOps.checkCommittedTripResetKind(step, ctx, push);

      if (step.actionExecuted)
        push({
          ...ctx,
          field: "actionExecuted",
          expected: "false",
          actual: "true",
          code: "trip-executed-guarded-action",
          message:
            "Committed circuit-breaker trip must halt without executing the action",
        });

      if (!post.halted) {
        latchedBreach = true;
        push({
          ...ctx,
          field: "postState.halted",
          expected: "true",
          actual: "false",
          code: "breach-unpersisted",
          message: "committed-trip transaction failed to persist halted=true",
        });
      } else {
        persistedTripCount += checkOps.checkCommittedTripHalted({
          step,
          pre,
          post,
          stepBreached,
          ctx,
          push,
        });
        latchedBreach = true;
      }
    } else if (step.kind === "resetBreaker") {
      let resetValid = true;
      if (
        !policy.allowAuthorizedReset ||
        !policy.resetAuthorities.has(step.actor)
      ) {
        resetValid = false;
        push({
          ...ctx,
          field: "actor",
          expected: policy.allowAuthorizedReset
            ? "declared reset authority"
            : "resets disabled by policy",
          actual: step.actor,
          code: "unauthorized-breaker-reset",
          message: `Actor ${step.actor} is not authorized to reset circuit breaker`,
        });
      }
      if (
        !checkOps.checkResetStateTransition({
          step,
          pre,
          post,
          resetCooldownMs: policy.resetCooldownMs,
          ctx,
          push,
        })
      )
        resetValid = false;
      if (
        pre.trippedAtSlot !== undefined &&
        step.slot - pre.trippedAtSlot < policy.resetCooldownSlots
      ) {
        resetValid = false;
        push({
          ...ctx,
          field: "slot",
          expected: `>= ${String(pre.trippedAtSlot + policy.resetCooldownSlots)}`,
          actual: String(step.slot),
          code: "premature-breaker-reset",
          message: "resetBreaker occurred before resetCooldownSlots elapsed",
        });
      }
      if (
        postDrawdownBreached ||
        postMetricsBreached ||
        evalDrawdownBreached ||
        evalMetricsBreached ||
        step.breachObserved
      ) {
        resetValid = false;
        push({
          ...ctx,
          field: "postState.currentEquity",
          expected: "post-reset state strictly within safety thresholds",
          actual: post.currentEquity.toString(),
          code: "reset-while-breached",
          message:
            "Cannot reset circuit breaker while safety threshold remains breached",
        });
      }
      if (resetValid) latchedBreach = false;
    } else {
      if (
        checkOps.checkCommittedNonResetMetadata({
          step,
          pre,
          post,
          isGuarded,
          ctx,
          push,
        })
      )
        latchedBreach = true;

      if (pre.halted && !post.halted)
        push({
          ...ctx,
          field: "postState.halted",
          expected: "true",
          actual: "false",
          code: "silent-breaker-clear",
          message: `Non-reset ${step.kind} transaction silently cleared halted breaker`,
        });

      if (pre.halted && isGuarded)
        push({
          ...ctx,
          field: "actionExecuted",
          expected: "reverted or committed-trip with actionExecuted=false",
          actual: `txOutcome=committed,actionExecuted=${String(step.actionExecuted)}`,
          code: "action-allowed-while-halted",
          message: `Guarded action ${step.kind} committed while circuit breaker was halted`,
        });

      if (stepBreached) {
        latchedBreach = true;
        if (!post.halted)
          push({
            ...ctx,
            field: "postState.halted",
            expected: "true",
            actual: "false",
            code: "breach-unpersisted",
            message: `Threshold breach during ${step.kind} left postState.halted=false`,
          });
        if (step.actionExecuted && isGuarded)
          push({
            ...ctx,
            field: "actionExecuted",
            expected: "false",
            actual: "true",
            code: "action-executed-on-breach",
            message: `Guarded action ${step.kind} executed despite safety threshold breach`,
          });
      } else if (checkOps.checkUnpersistedAttemptedTrip(step, post, ctx, push))
        latchedBreach = true;

      if (wasLatchedBeforeStep && isGuarded)
        push({
          ...ctx,
          field: "kind",
          expected: "blocked until authorized reset",
          actual: `${step.kind} (actionExecuted=${String(step.actionExecuted)})`,
          code: "subsequent-action-past-breach",
          message: `Subsequent guarded action ${step.kind} was allowed past an uncleared breach`,
        });
    }

    checkOps.checkPostStepChecks({
      step,
      pre,
      post,
      isGuarded,
      wasLatchedBeforeStep,
      ctx,
      push,
    });

    prevState = post;
    finalRaw = step.postState;
    finalHalted = post.halted;
  }

  return parseOps.buildVerdict({
    seamId: input.seamId,
    evaluatedSteps: input.steps.length,
    breachCount,
    persistedTripCount,
    rolledBackTripCount,
    finalHalted,
    finalState: finalRaw,
    findings,
  });
};

const evaluateUnknownRevertPersistence = (
  raw: unknown
): RevertPersistenceVerdict => {
  const missing = parseOps.checkMissingRequiredFields(raw);
  if (missing.findings.length > 0)
    return refuseInput(missing.seamId, missing.findings);
  const decoded = S.decodeUnknownResult(RevertPersistenceSeamInput)(
    raw,
    strict
  );
  if (Result.isFailure(decoded))
    return refuseInput(missing.seamId, [
      {
        ...INPUT_CTX,
        field: "<input>",
        expected: "valid RevertPersistenceSeamInput",
        actual: decoded.failure.message,
        code: "invalid-input",
        message: `Invalid revert-persistence seam input: ${decoded.failure.message}`,
      },
    ]);
  return evaluateDecoded(decoded.success);
};

export const evaluateRevertPersistenceSeam = (
  input: RevertPersistenceSeamInput
): RevertPersistenceVerdict => evaluateUnknownRevertPersistence(input);

export const evaluateRevertPersistenceSeamJson = (
  raw: string
): RevertPersistenceVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseInput("<input>", [
      {
        ...INPUT_CTX,
        field: "<json>",
        expected: "strict RFC 8259 JSON",
        actual: parsed.failure.message,
        code: "invalid-input",
        message: parsed.failure.message,
      },
    ]);
  return evaluateUnknownRevertPersistence(parsed.success);
};
