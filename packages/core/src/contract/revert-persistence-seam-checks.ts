import { canonicalJson } from "./receipt.ts";
import { revertPersistenceParseOps } from "./revert-persistence-seam-parse.ts";
import {
  type CircuitBreakerThresholdRule,
  INPUT_CTX,
  type ParsedState,
  type ParsedThresholdRule,
  type RevertPersistenceActionKind,
  type RevertPersistenceFinding,
  type RevertPersistenceStep,
  type StepContext,
  type ThresholdComparison,
} from "./revert-persistence-seam-schema.ts";

const collectDeclaredGuardedActions = (
  guardedList: ReadonlyArray<RevertPersistenceActionKind>,
  push: (f: RevertPersistenceFinding) => void
): Set<RevertPersistenceActionKind> => {
  const declaredGuardedActions = new Set<RevertPersistenceActionKind>();
  for (const action of guardedList) {
    if (action === "tripBreaker" || action === "resetBreaker") {
      push({
        ...INPUT_CTX,
        field: "policy.guardedActions",
        expected: "operational actions excluding tripBreaker and resetBreaker",
        actual: action,
        code: "invalid-policy",
        message: `Control action ${action} cannot appear in policy.guardedActions`,
      });
      continue;
    }
    if (declaredGuardedActions.has(action)) {
      push({
        ...INPUT_CTX,
        field: "policy.guardedActions",
        expected: "unique guarded actions",
        actual: action,
        code: "invalid-policy",
        message: `Duplicate guarded action ${action} in policy.guardedActions`,
      });
      continue;
    }
    declaredGuardedActions.add(action);
  }
  return declaredGuardedActions;
};

const parsePolicyThresholdsAndAuthorities = (
  rawAdditionalThresholds: ReadonlyArray<CircuitBreakerThresholdRule>,
  allowAuthorizedReset: boolean,
  rawResetAuthorities: ReadonlyArray<string>,
  breachComparison: ThresholdComparison,
  push: (f: RevertPersistenceFinding) => void
): {
  readonly additionalThresholds: ReadonlyArray<ParsedThresholdRule>;
  readonly allowAuthorizedReset: boolean;
  readonly resetAuthorities: ReadonlySet<string>;
} => {
  const additionalThresholds: Array<ParsedThresholdRule> = [];
  const seenMetrics = new Set<string>();
  for (const rule of rawAdditionalThresholds) {
    if (seenMetrics.has(rule.metric)) {
      push({
        ...INPUT_CTX,
        field: `policy.additionalThresholds.${rule.metric}`,
        expected: "unique metric rule",
        actual: rule.metric,
        code: "duplicate-threshold-metric",
        message: `Duplicate additional threshold metric ${rule.metric}`,
      });
      continue;
    }
    seenMetrics.add(rule.metric);
    const maxVal = revertPersistenceParseOps.parseUint128(
      rule.maxValue,
      INPUT_CTX,
      `policy.additionalThresholds.${rule.metric}.maxValue`,
      push
    );
    if (maxVal !== undefined)
      additionalThresholds.push({
        metric: rule.metric,
        maxValue: maxVal,
        comparison: rule.comparison ?? breachComparison,
      });
  }
  const resetAuthorities = new Set<string>();
  for (const authority of rawResetAuthorities) {
    if (resetAuthorities.has(authority)) {
      push({
        ...INPUT_CTX,
        field: "policy.resetAuthorities",
        expected: "unique reset authority identities",
        actual: authority,
        code: "invalid-policy",
        message: `Duplicate reset authority ${authority} in policy.resetAuthorities`,
      });
      continue;
    }
    resetAuthorities.add(authority);
  }
  if (allowAuthorizedReset && resetAuthorities.size === 0)
    push({
      ...INPUT_CTX,
      field: "policy.resetAuthorities",
      expected: "non-empty resetAuthorities when allowAuthorizedReset is true",
      actual: "[]",
      code: "invalid-policy",
      message:
        "allowAuthorizedReset requires at least one declared reset authority",
    });
  return { additionalThresholds, allowAuthorizedReset, resetAuthorities };
};

const checkStepOrdering = (args: {
  readonly step: RevertPersistenceStep;
  readonly stepIndex: number;
  readonly ctx: StepContext;
  readonly initial: ParsedState;
  readonly seenTxIds: Set<string>;
  readonly hasPrevStep: boolean;
  readonly prevSlot: number;
  readonly prevTimestampMs: number;
  readonly push: (f: RevertPersistenceFinding) => void;
}): void => {
  const { step, stepIndex, ctx, initial, seenTxIds, push } = args;
  if (seenTxIds.has(step.txId))
    push({
      ...ctx,
      field: "txId",
      expected: "unique transaction identifier",
      actual: step.txId,
      code: "duplicate-tx-id",
      message: `Duplicate transaction id ${step.txId} at step ${String(stepIndex)}`,
    });
  else seenTxIds.add(step.txId);

  if (args.hasPrevStep) {
    if (step.slot < args.prevSlot)
      push({
        ...ctx,
        field: "slot",
        expected: `>= ${String(args.prevSlot)}`,
        actual: String(step.slot),
        code: "non-monotonic-slot",
        message: `Slot regressed from ${String(args.prevSlot)} to ${String(step.slot)}`,
      });
    if (step.timestampMs < args.prevTimestampMs)
      push({
        ...ctx,
        field: "timestampMs",
        expected: `>= ${String(args.prevTimestampMs)}`,
        actual: String(step.timestampMs),
        code: "non-monotonic-timestamp",
        message: `Timestamp regressed from ${String(args.prevTimestampMs)} to ${String(step.timestampMs)}`,
      });
  } else {
    if (
      initial.trippedAtSlot !== undefined &&
      step.slot < initial.trippedAtSlot
    )
      push({
        ...ctx,
        field: "slot",
        expected: `>= ${String(initial.trippedAtSlot)}`,
        actual: String(step.slot),
        code: "non-monotonic-slot",
        message: `First step slot ${String(step.slot)} precedes initial trippedAtSlot ${String(initial.trippedAtSlot)}`,
      });
    if (
      initial.trippedAtTimestampMs !== undefined &&
      step.timestampMs < initial.trippedAtTimestampMs
    )
      push({
        ...ctx,
        field: "timestampMs",
        expected: `>= ${String(initial.trippedAtTimestampMs)}`,
        actual: String(step.timestampMs),
        code: "non-monotonic-timestamp",
        message: `First step timestampMs ${String(step.timestampMs)} precedes initial trippedAtTimestampMs ${String(initial.trippedAtTimestampMs)}`,
      });
  }
};

const checkCommittedTripHalted = (args: {
  readonly step: RevertPersistenceStep;
  readonly pre: ParsedState;
  readonly post: ParsedState;
  readonly stepBreached: boolean;
  readonly ctx: StepContext;
  readonly push: (f: RevertPersistenceFinding) => void;
}): number => {
  const { step, pre, post, stepBreached, ctx, push } = args;
  if (!pre.halted) {
    if (post.tripCount !== pre.tripCount + 1)
      push({
        ...ctx,
        field: "postState.tripCount",
        expected: String(pre.tripCount + 1),
        actual: String(post.tripCount),
        code: "trip-counter-regression",
        message:
          "Initial committed-trip transition must increment tripCount by exactly 1",
      });
    if (post.trippedAtSlot !== step.slot)
      push({
        ...ctx,
        field: "postState.trippedAtSlot",
        expected: String(step.slot),
        actual: String(post.trippedAtSlot ?? "<missing>"),
        code: "trip-metadata-mismatch",
        message:
          "Committed trip trippedAtSlot does not match tripping step slot",
      });
    if (post.trippedAtTimestampMs !== step.timestampMs)
      push({
        ...ctx,
        field: "postState.trippedAtTimestampMs",
        expected: String(step.timestampMs),
        actual: String(post.trippedAtTimestampMs ?? "<missing>"),
        code: "trip-metadata-mismatch",
        message:
          "Committed trip trippedAtTimestampMs does not match tripping step timestampMs",
      });
    if (!stepBreached && !step.attemptedTrip && step.kind !== "tripBreaker")
      push({
        ...ctx,
        field: "txOutcome",
        expected: "attemptedTrip=true, breachObserved=true, or tripBreaker",
        actual: "committed-trip without trip trigger",
        code: "unclassified-trip-outcome",
        message:
          "committed-trip transition requires a breach, attemptedTrip, or tripBreaker action",
      });
    return 1;
  }
  if (post.tripCount > pre.tripCount + 1) {
    push({
      ...ctx,
      field: "postState.tripCount",
      expected: `${String(pre.tripCount)} or ${String(pre.tripCount + 1)}`,
      actual: String(post.tripCount),
      code: "trip-counter-regression",
      message: "Repeated committed-trip incremented tripCount by more than 1",
    });
    return 0;
  }
  if (post.tripCount === pre.tripCount) {
    if (
      post.trippedAtSlot !== pre.trippedAtSlot ||
      post.trippedAtTimestampMs !== pre.trippedAtTimestampMs ||
      post.tripReason !== pre.tripReason
    )
      push({
        ...ctx,
        field: "postState.trippedAtSlot",
        expected: canonicalJson({
          trippedAtSlot: pre.trippedAtSlot ?? null,
          trippedAtTimestampMs: pre.trippedAtTimestampMs ?? null,
          tripReason: pre.tripReason ?? null,
        }),
        actual: canonicalJson({
          trippedAtSlot: post.trippedAtSlot ?? null,
          trippedAtTimestampMs: post.trippedAtTimestampMs ?? null,
          tripReason: post.tripReason ?? null,
        }),
        code: "trip-metadata-mismatch",
        message: "Idempotent committed-trip mutated existing trip metadata",
      });
    return 0;
  }
  if (post.trippedAtSlot !== step.slot)
    push({
      ...ctx,
      field: "postState.trippedAtSlot",
      expected: String(step.slot),
      actual: String(post.trippedAtSlot ?? "<missing>"),
      code: "trip-metadata-mismatch",
      message: "Re-tripped breaker trippedAtSlot does not match step slot",
    });
  if (post.trippedAtTimestampMs !== step.timestampMs)
    push({
      ...ctx,
      field: "postState.trippedAtTimestampMs",
      expected: String(step.timestampMs),
      actual: String(post.trippedAtTimestampMs ?? "<missing>"),
      code: "trip-metadata-mismatch",
      message:
        "Re-tripped breaker trippedAtTimestampMs does not match step timestampMs",
    });
  return 1;
};

const checkResetStateTransition = (args: {
  readonly step: RevertPersistenceStep;
  readonly pre: ParsedState;
  readonly post: ParsedState;
  readonly resetCooldownMs: number;
  readonly ctx: StepContext;
  readonly push: (f: RevertPersistenceFinding) => void;
}): boolean => {
  const { step, pre, post, resetCooldownMs, ctx, push } = args;
  let valid = true;
  if (!pre.halted) {
    valid = false;
    push({
      ...ctx,
      field: "preState.halted",
      expected: "true",
      actual: "false",
      code: "invalid-breaker-reset",
      message: "Cannot reset circuit breaker when preState.halted is false",
    });
  }
  if (post.halted) {
    valid = false;
    push({
      ...ctx,
      field: "postState.halted",
      expected: "false",
      actual: "true",
      code: "invalid-breaker-reset",
      message: "Committed resetBreaker must clear postState.halted to false",
    });
  }
  if (post.tripCount !== pre.tripCount) {
    valid = false;
    push({
      ...ctx,
      field: "postState.tripCount",
      expected: String(pre.tripCount),
      actual: String(post.tripCount),
      code: "trip-counter-regression",
      message: "resetBreaker must preserve historical tripCount",
    });
  }
  if (
    pre.trippedAtTimestampMs !== undefined &&
    step.timestampMs - pre.trippedAtTimestampMs < resetCooldownMs
  ) {
    valid = false;
    push({
      ...ctx,
      field: "timestampMs",
      expected: `>= ${String(pre.trippedAtTimestampMs + resetCooldownMs)}`,
      actual: String(step.timestampMs),
      code: "premature-breaker-reset",
      message: "resetBreaker occurred before resetCooldownMs elapsed",
    });
  }
  return valid;
};

const checkCommittedNonResetMetadata = (args: {
  readonly step: RevertPersistenceStep;
  readonly pre: ParsedState;
  readonly post: ParsedState;
  readonly isGuarded: boolean;
  readonly ctx: StepContext;
  readonly push: (f: RevertPersistenceFinding) => void;
}): boolean => {
  const { step, pre, post, isGuarded, ctx, push } = args;
  let trippedHere = false;
  if (!pre.halted && post.halted) {
    trippedHere = true;
    push({
      ...ctx,
      field: "txOutcome",
      expected: "committed-trip",
      actual: "committed",
      code: "unclassified-trip-outcome",
      message:
        "Breaker trip transition must be recorded with txOutcome=committed-trip",
    });
    if (step.actionExecuted && isGuarded)
      push({
        ...ctx,
        field: "actionExecuted",
        expected: "false",
        actual: "true",
        code: "trip-executed-guarded-action",
        message:
          "Transaction that tripped circuit breaker also executed a guarded action",
      });
  }
  if (!pre.halted && !post.halted && post.tripCount !== pre.tripCount)
    push({
      ...ctx,
      field: "postState.tripCount",
      expected: String(pre.tripCount),
      actual: String(post.tripCount),
      code: "trip-metadata-mismatch",
      message:
        "Non-trip committed step mutated tripCount without persisting halted=true",
    });
  if (pre.halted && post.halted) {
    if (post.tripCount !== pre.tripCount)
      push({
        ...ctx,
        field: "postState.tripCount",
        expected: String(pre.tripCount),
        actual: String(post.tripCount),
        code: "trip-counter-regression",
        message: "Non-trip committed step mutated tripCount while halted",
      });
    if (
      post.trippedAtSlot !== pre.trippedAtSlot ||
      post.trippedAtTimestampMs !== pre.trippedAtTimestampMs ||
      post.tripReason !== pre.tripReason
    )
      push({
        ...ctx,
        field: "postState.trippedAtSlot",
        expected: canonicalJson({
          trippedAtSlot: pre.trippedAtSlot ?? null,
          trippedAtTimestampMs: pre.trippedAtTimestampMs ?? null,
          tripReason: pre.tripReason ?? null,
        }),
        actual: canonicalJson({
          trippedAtSlot: post.trippedAtSlot ?? null,
          trippedAtTimestampMs: post.trippedAtTimestampMs ?? null,
          tripReason: post.tripReason ?? null,
        }),
        code: "trip-metadata-mismatch",
        message:
          "Non-trip committed step mutated persisted trip metadata while halted",
      });
  }
  return trippedHere;
};

const checkPostStepChecks = (args: {
  readonly step: RevertPersistenceStep;
  readonly pre: ParsedState;
  readonly post: ParsedState;
  readonly isGuarded: boolean;
  readonly wasLatchedBeforeStep: boolean;
  readonly ctx: StepContext;
  readonly push: (f: RevertPersistenceFinding) => void;
}): void => {
  const { step, pre, post, isGuarded, wasLatchedBeforeStep, ctx, push } = args;
  if (post.tripCount < pre.tripCount)
    push({
      ...ctx,
      field: "postState.tripCount",
      expected: `>= ${String(pre.tripCount)}`,
      actual: String(post.tripCount),
      code: "trip-counter-regression",
      message: `Circuit-breaker tripCount regressed from ${String(pre.tripCount)} to ${String(post.tripCount)}`,
    });
  if (
    wasLatchedBeforeStep &&
    isGuarded &&
    step.actionExecuted &&
    step.txOutcome !== "committed"
  )
    push({
      ...ctx,
      field: "actionExecuted",
      expected: "false",
      actual: "true",
      code: "subsequent-action-past-breach",
      message: `Subsequent guarded action ${step.kind} executed past an uncleared breach`,
    });
};

const checkRevertedBreakerClear = (
  pre: ParsedState,
  post: ParsedState,
  ctx: StepContext,
  push: (f: RevertPersistenceFinding) => void
): void => {
  if (pre.halted && !post.halted)
    push({
      ...ctx,
      field: "postState.halted",
      expected: "true",
      actual: "false",
      code: "silent-breaker-clear",
      message: "Reverted transaction cleared an already persisted breaker",
    });
};

const checkCommittedTripResetKind = (
  step: RevertPersistenceStep,
  ctx: StepContext,
  push: (f: RevertPersistenceFinding) => void
): void => {
  if (step.kind === "resetBreaker")
    push({
      ...ctx,
      field: "kind",
      expected: "non-reset action for committed-trip",
      actual: "resetBreaker",
      code: "invalid-breaker-reset",
      message: "resetBreaker cannot have txOutcome=committed-trip",
    });
};

const checkUnpersistedAttemptedTrip = (
  step: RevertPersistenceStep,
  post: ParsedState,
  ctx: StepContext,
  push: (f: RevertPersistenceFinding) => void
): boolean => {
  if ((step.attemptedTrip || step.kind === "tripBreaker") && !post.halted) {
    push({
      ...ctx,
      field: "postState.halted",
      expected: "true",
      actual: "false",
      code: "breach-unpersisted",
      message:
        "Step attempted to trip circuit breaker but left postState.halted=false",
    });
    return true;
  }
  return false;
};

const checkEmptySteps = (
  stepsLen: number,
  push: (f: RevertPersistenceFinding) => void
): void => {
  if (stepsLen === 0)
    push({
      ...INPUT_CTX,
      field: "steps",
      expected: "at least 1 execution step",
      actual: "0",
      code: "empty-trace",
      message: "Revert-persistence trace must contain at least one step",
    });
};

export const revertPersistenceCheckOps = {
  collectDeclaredGuardedActions,
  parsePolicyThresholdsAndAuthorities,
  checkStepOrdering,
  checkCommittedTripHalted,
  checkResetStateTransition,
  checkCommittedNonResetMetadata,
  checkPostStepChecks,
  checkRevertedBreakerClear,
  checkCommittedTripResetKind,
  checkUnpersistedAttemptedTrip,
  checkEmptySteps,
};
