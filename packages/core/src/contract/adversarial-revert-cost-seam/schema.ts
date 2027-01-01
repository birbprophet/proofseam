import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { canonicalJson } from "../receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "../seam-value.ts";
import { digestOf, Sha256Digest as H, kit, Nat, Pos } from "../text.ts";

export const ADVERSARIAL_REVERT_COST_SCHEMA_VERSION =
  "adversarial-revert-cost-seam/1" as const;

export const MAX_REVERT_COST_IDENTITIES = 16;
export const MAX_REVERT_COST_EPOCHS = 8;
export const MAX_REVERT_COST_IN_FLIGHT = 32;
export const MAX_REVERT_COST_STEPS = 2000;
export const MAX_REVERT_COST_STATES = 50_000;
export const MAX_REVERT_COST_WITNESS_STEPS = 128;
export const MAX_REVERT_COST_SCHEDULES = 16;
export const MAX_REVERT_COST_SCHEDULE_EVENTS = 512;
export const MAX_REVERT_COST_RETRIES = 8;
export const MAX_REVERT_COST_SYMBOL_LENGTH = 512;
export const MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS = 64;
export const MAX_REVERT_COST_TOTAL_DIAGNOSTICS = 64;
export const MAX_REVERT_COST_RAW_IDENTITIES = 256;
export const MAX_REVERT_COST_RAW_SCHEDULES = 64;
export const MAX_REVERT_COST_SOURCE_SPECS = 64;
export const MAX_REVERT_COST_SOURCES = 64;
export const MAX_REVERT_COST_SOURCE_CHARS = 1_048_576;
export const MAX_REVERT_COST_SOURCE_PATH_LENGTH = 1024;

export const DEFAULT_REVERT_COST_LIMITS = {
  maxIdentities: 8,
  maxEpochs: 2,
  maxInFlight: 8,
  maxSteps: 200,
  maxStates: 4000,
  maxWitnessSteps: 64,
  maxScheduleEvents: 128,
  maxRetriesPerIdentity: 2,
} as const;

export const MAX_U128 = (1n << 128n) - 1n;
export const MAX_U128_DIGITS = 39;
export const UINT_RE = /^(?:0|[1-9]\d*)$/u;
export const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

export const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const StrictPos = Pos.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const RevertCostObservedAmount = NB.check(
  S.makeFilter(
    (s: string) =>
      UINT_RE.test(s) || "observed amount must be a canonical unsigned integer"
  )
);
export type RevertCostObservedAmount = typeof RevertCostObservedAmount.Type;

export const RevertCostSymbol = NB.check(
  S.makeFilter(
    (s: string) =>
      s.length <= MAX_REVERT_COST_SYMBOL_LENGTH ||
      `symbol length must not exceed ${String(MAX_REVERT_COST_SYMBOL_LENGTH)} characters`
  )
);

export const AdversarialRevertCostTargetKind = Lit([
  "rust",
  "solana",
  "ts",
  "wasm",
  "ffi",
]);
export type AdversarialRevertCostTargetKind =
  typeof AdversarialRevertCostTargetKind.Type;

export const AdversarialRevertCostGuardRole = Lit([
  "admit",
  "settle-revert",
  "daily-cap",
  "reservation",
  "retry",
]);
export type AdversarialRevertCostGuardRole =
  typeof AdversarialRevertCostGuardRole.Type;

export const PerIdentityRevertEffect = Lit([
  "retain",
  "refund",
  "reset-to-zero",
]);
export type PerIdentityRevertEffect = typeof PerIdentityRevertEffect.Type;

export const GlobalRevertEffect = Lit(["charge", "refund", "ignore"]);
export type GlobalRevertEffect = typeof GlobalRevertEffect.Type;

export const RevertReservationMode = Lit([
  "reserve-before-submit",
  "debit-on-settle",
  "none",
]);
export type RevertReservationMode = typeof RevertReservationMode.Type;

export const RevertRetryAccounting = Lit([
  "accumulate",
  "reset-on-retry",
  "drop-debit",
]);
export type RevertRetryAccounting = typeof RevertRetryAccounting.Type;

export const EpochRolloverResetMode = Lit([
  "both",
  "per-identity-only",
  "global-only",
  "none",
]);
export type EpochRolloverResetMode = typeof EpochRolloverResetMode.Type;

export const CrossEpochSettlementMode = Lit([
  "wait-drain",
  "charge-current",
  "drop-stale",
]);
export type CrossEpochSettlementMode = typeof CrossEpochSettlementMode.Type;

export const RevertSettlementPolicy = St({
  perIdentityOnRevert: PerIdentityRevertEffect,
  globalOnRevert: GlobalRevertEffect,
  reservationMode: RevertReservationMode,
  releaseReservationOnRevert: B,
  perIdentityCapEnforcedOnAdmit: B,
  globalCapEnforcedOnAdmit: B,
  retryAccounting: RevertRetryAccounting,
  epochRolloverResets: EpochRolloverResetMode,
  crossEpochSettlement: CrossEpochSettlementMode,
  maxConcurrentInFlight: StrictPos,
  maxConcurrentPerIdentity: Opt(StrictPos),
});
export type RevertSettlementPolicy = typeof RevertSettlementPolicy.Type;

export const AdversarialRevertCostLimits = St({
  maxIdentities: Opt(
    StrictPos.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_IDENTITIES))
  ),
  maxEpochs: Opt(
    StrictPos.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_EPOCHS))
  ),
  maxInFlight: Opt(
    StrictPos.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_IN_FLIGHT))
  ),
  maxSteps: Opt(StrictPos.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_STEPS))),
  maxStates: Opt(
    StrictPos.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_STATES))
  ),
  maxWitnessSteps: Opt(
    StrictPos.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_WITNESS_STEPS))
  ),
  maxScheduleEvents: Opt(
    StrictPos.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_SCHEDULE_EVENTS))
  ),
  maxRetriesPerIdentity: Opt(
    StrictNat.check(S.isLessThanOrEqualTo(MAX_REVERT_COST_RETRIES))
  ),
});
export type AdversarialRevertCostLimits =
  typeof AdversarialRevertCostLimits.Type;

export const RevertCostScheduleAction = Lit([
  "admit",
  "settle",
  "retry",
  "rollover",
]);
export type RevertCostScheduleAction = typeof RevertCostScheduleAction.Type;

export const RevertCostScheduleEvent = St({
  action: RevertCostScheduleAction,
  identity: Opt(NB),
  ok: Opt(B),
});
export type RevertCostScheduleEvent = typeof RevertCostScheduleEvent.Type;

export const RevertCostFaultSchedule = St({
  id: NB,
  events: S.NonEmptyArray(RevertCostScheduleEvent).check(
    S.isMaxLength(MAX_REVERT_COST_SCHEDULE_EVENTS)
  ),
});
export type RevertCostFaultSchedule = typeof RevertCostFaultSchedule.Type;

export interface AdversarialRevertCostSource {
  readonly path: string;
  readonly content: string | null;
}

export const AdversarialRevertCostViolationCode = Lit([
  "invalid-input",
  "duplicate-identity",
  "duplicate-schedule",
  "duplicate-source-spec",
  "unknown-schedule-identity",
  "malformed-schedule-event",
  "vacuous-pricing",
  "state-limit-exceeded",
  "step-limit-exceeded",
  "accounting-overflow",
  "per-identity-revert-cap-reset",
  "per-identity-revert-refund",
  "per-identity-revert-undercharged",
  "per-identity-daily-cost-exceeded",
  "global-revert-undercharged",
  "global-daily-budget-exceeded",
  "global-drain-cap-exceeded",
  "unbounded-concurrent-reservations",
  "retry-accounting-loss",
  "cross-epoch-accounting-leak",
  "epoch-rollover-accounting-leak",
  "admit-cap-bypass",
  "schedule-invariant-violation",
  "unresolved-source",
  "unwired-guard-symbol",
  "witness-replay-mismatch",
]);
export type AdversarialRevertCostViolationCode =
  typeof AdversarialRevertCostViolationCode.Type;

export const RevertCostWitnessStep = St({
  step: StrictNat,
  action: RevertCostScheduleAction,
  identity: Opt(NB),
  ok: Opt(B),
  epoch: StrictNat,
  inFlightTotal: StrictNat,
  actualWorkerSpent: RevertCostObservedAmount,
  trackedGlobalSpent: RevertCostObservedAmount,
  globalReserved: RevertCostObservedAmount,
  identityActualCost: Opt(RevertCostObservedAmount),
  identityTrackedSpent: Opt(RevertCostObservedAmount),
  identityReserved: Opt(RevertCostObservedAmount),
});
export type RevertCostWitnessStep = typeof RevertCostWitnessStep.Type;

export const AdversarialRevertCostTotals = St({
  identities: StrictNat,
  epochs: StrictNat,
  exploredStates: StrictNat,
  exploredTransitions: StrictNat,
  schedulesChecked: StrictNat,
  maxObservedIdentityCost: RevertCostObservedAmount,
  maxObservedGlobalDrain: RevertCostObservedAmount,
  maxObservedInFlight: StrictNat,
});
export type AdversarialRevertCostTotals =
  typeof AdversarialRevertCostTotals.Type;

const createAnchoredSchemas = (
  unsignedAmount: typeof NB,
  repoPath: typeof NB
) => {
  const AdversarialRevertCostSourceSpec = St({
    path: repoPath,
    target: AdversarialRevertCostTargetKind,
    symbol: RevertCostSymbol,
    role: AdversarialRevertCostGuardRole,
  });

  const RevertCostPricing = St({
    workerSuccessCost: unsignedAmount,
    workerRevertCost: unsignedAmount,
    identitySuccessCharge: unsignedAmount,
    identityRevertCharge: unsignedAmount,
    reservationAmount: unsignedAmount,
  });

  const AdversarialRevertCostCaps = St({
    maxDailyCostPerIdentity: unsignedAmount,
    globalDailyBudget: unsignedAmount,
    maxGlobalDailyDrain: unsignedAmount,
  });

  const AdversarialRevertCostInput = St({
    schemaVersion: L(ADVERSARIAL_REVERT_COST_SCHEMA_VERSION),
    seamId: NB,
    identities: S.NonEmptyArray(NB).check(
      S.isMaxLength(MAX_REVERT_COST_RAW_IDENTITIES)
    ),
    epochs: Opt(StrictPos),
    pricing: RevertCostPricing,
    caps: AdversarialRevertCostCaps,
    settlement: RevertSettlementPolicy,
    limits: Opt(AdversarialRevertCostLimits),
    schedules: Opt(
      A(RevertCostFaultSchedule).check(
        S.isMaxLength(MAX_REVERT_COST_RAW_SCHEDULES)
      )
    ),
    sources: Opt(
      A(AdversarialRevertCostSourceSpec).check(
        S.isMaxLength(MAX_REVERT_COST_SOURCE_SPECS)
      )
    ),
  });

  const AdversarialRevertCostFinding = St({
    code: AdversarialRevertCostViolationCode,
    schedule: NB,
    identity: Opt(NB),
    epoch: Opt(StrictNat),
    observedCost: Opt(RevertCostObservedAmount),
    limitCost: Opt(unsignedAmount),
    message: NB,
  });

  const AdversarialRevertCostVerdict = St({
    schemaVersion: L(ADVERSARIAL_REVERT_COST_SCHEMA_VERSION),
    seamId: NB,
    accepted: B,
    inputDigest: S.NullOr(H),
    sourcesDigest: S.NullOr(H),
    checkedIdentities: A(NB),
    checkedSchedules: A(NB),
    totals: AdversarialRevertCostTotals,
    shortestCounterexample: S.NullOr(A(RevertCostWitnessStep)),
    counterexampleTruncated: B,
    violations: A(AdversarialRevertCostFinding).check(
      S.isMaxLength(MAX_REVERT_COST_TOTAL_DIAGNOSTICS)
    ),
    verdictDigest: H,
  }).check(
    S.makeFilter((v) =>
      v.accepted === (v.violations.length === 0)
        ? undefined
        : "accepted iff zero violations"
    )
  );

  return {
    AdversarialRevertCostSourceSpec,
    RevertCostPricing,
    AdversarialRevertCostCaps,
    AdversarialRevertCostInput,
    AdversarialRevertCostFinding,
    AdversarialRevertCostVerdict,
  };
};

type AnchoredSchemas = ReturnType<typeof createAnchoredSchemas>;
export type SourceSpecShape =
  AnchoredSchemas["AdversarialRevertCostSourceSpec"]["Type"];
export type PricingShape = AnchoredSchemas["RevertCostPricing"]["Type"];
export type CapsShape = AnchoredSchemas["AdversarialRevertCostCaps"]["Type"];
export type InputShape = AnchoredSchemas["AdversarialRevertCostInput"]["Type"];
export type FindingShape =
  AnchoredSchemas["AdversarialRevertCostFinding"]["Type"];
export type VerdictShape =
  AnchoredSchemas["AdversarialRevertCostVerdict"]["Type"];

export const EMPTY_TOTALS: AdversarialRevertCostTotals = {
  identities: 0,
  epochs: 0,
  exploredStates: 0,
  exploredTransitions: 0,
  schedulesChecked: 0,
  maxObservedIdentityCost: "0",
  maxObservedGlobalDrain: "0",
  maxObservedInFlight: 0,
};

export const checkRawInputBounds = (raw: unknown): string | null => {
  if (!isPlainRecord(raw)) return null;
  if (
    Arr.isArray(raw["identities"]) &&
    raw["identities"].length > MAX_REVERT_COST_RAW_IDENTITIES
  ) {
    return `Identities length ${String(raw["identities"].length)} exceeds raw cap ${String(MAX_REVERT_COST_RAW_IDENTITIES)}`;
  }
  if (Arr.isArray(raw["schedules"])) {
    if (raw["schedules"].length > MAX_REVERT_COST_RAW_SCHEDULES) {
      return `Schedules length ${String(raw["schedules"].length)} exceeds raw cap ${String(MAX_REVERT_COST_RAW_SCHEDULES)}`;
    }
    for (let i = 0; i < raw["schedules"].length; i += 1) {
      const sc: unknown = raw["schedules"][i];
      if (
        isPlainRecord(sc) &&
        Arr.isArray(sc["events"]) &&
        sc["events"].length > MAX_REVERT_COST_SCHEDULE_EVENTS
      ) {
        return `Schedule ${String(i)} events length ${String(sc["events"].length)} exceeds cap ${String(MAX_REVERT_COST_SCHEDULE_EVENTS)}`;
      }
    }
  }
  if (
    Arr.isArray(raw["sources"]) &&
    raw["sources"].length > MAX_REVERT_COST_SOURCE_SPECS
  ) {
    return `Source specs length ${String(raw["sources"].length)} exceeds raw cap ${String(MAX_REVERT_COST_SOURCE_SPECS)}`;
  }
  return null;
};

export const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const canonicalEvent = (e: RevertCostScheduleEvent) => ({
  action: e.action,
  ...(e.identity === undefined ? {} : { identity: e.identity }),
  ...(e.ok === undefined ? {} : { ok: e.ok }),
});

export const canonicalSchedule = (sc: RevertCostFaultSchedule) => ({
  id: sc.id,
  events: Arr.map(sc.events, canonicalEvent),
});

export const canonicalScheduleKey = (sc: RevertCostFaultSchedule): string =>
  canonicalJson([sc.id, canonicalJson(canonicalSchedule(sc))]);

export const canonicalSourceSpec = (s: SourceSpecShape) => ({
  path: s.path,
  target: s.target,
  symbol: s.symbol,
  role: s.role,
});

export const canonicalSourceSpecKey = (s: SourceSpecShape): string =>
  canonicalJson([s.path, s.target, s.role, s.symbol]);

export const canonicalLimits = (l: AdversarialRevertCostLimits | undefined) =>
  l === undefined
    ? undefined
    : {
        ...(l.maxIdentities === undefined
          ? {}
          : { maxIdentities: l.maxIdentities }),
        ...(l.maxEpochs === undefined ? {} : { maxEpochs: l.maxEpochs }),
        ...(l.maxInFlight === undefined ? {} : { maxInFlight: l.maxInFlight }),
        ...(l.maxSteps === undefined ? {} : { maxSteps: l.maxSteps }),
        ...(l.maxStates === undefined ? {} : { maxStates: l.maxStates }),
        ...(l.maxWitnessSteps === undefined
          ? {}
          : { maxWitnessSteps: l.maxWitnessSteps }),
        ...(l.maxScheduleEvents === undefined
          ? {}
          : { maxScheduleEvents: l.maxScheduleEvents }),
        ...(l.maxRetriesPerIdentity === undefined
          ? {}
          : { maxRetriesPerIdentity: l.maxRetriesPerIdentity }),
      };

export const canonicalSettlement = (p: RevertSettlementPolicy) => ({
  perIdentityOnRevert: p.perIdentityOnRevert,
  globalOnRevert: p.globalOnRevert,
  reservationMode: p.reservationMode,
  releaseReservationOnRevert: p.releaseReservationOnRevert,
  perIdentityCapEnforcedOnAdmit: p.perIdentityCapEnforcedOnAdmit,
  globalCapEnforcedOnAdmit: p.globalCapEnforcedOnAdmit,
  retryAccounting: p.retryAccounting,
  epochRolloverResets: p.epochRolloverResets,
  crossEpochSettlement: p.crossEpochSettlement,
  maxConcurrentInFlight: p.maxConcurrentInFlight,
  ...(p.maxConcurrentPerIdentity === undefined
    ? {}
    : { maxConcurrentPerIdentity: p.maxConcurrentPerIdentity }),
});

export const findingSortKey = (f: FindingShape): string =>
  canonicalJson([
    f.code,
    f.schedule,
    f.identity ?? "",
    f.epoch ?? -1,
    f.observedCost ?? "",
    f.limitCost ?? "",
    f.message,
  ]);

export const witnessStepJson = (w: RevertCostWitnessStep) => ({
  step: w.step,
  action: w.action,
  ...(w.identity === undefined ? {} : { identity: w.identity }),
  ...(w.ok === undefined ? {} : { ok: w.ok }),
  epoch: w.epoch,
  inFlightTotal: w.inFlightTotal,
  actualWorkerSpent: w.actualWorkerSpent,
  trackedGlobalSpent: w.trackedGlobalSpent,
  globalReserved: w.globalReserved,
  ...(w.identityActualCost === undefined
    ? {}
    : { identityActualCost: w.identityActualCost }),
  ...(w.identityTrackedSpent === undefined
    ? {}
    : { identityTrackedSpent: w.identityTrackedSpent }),
  ...(w.identityReserved === undefined
    ? {}
    : { identityReserved: w.identityReserved }),
});

export const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

const buildInputDigestPayload = (
  input: InputShape,
  identities: ReadonlyArray<string>
): H => {
  const limits = canonicalLimits(input.limits);
  return digestOf("adversarial-revert-cost-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      identities,
      ...(input.epochs === undefined ? {} : { epochs: input.epochs }),
      pricing: {
        workerSuccessCost: input.pricing.workerSuccessCost,
        workerRevertCost: input.pricing.workerRevertCost,
        identitySuccessCharge: input.pricing.identitySuccessCharge,
        identityRevertCharge: input.pricing.identityRevertCharge,
        reservationAmount: input.pricing.reservationAmount,
      },
      caps: {
        maxDailyCostPerIdentity: input.caps.maxDailyCostPerIdentity,
        globalDailyBudget: input.caps.globalDailyBudget,
        maxGlobalDailyDrain: input.caps.maxGlobalDailyDrain,
      },
      settlement: canonicalSettlement(input.settlement),
      ...(limits === undefined ? {} : { limits }),
      ...(input.schedules === undefined
        ? {}
        : {
            schedules: kit.sortBy(
              Arr.map(input.schedules, canonicalSchedule),
              (sc) => canonicalJson([sc.id, canonicalJson(sc)])
            ),
          }),
      ...(input.sources === undefined
        ? {}
        : {
            sources: kit.sortBy(
              Arr.map(input.sources, canonicalSourceSpec),
              canonicalSourceSpecKey
            ),
          }),
    }),
  ]);
};

export const sealVerdict = (sealed: {
  readonly schemaVersion: typeof ADVERSARIAL_REVERT_COST_SCHEMA_VERSION;
  readonly seamId: string;
  readonly accepted: boolean;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedIdentities: ReadonlyArray<string>;
  readonly checkedSchedules: ReadonlyArray<string>;
  readonly totals: AdversarialRevertCostTotals;
  readonly shortestCounterexample: ReadonlyArray<RevertCostWitnessStep> | null;
  readonly counterexampleTruncated: boolean;
  readonly violations: ReadonlyArray<FindingShape>;
}): VerdictShape => ({
  ...sealed,
  verdictDigest: digestOf("adversarial-revert-cost-verdict/1", [
    canonicalJson({
      ...sealed,
      totals: { ...sealed.totals },
      shortestCounterexample:
        sealed.shortestCounterexample === null
          ? null
          : Arr.map(sealed.shortestCounterexample, witnessStepJson),
      violations: Arr.map(sealed.violations, (v) => ({ ...v })),
    }),
  ]),
});

export const schemaOps = {
  buildInputDigestPayload,
  createAnchoredSchemas,
};
