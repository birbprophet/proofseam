import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  Pos,
  sha256Digest,
} from "./text.ts";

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

const MAX_U128 = (1n << 128n) - 1n;
const MAX_U128_DIGITS = 39;
const UINT_RE = /^(?:0|[1-9]\d*)$/u;
const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const StrictPos = Pos.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const RevertCostUnsignedAmount = NB.check(
  S.makeFilter((s: string) => {
    if (s.length > MAX_U128_DIGITS) return "amount exceeds u128 maximum";
    if (!UINT_RE.test(s)) return "amount must be a canonical unsigned integer";
    return BigInt(s) <= MAX_U128 || "amount exceeds u128 maximum";
  })
);
export type RevertCostUnsignedAmount = typeof RevertCostUnsignedAmount.Type;

export const RevertCostObservedAmount = NB.check(
  S.makeFilter(
    (s: string) =>
      UINT_RE.test(s) || "observed amount must be a canonical unsigned integer"
  )
);
export type RevertCostObservedAmount = typeof RevertCostObservedAmount.Type;

const RevertCostSymbol = NB.check(
  S.makeFilter(
    (s: string) =>
      s.length <= MAX_REVERT_COST_SYMBOL_LENGTH ||
      `symbol length must not exceed ${String(MAX_REVERT_COST_SYMBOL_LENGTH)} characters`
  )
);

export const RevertCostRepoPath = NB.check(
  S.makeFilter((p: string) => {
    if (p.length > MAX_REVERT_COST_SOURCE_PATH_LENGTH)
      return `path length must not exceed ${String(MAX_REVERT_COST_SOURCE_PATH_LENGTH)} characters`;
    return (
      (isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
    );
  })
);
export type RevertCostRepoPath = typeof RevertCostRepoPath.Type;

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

export const AdversarialRevertCostSourceSpec = St({
  path: RevertCostRepoPath,
  target: AdversarialRevertCostTargetKind,
  symbol: RevertCostSymbol,
  role: AdversarialRevertCostGuardRole,
});
export type AdversarialRevertCostSourceSpec =
  typeof AdversarialRevertCostSourceSpec.Type;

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

export const RevertCostPricing = St({
  workerSuccessCost: RevertCostUnsignedAmount,
  workerRevertCost: RevertCostUnsignedAmount,
  identitySuccessCharge: RevertCostUnsignedAmount,
  identityRevertCharge: RevertCostUnsignedAmount,
  reservationAmount: RevertCostUnsignedAmount,
});
export type RevertCostPricing = typeof RevertCostPricing.Type;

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

export const AdversarialRevertCostCaps = St({
  maxDailyCostPerIdentity: RevertCostUnsignedAmount,
  globalDailyBudget: RevertCostUnsignedAmount,
  maxGlobalDailyDrain: RevertCostUnsignedAmount,
});
export type AdversarialRevertCostCaps = typeof AdversarialRevertCostCaps.Type;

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

export const AdversarialRevertCostInput = St({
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
export type AdversarialRevertCostInput = typeof AdversarialRevertCostInput.Type;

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

export const AdversarialRevertCostFinding = St({
  code: AdversarialRevertCostViolationCode,
  schedule: NB,
  identity: Opt(NB),
  epoch: Opt(StrictNat),
  observedCost: Opt(RevertCostObservedAmount),
  limitCost: Opt(RevertCostUnsignedAmount),
  message: NB,
});
export type AdversarialRevertCostFinding =
  typeof AdversarialRevertCostFinding.Type;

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

export const AdversarialRevertCostVerdict = St({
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
export type AdversarialRevertCostVerdict =
  typeof AdversarialRevertCostVerdict.Type;

const checkRawInputBounds = (raw: unknown): string | null => {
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

const checkRawSourcesBounds = (
  sources: ReadonlyArray<AdversarialRevertCostSource>
): string | null => {
  if (!Arr.isArray(sources)) return "Sources must be an array";
  if (sources.length > MAX_REVERT_COST_SOURCES) {
    return `Sources count ${String(sources.length)} exceeds raw cap ${String(MAX_REVERT_COST_SOURCES)}`;
  }
  for (let i = 0; i < sources.length; i += 1) {
    const s: unknown = sources[i];
    if (!isPlainRecord(s)) return `Source entry ${String(i)} must be an object`;
    if (typeof s["path"] !== "string")
      return `Source entry ${String(i)} path must be a string`;
    if (s["path"].length > MAX_REVERT_COST_SOURCE_PATH_LENGTH) {
      return `Source entry ${String(i)} path length exceeds cap ${String(MAX_REVERT_COST_SOURCE_PATH_LENGTH)}`;
    }
    if (s["content"] !== null && typeof s["content"] !== "string") {
      return `Source entry ${String(i)} content must be a string or null`;
    }
    if (
      typeof s["content"] === "string" &&
      s["content"].length > MAX_REVERT_COST_SOURCE_CHARS
    ) {
      return `Source entry ${String(i)} content length ${String(s["content"].length)} exceeds cap ${String(MAX_REVERT_COST_SOURCE_CHARS)}`;
    }
  }
  return null;
};

export const decodeAdversarialRevertCostInput = decodeStrict(
  AdversarialRevertCostInput
);

export const decodeAdversarialRevertCostInputJson = (
  raw: string
): Result.Result<AdversarialRevertCostInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const boundsErr = checkRawInputBounds(parsed.success);
  if (boundsErr !== null)
    return Result.fail(`Invalid adversarial-revert-cost input: ${boundsErr}`);
  return Result.mapError(
    decodeAdversarialRevertCostInput(parsed.success),
    (e) => `Invalid adversarial-revert-cost input: ${e.message}`
  );
};

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const canonicalEvent = (e: RevertCostScheduleEvent) => ({
  action: e.action,
  ...(e.identity === undefined ? {} : { identity: e.identity }),
  ...(e.ok === undefined ? {} : { ok: e.ok }),
});

const canonicalSchedule = (sc: RevertCostFaultSchedule) => ({
  id: sc.id,
  events: Arr.map(sc.events, canonicalEvent),
});

const canonicalScheduleKey = (sc: RevertCostFaultSchedule): string =>
  canonicalJson([sc.id, canonicalJson(canonicalSchedule(sc))]);

const canonicalSourceSpec = (s: AdversarialRevertCostSourceSpec) => ({
  path: s.path,
  target: s.target,
  symbol: s.symbol,
  role: s.role,
});

const canonicalSourceSpecKey = (s: AdversarialRevertCostSourceSpec): string =>
  canonicalJson([s.path, s.target, s.role, s.symbol]);

const canonicalLimits = (l: AdversarialRevertCostLimits | undefined) =>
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

const canonicalSettlement = (p: RevertSettlementPolicy) => ({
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

export const computeAdversarialRevertCostInputDigest = (
  input: AdversarialRevertCostInput
): H => {
  const limits = canonicalLimits(input.limits);
  return digestOf("adversarial-revert-cost-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      seamId: input.seamId,
      identities: sortStrings(input.identities),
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

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("adversarial-revert-cost-malformed-utf16/1", units);
};

export const computeAdversarialRevertCostSourcesDigest = (
  sources: ReadonlyArray<AdversarialRevertCostSource>
): H =>
  digestOf(
    "adversarial-revert-cost-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) =>
        canonicalJson([
          s.path,
          s.content === null ? null : digestSourceContent(s.content),
        ])
      ),
      (s) => [
        s.path,
        s.content === null ? null : digestSourceContent(s.content),
      ]
    )
  );

export const adversarialRevertCostSourcePaths = (
  input: AdversarialRevertCostInput
): ReadonlyArray<string> =>
  input.sources === undefined
    ? []
    : sortStrings(Arr.dedupe(Arr.map(input.sources, (s) => s.path)));

const EMPTY_TOTALS: AdversarialRevertCostTotals = {
  identities: 0,
  epochs: 0,
  exploredStates: 0,
  exploredTransitions: 0,
  schedulesChecked: 0,
  maxObservedIdentityCost: "0",
  maxObservedGlobalDrain: "0",
  maxObservedInFlight: 0,
};

const findingSortKey = (f: AdversarialRevertCostFinding): string =>
  canonicalJson([
    f.code,
    f.schedule,
    f.identity ?? "",
    f.epoch ?? -1,
    f.observedCost ?? "",
    f.limitCost ?? "",
    f.message,
  ]);

const witnessStepJson = (w: RevertCostWitnessStep) => ({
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

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedIdentities: ReadonlyArray<string>;
  readonly checkedSchedules: ReadonlyArray<string>;
  readonly totals: AdversarialRevertCostTotals;
  readonly shortestCounterexample: ReadonlyArray<RevertCostWitnessStep> | null;
  readonly counterexampleTruncated: boolean;
  readonly violations: ReadonlyArray<AdversarialRevertCostFinding>;
}): AdversarialRevertCostVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedIdentities = sortStrings(Arr.dedupe(body.checkedIdentities));
  const checkedSchedules = sortStrings(Arr.dedupe(body.checkedSchedules));
  const sortedViolations = kit.sortBy(body.violations, findingSortKey);
  const violations =
    sortedViolations.length > MAX_REVERT_COST_TOTAL_DIAGNOSTICS
      ? Arr.take(MAX_REVERT_COST_TOTAL_DIAGNOSTICS)(sortedViolations)
      : sortedViolations;
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: ADVERSARIAL_REVERT_COST_SCHEMA_VERSION,
    seamId,
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedIdentities,
    checkedSchedules,
    totals: body.totals,
    shortestCounterexample: body.shortestCounterexample,
    counterexampleTruncated: body.counterexampleTruncated,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("adversarial-revert-cost-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        shortestCounterexample:
          sealed.shortestCounterexample === null
            ? null
            : Arr.map(sealed.shortestCounterexample, witnessStepJson),
        violations: Arr.map(violations, (v) => ({
          ...v,
        })),
      }),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): AdversarialRevertCostVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedIdentities: [],
    checkedSchedules: [],
    totals: EMPTY_TOTALS,
    shortestCounterexample: null,
    counterexampleTruncated: false,
    violations: [
      {
        code: "invalid-input",
        schedule: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Adversarial revert cost input was refused",
      },
    ],
  });

export const refuseAdversarialRevertCost = (
  message: string
): AdversarialRevertCostVerdict => refuseWithSeamId(message, "<input>");

const IDENT_CHAR_RE = /^[\p{ID_Continue}$_]$/u;

const TS_REGEX_PRECEDING_KEYWORDS: ReadonlySet<string> = new Set([
  "return",
  "throw",
  "case",
  "delete",
  "void",
  "typeof",
  "yield",
  "await",
  "in",
  "instanceof",
  "of",
  "new",
  "else",
  "do",
  "default",
  "debugger",
  "break",
  "continue",
]);

const TS_CONTROL_HEADER_KEYWORDS: ReadonlySet<string> = new Set([
  "if",
  "while",
  "for",
  "with",
]);

const isIdentChar = (ch: string | undefined): boolean =>
  ch !== undefined && IDENT_CHAR_RE.test(ch);

const isAsciiHex = (ch: string | undefined): boolean =>
  ch !== undefined &&
  ((ch >= "0" && ch <= "9") ||
    (ch >= "a" && ch <= "f") ||
    (ch >= "A" && ch <= "F"));

const isTsLineTerminator = (ch: string | undefined): boolean =>
  ch === "\n" || ch === "\r" || ch === "\u2028" || ch === "\u2029";

const isLexWhitespace = (ch: string | undefined): boolean =>
  ch === " " ||
  ch === "\t" ||
  ch === "\r" ||
  ch === "\n" ||
  ch === "\v" ||
  ch === "\f" ||
  ch === "\u00a0" ||
  ch === "\ufeff" ||
  ch === "\u2028" ||
  ch === "\u2029";

const hasTrailingUnicodeEscape = (s: string, pos: number): boolean => {
  if (pos >= 6 && s[pos - 6] === "\\" && s[pos - 5] === "u") {
    if (
      isAsciiHex(s[pos - 4]) &&
      isAsciiHex(s[pos - 3]) &&
      isAsciiHex(s[pos - 2]) &&
      isAsciiHex(s[pos - 1])
    ) {
      return true;
    }
  }
  if (pos >= 4 && s[pos - 1] === "}") {
    let j = pos - 2;
    let hexCount = 0;
    while (j >= 0 && isAsciiHex(s[j])) {
      hexCount += 1;
      j -= 1;
    }
    if (
      hexCount > 0 &&
      j >= 2 &&
      s[j] === "{" &&
      s[j - 1] === "u" &&
      s[j - 2] === "\\"
    ) {
      return true;
    }
  }
  return false;
};

const isHighSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xd800, maximum: 0xdbff })(code);

const isLowSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xdc00, maximum: 0xdfff })(code);

const charCode = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.charCodeAt(index)(s));

const codePointNum = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.codePointAt(index)(s));

const firstCodePoint = (s: string): string | undefined => {
  const cp = codePointNum(s, 0);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const lastCodePoint = (s: string): string | undefined => {
  if (s.length === 0) return undefined;
  if (
    s.length >= 2 &&
    isLowSurrogate(charCode(s, s.length - 1)) &&
    isHighSurrogate(charCode(s, s.length - 2))
  ) {
    const cp = codePointNum(s, s.length - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[s.length - 1];
};

const codePointBefore = (s: string, index: number): string | undefined => {
  if (index <= 0) return undefined;
  if (
    index >= 2 &&
    isLowSurrogate(charCode(s, index - 1)) &&
    isHighSurrogate(charCode(s, index - 2))
  ) {
    const cp = codePointNum(s, index - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[index - 1];
};

const codePointAt = (s: string, index: number): string | undefined => {
  if (index < 0 || index >= s.length) return undefined;
  const cp = codePointNum(s, index);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const rustRawStringPrefixOffset = (
  ch: string | undefined,
  next: string | undefined
): number => {
  if (ch === "r") return 0;
  if ((ch === "b" || ch === "c") && next === "r") return 1;
  return -1;
};

const hasSameLineRegexClose = (content: string, start: number): boolean => {
  const n = content.length;
  let j = start;
  let inCharClass = false;
  while (j < n) {
    const c = content[j];
    if (c === "\\" && j + 1 < n) {
      const esc = content[j + 1];
      if (isTsLineTerminator(esc)) return false;
      j += 2;
      continue;
    }
    if (isTsLineTerminator(c)) return false;
    if (inCharClass) {
      if (c === "]") inCharClass = false;
      j += 1;
      continue;
    }
    if (c === "[") {
      inCharClass = true;
      j += 1;
      continue;
    }
    if (c === "/") return true;
    j += 1;
  }
  return false;
};

const stripCommentsAndStrings = (
  content: string,
  target: AdversarialRevertCostTargetKind
): string => {
  const out: Array<string> = [];
  const n = content.length;
  const isRustLike = target === "rust" || target === "solana";
  const isTs = target === "ts";
  const isWasm = target === "wasm";
  const isFfi = target === "ffi";
  const templateBraceDepths: Array<number> = [];
  const parenStack: Array<boolean> = [];
  let inTemplate = false;
  let regexAllowed = true;
  let prevWasDot = false;
  let lastKeyword = "";
  let sawLineTerminator = false;
  let i = 0;

  const pushBlank = (ch: string | undefined): void => {
    out.push(ch === "\n" ? "\n" : " ");
  };

  while (i < n) {
    if (inTemplate) {
      const ch = content[i];
      if (ch === "\\" && i + 1 < n) {
        pushBlank(ch);
        if (content[i + 1] === "\r" && content[i + 2] === "\n") {
          pushBlank("\r");
          pushBlank("\n");
          i += 3;
        } else {
          pushBlank(content[i + 1]);
          i += 2;
        }
        continue;
      }
      if (ch === "`") {
        pushBlank(ch);
        i += 1;
        inTemplate = false;
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        sawLineTerminator = false;
        continue;
      }
      if (ch === "$" && content[i + 1] === "{") {
        pushBlank(ch);
        pushBlank(content[i + 1]);
        i += 2;
        templateBraceDepths.push(0);
        inTemplate = false;
        regexAllowed = true;
        prevWasDot = false;
        lastKeyword = "";
        sawLineTerminator = false;
        continue;
      }
      pushBlank(ch);
      i += 1;
      continue;
    }

    const ch = content[i];
    const next = content[i + 1];

    if (isTs && templateBraceDepths.length > 0) {
      if (ch === "{") {
        const lastIdx = templateBraceDepths.length - 1;
        const depth = templateBraceDepths[lastIdx];
        if (depth !== undefined) templateBraceDepths[lastIdx] = depth + 1;
        out.push("{");
        i += 1;
        regexAllowed = true;
        prevWasDot = false;
        lastKeyword = "";
        sawLineTerminator = false;
        continue;
      }
      if (ch === "}") {
        const lastIdx = templateBraceDepths.length - 1;
        const depth = templateBraceDepths[lastIdx];
        if (depth !== undefined && depth > 0) {
          templateBraceDepths[lastIdx] = depth - 1;
          out.push("}");
          i += 1;
          regexAllowed = true;
          prevWasDot = false;
          lastKeyword = "";
          sawLineTerminator = false;
          continue;
        }
        templateBraceDepths.pop();
        pushBlank(ch);
        i += 1;
        inTemplate = true;
        continue;
      }
    }

    if (
      (ch === "/" && next === "/") ||
      (isWasm && ch === ";" && next === ";")
    ) {
      const isSlashLineComment = ch === "/" && next === "/";
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      while (i < n) {
        const c = content[i];
        if (
          isFfi &&
          isSlashLineComment &&
          c === "\\" &&
          (content[i + 1] === "\n" ||
            (content[i + 1] === "\r" && content[i + 2] === "\n"))
        ) {
          pushBlank(c);
          if (content[i + 1] === "\r" && content[i + 2] === "\n") {
            pushBlank("\r");
            pushBlank("\n");
            i += 3;
          } else {
            pushBlank("\n");
            i += 2;
          }
          continue;
        }
        if (c === "\n" || c === "\r" || (isTs && isTsLineTerminator(c))) {
          break;
        }
        pushBlank(c);
        i += 1;
      }
      continue;
    }

    if (ch === "/" && next === "*") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      let depth = 1;
      while (i < n && depth > 0) {
        if (isRustLike && content[i] === "/" && content[i + 1] === "*") {
          depth += 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else if (content[i] === "*" && content[i + 1] === "/") {
          depth -= 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else {
          if (isTs && isTsLineTerminator(content[i])) {
            sawLineTerminator = true;
          }
          pushBlank(content[i]);
          i += 1;
        }
      }
      continue;
    }

    if (
      isTs &&
      ch === "/" &&
      (regexAllowed ||
        (sawLineTerminator && hasSameLineRegexClose(content, i + 1)))
    ) {
      pushBlank(ch);
      i += 1;
      let inCharClass = false;
      while (i < n) {
        const c = content[i];
        if (c === "\\" && i + 1 < n) {
          const esc = content[i + 1];
          if (
            esc === "\n" ||
            esc === "\r" ||
            esc === "\u2028" ||
            esc === "\u2029"
          ) {
            break;
          }
          pushBlank(c);
          pushBlank(esc);
          i += 2;
          continue;
        }
        if (c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029") {
          pushBlank(c);
          i += 1;
          break;
        }
        if (inCharClass) {
          if (c === "]") inCharClass = false;
          pushBlank(c);
          i += 1;
          continue;
        }
        if (c === "[") {
          inCharClass = true;
          pushBlank(c);
          i += 1;
          continue;
        }
        if (c === "/") {
          pushBlank(c);
          i += 1;
          while (i < n && isIdentChar(codePointAt(content, i))) {
            const cp = codePointNum(content, i);
            const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
            for (let k = 0; k < cpLen; k += 1) pushBlank(content[i + k]);
            i += cpLen;
          }
          break;
        }
        pushBlank(c);
        i += 1;
      }
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      sawLineTerminator = false;
      continue;
    }

    if (isWasm && ch === "(" && next === ";") {
      pushBlank(ch);
      pushBlank(next);
      i += 2;
      let depth = 1;
      while (i < n && depth > 0) {
        if (content[i] === "(" && content[i + 1] === ";") {
          depth += 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else if (content[i] === ";" && content[i + 1] === ")") {
          depth -= 1;
          pushBlank(content[i]);
          pushBlank(content[i + 1]);
          i += 2;
        } else {
          pushBlank(content[i]);
          i += 1;
        }
      }
      continue;
    }

    if (isRustLike && !isIdentChar(codePointBefore(content, i))) {
      const rOffset = rustRawStringPrefixOffset(ch, next);
      if (rOffset >= 0) {
        let j = i + rOffset + 1;
        let hashes = 0;
        while (j < n && content[j] === "#") {
          hashes += 1;
          j += 1;
        }
        if (j < n && content[j] === '"') {
          while (i <= j) {
            pushBlank(content[i]);
            i += 1;
          }
          while (i < n) {
            if (content[i] === '"') {
              let k = 0;
              while (k < hashes && content[i + 1 + k] === "#") k += 1;
              if (k === hashes) {
                for (let m = 0; m <= hashes; m += 1) {
                  pushBlank(content[i + m]);
                }
                i += hashes + 1;
                break;
              }
            }
            pushBlank(content[i]);
            i += 1;
          }
          continue;
        }
      }
    }

    if (ch === '"') {
      pushBlank(ch);
      i += 1;
      while (i < n) {
        const c = content[i];
        if (c === "\\" && i + 1 < n) {
          pushBlank(c);
          if (content[i + 1] === "\r" && content[i + 2] === "\n") {
            pushBlank("\r");
            pushBlank("\n");
            i += 3;
          } else {
            pushBlank(content[i + 1]);
            i += 2;
          }
          continue;
        }
        if (c === '"') {
          pushBlank(c);
          i += 1;
          break;
        }
        if (!isRustLike && (c === "\n" || c === "\r")) {
          pushBlank(c);
          i += 1;
          break;
        }
        pushBlank(c);
        i += 1;
      }
      regexAllowed = false;
      prevWasDot = false;
      lastKeyword = "";
      sawLineTerminator = false;
      continue;
    }

    if (isTs && ch === "`") {
      pushBlank(ch);
      i += 1;
      inTemplate = true;
      continue;
    }

    if (ch === "'") {
      if (isRustLike) {
        if (next === "\\") {
          let j = i + 2;
          while (
            j < n &&
            j - i <= 16 &&
            content[j] !== "'" &&
            content[j] !== "\n"
          ) {
            j += 1;
          }
          if (j < n && content[j] === "'") {
            while (i <= j) {
              pushBlank(content[i]);
              i += 1;
            }
            continue;
          }
        } else if (i + 1 < n && next !== "\n" && next !== "'") {
          const cp = codePointNum(content, i + 1);
          const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
          if (content[i + 1 + cpLen] === "'") {
            const endIdx = i + 1 + cpLen;
            while (i <= endIdx) {
              pushBlank(content[i]);
              i += 1;
            }
            continue;
          }
        }
        out.push("'");
        i += 1;
        continue;
      }
      if (isTs || target === "ffi") {
        pushBlank(ch);
        i += 1;
        while (i < n) {
          const c = content[i];
          if (c === "\\" && i + 1 < n) {
            pushBlank(c);
            if (content[i + 1] === "\r" && content[i + 2] === "\n") {
              pushBlank("\r");
              pushBlank("\n");
              i += 3;
            } else {
              pushBlank(content[i + 1]);
              i += 2;
            }
            continue;
          }
          if (c === "'" || c === "\n" || c === "\r") {
            pushBlank(c);
            i += 1;
            break;
          }
          pushBlank(c);
          i += 1;
        }
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        sawLineTerminator = false;
        continue;
      }
    }

    if (isTs) {
      if (isLexWhitespace(ch)) {
        if (isTsLineTerminator(ch)) {
          sawLineTerminator = true;
        }
        if (ch !== undefined) out.push(ch);
        i += 1;
        continue;
      }
      if (isIdentChar(codePointAt(content, i))) {
        const start = i;
        while (i < n && isIdentChar(codePointAt(content, i))) {
          const cp = codePointNum(content, i);
          const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
          for (let k = 0; k < cpLen; k += 1) {
            const unit = content[i + k];
            if (unit !== undefined) out.push(unit);
          }
          i += cpLen;
        }
        const word = Str.slice(start, i)(content);
        regexAllowed = !prevWasDot && TS_REGEX_PRECEDING_KEYWORDS.has(word);
        if (prevWasDot) lastKeyword = "";
        else if (lastKeyword === "for" && word === "await") lastKeyword = "for";
        else lastKeyword = word;
        prevWasDot = false;
        sawLineTerminator = false;
        continue;
      }
      sawLineTerminator = false;
      if (ch === "(") {
        parenStack.push(TS_CONTROL_HEADER_KEYWORDS.has(lastKeyword));
        regexAllowed = true;
        prevWasDot = false;
        lastKeyword = "";
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch === ")") {
        regexAllowed = parenStack.pop() ?? false;
        prevWasDot = false;
        lastKeyword = "";
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch === "]") {
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch === ".") {
        if (content[i + 1] === "." && content[i + 2] === ".") {
          out.push(".", ".", ".");
          i += 3;
          regexAllowed = true;
          prevWasDot = false;
          lastKeyword = "";
          continue;
        }
        out.push(".");
        i += 1;
        regexAllowed = false;
        prevWasDot = next === undefined || next < "0" || next > "9";
        lastKeyword = "";
        continue;
      }
      if ((ch === "+" || ch === "-") && next === ch) {
        out.push(ch, next);
        i += 2;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch === "!" && next !== "=") {
        out.push(ch);
        i += 1;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch === "\\") {
        out.push(ch);
        i += 1;
        regexAllowed = false;
        prevWasDot = false;
        lastKeyword = "";
        continue;
      }
      if (ch !== undefined) out.push(ch);
      i += 1;
      regexAllowed = true;
      prevWasDot = false;
      lastKeyword = "";
      continue;
    }

    if (ch !== undefined) out.push(ch);
    i += 1;
  }

  return Arr.join("")(out);
};

const containsSymbolInStripped = (
  stripped: string,
  symbol: string
): boolean => {
  const startsIdent = isIdentChar(firstCodePoint(symbol));
  const endsIdent = isIdentChar(lastCodePoint(symbol));
  let offset = 0;
  while (offset <= stripped.length) {
    const found = Str.indexOf(symbol)(Str.slice(offset)(stripped));
    if (Option.isNone(found)) return false;
    const pos = offset + found.value;
    const end = pos + symbol.length;
    const leftOk =
      !startsIdent ||
      (!isIdentChar(codePointBefore(stripped, pos)) &&
        !hasTrailingUnicodeEscape(stripped, pos));
    const rightOk =
      !endsIdent ||
      (!isIdentChar(codePointAt(stripped, end)) &&
        !Str.startsWith("\\u", end)(stripped));
    if (leftOk && rightOk) return true;
    offset = pos + 1;
  }
  return false;
};

interface ParsedPricing {
  readonly workerSuccessCost: bigint;
  readonly workerRevertCost: bigint;
  readonly identitySuccessCharge: bigint;
  readonly identityRevertCharge: bigint;
  readonly reservationAmount: bigint;
}

interface ParsedCaps {
  readonly maxDailyCostPerIdentity: bigint;
  readonly globalDailyBudget: bigint;
  readonly maxGlobalDailyDrain: bigint;
}

interface EffectiveLimits {
  readonly maxIdentities: number;
  readonly maxEpochs: number;
  readonly maxInFlight: number;
  readonly maxSteps: number;
  readonly maxStates: number;
  readonly maxWitnessSteps: number;
  readonly maxScheduleEvents: number;
  readonly maxRetriesPerIdentity: number;
}

interface InFlightTx {
  readonly idIdx: number;
  readonly epoch: number;
  readonly reserved: bigint;
}

interface IdentityState {
  readonly actualCost: bigint;
  readonly trackedSpent: bigint;
  readonly reserved: bigint;
  readonly inFlight: number;
  readonly retries: number;
}

interface MachineState {
  readonly epoch: number;
  readonly actualWorkerSpent: bigint;
  readonly trackedGlobalSpent: bigint;
  readonly globalReserved: bigint;
  readonly identities: ReadonlyArray<IdentityState>;
  readonly inFlightTxs: ReadonlyArray<InFlightTx>;
}

interface ConcreteAction {
  readonly action: RevertCostScheduleAction;
  readonly idIdx: number | undefined;
  readonly ok: boolean | undefined;
  readonly txIdx: number | undefined;
}

interface BreachInfo {
  readonly code: AdversarialRevertCostViolationCode;
  readonly identity: string | undefined;
  readonly epoch: number;
  readonly observedCost: bigint;
  readonly limitCost: bigint;
  readonly message: string;
}

interface ModelConfig {
  readonly identityIds: ReadonlyArray<string>;
  readonly epochs: number;
  readonly pricing: ParsedPricing;
  readonly caps: ParsedCaps;
  readonly settlement: RevertSettlementPolicy;
  readonly limits: EffectiveLimits;
}

const bigMax = (a: bigint, b: bigint): bigint => (a >= b ? a : b);

const initialMachineState = (idCount: number): MachineState => ({
  epoch: 0,
  actualWorkerSpent: 0n,
  trackedGlobalSpent: 0n,
  globalReserved: 0n,
  identities: Arr.makeBy(idCount, () => ({
    actualCost: 0n,
    trackedSpent: 0n,
    reserved: 0n,
    inFlight: 0,
    retries: 0,
  })),
  inFlightTxs: [],
});

const sortInFlight = (
  txs: ReadonlyArray<InFlightTx>
): ReadonlyArray<InFlightTx> =>
  kit.sortBy(txs, (t) => `${String(t.idIdx)}:${String(t.epoch)}:${t.reserved}`);

const canonicalStateKey = (state: MachineState): string => {
  const txBuckets: Array<Array<string>> = Arr.makeBy(
    state.identities.length,
    () => []
  );
  for (const tx of state.inFlightTxs) {
    const bucket = txBuckets[tx.idIdx];
    if (bucket !== undefined) {
      bucket.push(`${String(tx.epoch)}@${String(tx.reserved)}`);
    }
  }
  const perId = Arr.map(state.identities, (id, idx) => {
    const bucket = sortStrings(txBuckets[idx] ?? []);
    return `${String(id.actualCost)},${String(id.trackedSpent)},${String(id.reserved)},${String(id.inFlight)},${String(id.retries)}[${Arr.join(",")(bucket)}]`;
  });
  const sortedPerId = sortStrings(perId);
  return `${String(state.epoch)}|${String(state.actualWorkerSpent)}|${String(state.trackedGlobalSpent)}|${String(state.globalReserved)}|${Arr.join(";")(sortedPerId)}`;
};

const admitCheckCost = (
  cfg: ModelConfig
): { readonly idCost: bigint; readonly globalCost: bigint } => {
  const { settlement, pricing } = cfg;
  if (settlement.reservationMode === "reserve-before-submit") {
    return {
      idCost: pricing.reservationAmount,
      globalCost: pricing.reservationAmount,
    };
  }
  if (settlement.reservationMode === "debit-on-settle") {
    return {
      idCost: bigMax(
        pricing.identityRevertCharge,
        pricing.identitySuccessCharge
      ),
      globalCost: bigMax(pricing.workerRevertCost, pricing.workerSuccessCost),
    };
  }
  return { idCost: 0n, globalCost: 0n };
};

const canRetry = (cfg: ModelConfig, id: IdentityState): boolean =>
  id.actualCost > 0n && id.retries < cfg.limits.maxRetriesPerIdentity;

const canAdmit = (
  cfg: ModelConfig,
  state: MachineState,
  idIdx: number,
  isRetry: boolean
): boolean => {
  const { settlement, caps, limits } = cfg;
  const id = state.identities[idIdx];
  if (id === undefined) return false;
  if (isRetry && !canRetry(cfg, id)) return false;
  if (
    state.inFlightTxs.length >= settlement.maxConcurrentInFlight ||
    state.inFlightTxs.length >= limits.maxInFlight
  ) {
    return false;
  }
  if (
    settlement.maxConcurrentPerIdentity !== undefined &&
    id.inFlight >= settlement.maxConcurrentPerIdentity
  ) {
    return false;
  }
  const effectiveIdTracked = effectiveTrackedOnAdmit(
    cfg,
    id.trackedSpent,
    isRetry
  );
  const checks = admitCheckCost(cfg);
  if (settlement.perIdentityCapEnforcedOnAdmit) {
    if (settlement.reservationMode === "reserve-before-submit") {
      if (
        effectiveIdTracked + id.reserved + checks.idCost >
        caps.maxDailyCostPerIdentity
      ) {
        return false;
      }
    } else if (settlement.reservationMode === "debit-on-settle") {
      if (effectiveIdTracked + checks.idCost > caps.maxDailyCostPerIdentity) {
        return false;
      }
    } else if (effectiveIdTracked >= caps.maxDailyCostPerIdentity) {
      return false;
    }
  }
  if (settlement.globalCapEnforcedOnAdmit) {
    if (settlement.reservationMode === "reserve-before-submit") {
      if (
        state.trackedGlobalSpent + state.globalReserved + checks.globalCost >
        caps.globalDailyBudget
      ) {
        return false;
      }
    } else if (settlement.reservationMode === "debit-on-settle") {
      if (
        state.trackedGlobalSpent + checks.globalCost >
        caps.globalDailyBudget
      ) {
        return false;
      }
    } else if (state.trackedGlobalSpent >= caps.globalDailyBudget) {
      return false;
    }
  }
  return true;
};

const subClamp = (a: bigint, b: bigint): bigint => (a >= b ? a - b : 0n);

const effectiveTrackedOnAdmit = (
  cfg: ModelConfig,
  trackedSpent: bigint,
  isRetry: boolean
): bigint => {
  if (!isRetry) return trackedSpent;
  if (cfg.settlement.retryAccounting === "reset-on-retry") return 0n;
  if (cfg.settlement.retryAccounting === "drop-debit") {
    return subClamp(trackedSpent, cfg.pricing.identityRevertCharge);
  }
  return trackedSpent;
};

const applyAdmit = (
  cfg: ModelConfig,
  state: MachineState,
  idIdx: number,
  isRetry: boolean
): MachineState => {
  const { settlement, pricing } = cfg;
  const resAmt =
    settlement.reservationMode === "reserve-before-submit"
      ? pricing.reservationAmount
      : 0n;
  const identities = Arr.map(state.identities, (id, idx) => {
    if (idx !== idIdx) return id;
    const trackedSpent = effectiveTrackedOnAdmit(cfg, id.trackedSpent, isRetry);
    return {
      actualCost: id.actualCost,
      trackedSpent,
      reserved: id.reserved + resAmt,
      inFlight: id.inFlight + 1,
      retries: isRetry ? id.retries + 1 : id.retries,
    };
  });
  const inFlightTxs = sortInFlight([
    ...state.inFlightTxs,
    { idIdx, epoch: state.epoch, reserved: resAmt },
  ]);
  return {
    epoch: state.epoch,
    actualWorkerSpent: state.actualWorkerSpent,
    trackedGlobalSpent: state.trackedGlobalSpent,
    globalReserved: state.globalReserved + resAmt,
    identities,
    inFlightTxs,
  };
};

const applySettle = (
  cfg: ModelConfig,
  state: MachineState,
  txIdx: number,
  ok: boolean
): MachineState | null => {
  const tx = state.inFlightTxs[txIdx];
  if (tx === undefined) return null;
  const { pricing, settlement } = cfg;
  const releaseRes = ok || settlement.releaseReservationOnRevert;
  const workerCost = ok ? pricing.workerSuccessCost : pricing.workerRevertCost;
  const dropStale =
    tx.epoch !== state.epoch &&
    settlement.crossEpochSettlement === "drop-stale";

  let trackedGlobalSpent = state.trackedGlobalSpent;
  if (!dropStale) {
    if (ok) {
      trackedGlobalSpent += pricing.workerSuccessCost;
    } else if (settlement.globalOnRevert === "charge") {
      trackedGlobalSpent += pricing.workerRevertCost;
    } else if (settlement.globalOnRevert === "refund") {
      trackedGlobalSpent = subClamp(
        trackedGlobalSpent,
        pricing.workerRevertCost
      );
    }
  }

  const identities = Arr.map(state.identities, (id, idx) => {
    if (idx !== tx.idIdx) return id;
    let trackedSpent = id.trackedSpent;
    if (!dropStale) {
      if (ok) {
        trackedSpent += pricing.identitySuccessCharge;
      } else if (settlement.perIdentityOnRevert === "retain") {
        trackedSpent += pricing.identityRevertCharge;
      } else if (settlement.perIdentityOnRevert === "refund") {
        trackedSpent = subClamp(trackedSpent, pricing.identityRevertCharge);
      } else {
        trackedSpent = 0n;
      }
    }
    const reserved = releaseRes
      ? subClamp(id.reserved, tx.reserved)
      : id.reserved;
    return {
      actualCost: id.actualCost + workerCost,
      trackedSpent,
      reserved,
      inFlight: id.inFlight - 1,
      retries: id.retries,
    };
  });

  const globalReserved = releaseRes
    ? subClamp(state.globalReserved, tx.reserved)
    : state.globalReserved;

  const inFlightTxs = Arr.remove(state.inFlightTxs, txIdx);
  return {
    epoch: state.epoch,
    actualWorkerSpent: state.actualWorkerSpent + workerCost,
    trackedGlobalSpent,
    globalReserved,
    identities,
    inFlightTxs,
  };
};

const applyRollover = (cfg: ModelConfig, state: MachineState): MachineState => {
  const { epochRolloverResets } = cfg.settlement;
  const resetGlobal =
    epochRolloverResets === "both" || epochRolloverResets === "global-only";
  const resetId =
    epochRolloverResets === "both" ||
    epochRolloverResets === "per-identity-only";
  return {
    epoch: state.epoch + 1,
    actualWorkerSpent: 0n,
    trackedGlobalSpent: resetGlobal ? 0n : state.trackedGlobalSpent,
    globalReserved: state.globalReserved,
    identities: Arr.map(state.identities, (id) => ({
      actualCost: 0n,
      trackedSpent: resetId ? 0n : id.trackedSpent,
      reserved: id.reserved,
      inFlight: id.inFlight,
      retries: 0,
    })),
    inFlightTxs: state.inFlightTxs,
  };
};

const checkInvariant = (
  cfg: ModelConfig,
  state: MachineState
): BreachInfo | null => {
  for (let idx = 0; idx < state.identities.length; idx += 1) {
    const id = state.identities[idx];
    const name = cfg.identityIds[idx];
    if (id === undefined || name === undefined) continue;
    if (id.actualCost > MAX_U128) {
      return {
        code: "accounting-overflow",
        identity: name,
        epoch: state.epoch,
        observedCost: id.actualCost,
        limitCost: MAX_U128,
        message: `Identity ${name} actual daily cost ${String(id.actualCost)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
      };
    }
    if (id.trackedSpent > MAX_U128) {
      return {
        code: "accounting-overflow",
        identity: name,
        epoch: state.epoch,
        observedCost: id.trackedSpent,
        limitCost: MAX_U128,
        message: `Identity ${name} tracked spend ${String(id.trackedSpent)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
      };
    }
    if (id.reserved > MAX_U128) {
      return {
        code: "accounting-overflow",
        identity: name,
        epoch: state.epoch,
        observedCost: id.reserved,
        limitCost: MAX_U128,
        message: `Identity ${name} reserved balance ${String(id.reserved)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
      };
    }
    if (id.trackedSpent + id.reserved > MAX_U128) {
      return {
        code: "accounting-overflow",
        identity: name,
        epoch: state.epoch,
        observedCost: id.trackedSpent + id.reserved,
        limitCost: MAX_U128,
        message: `Identity ${name} tracked spend plus reservation ${String(id.trackedSpent + id.reserved)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
      };
    }
  }
  if (state.actualWorkerSpent > MAX_U128) {
    return {
      code: "accounting-overflow",
      identity: undefined,
      epoch: state.epoch,
      observedCost: state.actualWorkerSpent,
      limitCost: MAX_U128,
      message: `Global actual worker spend ${String(state.actualWorkerSpent)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
    };
  }
  if (state.trackedGlobalSpent > MAX_U128) {
    return {
      code: "accounting-overflow",
      identity: undefined,
      epoch: state.epoch,
      observedCost: state.trackedGlobalSpent,
      limitCost: MAX_U128,
      message: `Global tracked spend ${String(state.trackedGlobalSpent)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
    };
  }
  if (state.globalReserved > MAX_U128) {
    return {
      code: "accounting-overflow",
      identity: undefined,
      epoch: state.epoch,
      observedCost: state.globalReserved,
      limitCost: MAX_U128,
      message: `Global reserved balance ${String(state.globalReserved)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
    };
  }
  if (state.trackedGlobalSpent + state.globalReserved > MAX_U128) {
    return {
      code: "accounting-overflow",
      identity: undefined,
      epoch: state.epoch,
      observedCost: state.trackedGlobalSpent + state.globalReserved,
      limitCost: MAX_U128,
      message: `Global tracked spend plus reservation ${String(state.trackedGlobalSpent + state.globalReserved)} overflowed u128 maximum in epoch ${String(state.epoch)}`,
    };
  }
  for (let idx = 0; idx < state.identities.length; idx += 1) {
    const id = state.identities[idx];
    const name = cfg.identityIds[idx];
    if (id === undefined || name === undefined) continue;
    if (id.actualCost > cfg.caps.maxDailyCostPerIdentity) {
      return {
        code: "per-identity-daily-cost-exceeded",
        identity: name,
        epoch: state.epoch,
        observedCost: id.actualCost,
        limitCost: cfg.caps.maxDailyCostPerIdentity,
        message: `Identity ${name} caused actual daily cost ${String(id.actualCost)} exceeding cap ${String(cfg.caps.maxDailyCostPerIdentity)} in epoch ${String(state.epoch)}`,
      };
    }
  }
  if (state.actualWorkerSpent > cfg.caps.globalDailyBudget) {
    return {
      code: "global-daily-budget-exceeded",
      identity: undefined,
      epoch: state.epoch,
      observedCost: state.actualWorkerSpent,
      limitCost: cfg.caps.globalDailyBudget,
      message: `Global actual worker spend ${String(state.actualWorkerSpent)} exceeded globalDailyBudget ${String(cfg.caps.globalDailyBudget)} in epoch ${String(state.epoch)}`,
    };
  }
  if (state.actualWorkerSpent > cfg.caps.maxGlobalDailyDrain) {
    return {
      code: "global-drain-cap-exceeded",
      identity: undefined,
      epoch: state.epoch,
      observedCost: state.actualWorkerSpent,
      limitCost: cfg.caps.maxGlobalDailyDrain,
      message: `Global actual worker drain ${String(state.actualWorkerSpent)} exceeded maxGlobalDailyDrain ${String(cfg.caps.maxGlobalDailyDrain)} in epoch ${String(state.epoch)}`,
    };
  }
  return null;
};

const fmtAmount = (n: bigint): RevertCostObservedAmount => String(n);

const makeWitnessStep = (
  step: number,
  act: ConcreteAction,
  cfg: ModelConfig,
  post: MachineState
): RevertCostWitnessStep => {
  const idName =
    act.idIdx === undefined ? undefined : cfg.identityIds[act.idIdx];
  const idState =
    act.idIdx === undefined ? undefined : post.identities[act.idIdx];
  return {
    step,
    action: act.action,
    ...(idName === undefined ? {} : { identity: idName }),
    ...(act.ok === undefined ? {} : { ok: act.ok }),
    epoch: post.epoch,
    inFlightTotal: post.inFlightTxs.length,
    actualWorkerSpent: fmtAmount(post.actualWorkerSpent),
    trackedGlobalSpent: fmtAmount(post.trackedGlobalSpent),
    globalReserved: fmtAmount(post.globalReserved),
    ...(idState === undefined
      ? {}
      : {
          identityActualCost: fmtAmount(idState.actualCost),
          identityTrackedSpent: fmtAmount(idState.trackedSpent),
          identityReserved: fmtAmount(idState.reserved),
        }),
  };
};

const verifyWitnessReplay = (
  cfg: ModelConfig,
  actions: ReadonlyArray<ConcreteAction>,
  expected: BreachInfo
): boolean => {
  let state = initialMachineState(cfg.identityIds.length);
  for (const act of actions) {
    if (act.action === "admit" || act.action === "retry") {
      if (act.idIdx === undefined) return false;
      const isRetry = act.action === "retry";
      if (!canAdmit(cfg, state, act.idIdx, isRetry)) return false;
      state = applyAdmit(cfg, state, act.idIdx, isRetry);
    } else if (act.action === "settle") {
      if (act.txIdx === undefined || act.ok === undefined) return false;
      const next = applySettle(cfg, state, act.txIdx, act.ok);
      if (next === null) return false;
      state = next;
    } else {
      if (state.epoch + 1 >= cfg.epochs) return false;
      if (
        cfg.settlement.crossEpochSettlement === "wait-drain" &&
        state.inFlightTxs.length > 0
      ) {
        return false;
      }
      state = applyRollover(cfg, state);
    }
  }
  const actual = checkInvariant(cfg, state);
  return (
    actual !== null &&
    actual.code === expected.code &&
    actual.identity === expected.identity &&
    actual.observedCost === expected.observedCost &&
    actual.limitCost === expected.limitCost &&
    actual.epoch === expected.epoch
  );
};

interface BfsNode {
  readonly state: MachineState;
  readonly depth: number;
  readonly parent: number;
  readonly action: ConcreteAction | null;
}

interface BfsResult {
  readonly exploredStates: number;
  readonly exploredTransitions: number;
  readonly maxObservedIdentityCost: bigint;
  readonly maxObservedGlobalDrain: bigint;
  readonly maxObservedInFlight: number;
  readonly breach: BreachInfo | null;
  readonly witnessActions: ReadonlyArray<ConcreteAction> | null;
  readonly witnessSteps: ReadonlyArray<RevertCostWitnessStep> | null;
  readonly witnessTruncated: boolean;
  readonly witnessReplayOk: boolean;
  readonly limitCode: "state-limit-exceeded" | "step-limit-exceeded" | null;
}

const buildWitnessFromNodes = (
  nodes: ReadonlyArray<BfsNode>,
  leafIdx: number,
  cfg: ModelConfig
): {
  readonly actions: ReadonlyArray<ConcreteAction>;
  readonly steps: ReadonlyArray<RevertCostWitnessStep>;
  readonly truncated: boolean;
} => {
  const rev: Array<{
    readonly act: ConcreteAction;
    readonly post: MachineState;
  }> = [];
  let cur = leafIdx;
  while (cur >= 0) {
    const node = nodes[cur];
    if (node === undefined || node.action === null) break;
    rev.push({ act: node.action, post: node.state });
    cur = node.parent;
  }
  rev.reverse();
  const actions = Arr.map(rev, (r) => r.act);
  const fullSteps = Arr.map(rev, (r, idx) =>
    makeWitnessStep(idx, r.act, cfg, r.post)
  );
  const truncated = fullSteps.length > cfg.limits.maxWitnessSteps;
  const steps = truncated
    ? Arr.take(cfg.limits.maxWitnessSteps)(fullSteps)
    : fullSteps;
  return { actions, steps, truncated };
};

const runModelBfs = (
  cfg: ModelConfig,
  allowSuccess: boolean,
  maxDepthCap?: number
): BfsResult => {
  const root = initialMachineState(cfg.identityIds.length);
  const nodes: Array<BfsNode> = [
    { state: root, depth: 0, parent: -1, action: null },
  ];
  const visited = new Set<string>([canonicalStateKey(root)]);
  let head = 0;
  let exploredTransitions = 0;
  let maxObservedIdentityCost = 0n;
  let maxObservedGlobalDrain = 0n;
  let maxObservedInFlight = 0;

  const observeState = (st: MachineState): void => {
    if (st.actualWorkerSpent > maxObservedGlobalDrain) {
      maxObservedGlobalDrain = st.actualWorkerSpent;
    }
    if (st.inFlightTxs.length > maxObservedInFlight) {
      maxObservedInFlight = st.inFlightTxs.length;
    }
    for (const id of st.identities) {
      if (id.actualCost > maxObservedIdentityCost) {
        maxObservedIdentityCost = id.actualCost;
      }
    }
  };

  while (head < nodes.length) {
    const current = nodes[head];
    const parentIdx = head;
    head += 1;
    if (current === undefined) break;
    if (maxDepthCap !== undefined && current.depth >= maxDepthCap) continue;
    const st = current.state;

    const candidates: Array<{
      readonly act: ConcreteAction;
      readonly next: MachineState;
    }> = [];

    for (let idIdx = 0; idIdx < cfg.identityIds.length; idIdx += 1) {
      if (canAdmit(cfg, st, idIdx, false)) {
        candidates.push({
          act: {
            action: "admit",
            idIdx,
            ok: undefined,
            txIdx: undefined,
          },
          next: applyAdmit(cfg, st, idIdx, false),
        });
      }
    }

    const seenTxKey = new Set<string>();
    for (let txIdx = 0; txIdx < st.inFlightTxs.length; txIdx += 1) {
      const tx = st.inFlightTxs[txIdx];
      if (tx === undefined) continue;
      const txKey = `${String(tx.idIdx)}:${String(tx.epoch)}:${String(tx.reserved)}`;
      if (seenTxKey.has(txKey)) continue;
      seenTxKey.add(txKey);
      const revNext = applySettle(cfg, st, txIdx, false);
      if (revNext !== null) {
        candidates.push({
          act: {
            action: "settle",
            idIdx: tx.idIdx,
            ok: false,
            txIdx,
          },
          next: revNext,
        });
      }
      if (allowSuccess) {
        const okNext = applySettle(cfg, st, txIdx, true);
        if (okNext !== null) {
          candidates.push({
            act: {
              action: "settle",
              idIdx: tx.idIdx,
              ok: true,
              txIdx,
            },
            next: okNext,
          });
        }
      }
    }

    for (let idIdx = 0; idIdx < cfg.identityIds.length; idIdx += 1) {
      if (canAdmit(cfg, st, idIdx, true)) {
        candidates.push({
          act: {
            action: "retry",
            idIdx,
            ok: undefined,
            txIdx: undefined,
          },
          next: applyAdmit(cfg, st, idIdx, true),
        });
      }
    }

    if (
      st.epoch + 1 < cfg.epochs &&
      (cfg.settlement.crossEpochSettlement !== "wait-drain" ||
        st.inFlightTxs.length === 0)
    ) {
      candidates.push({
        act: {
          action: "rollover",
          idIdx: undefined,
          ok: undefined,
          txIdx: undefined,
        },
        next: applyRollover(cfg, st),
      });
    }

    for (const cand of candidates) {
      exploredTransitions += 1;
      const nextDepth = current.depth + 1;
      if (nextDepth > cfg.limits.maxSteps) {
        return {
          exploredStates: visited.size,
          exploredTransitions,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessActions: null,
          witnessSteps: null,
          witnessTruncated: false,
          witnessReplayOk: true,
          limitCode: "step-limit-exceeded",
        };
      }
      observeState(cand.next);
      const breach = checkInvariant(cfg, cand.next);
      if (breach !== null) {
        const leafIdx = nodes.length;
        nodes.push({
          state: cand.next,
          depth: nextDepth,
          parent: parentIdx,
          action: cand.act,
        });
        const built = buildWitnessFromNodes(nodes, leafIdx, cfg);
        const replayOk = verifyWitnessReplay(cfg, built.actions, breach);
        return {
          exploredStates: visited.size,
          exploredTransitions,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach,
          witnessActions: built.actions,
          witnessSteps: built.steps,
          witnessTruncated: built.truncated,
          witnessReplayOk: replayOk,
          limitCode: null,
        };
      }
      const key = canonicalStateKey(cand.next);
      if (visited.has(key)) continue;
      if (visited.size >= cfg.limits.maxStates) {
        return {
          exploredStates: visited.size,
          exploredTransitions,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessActions: null,
          witnessSteps: null,
          witnessTruncated: false,
          witnessReplayOk: true,
          limitCode: "state-limit-exceeded",
        };
      }
      visited.add(key);
      nodes.push({
        state: cand.next,
        depth: nextDepth,
        parent: parentIdx,
        action: cand.act,
      });
    }
  }

  return {
    exploredStates: visited.size,
    exploredTransitions,
    maxObservedIdentityCost,
    maxObservedGlobalDrain,
    maxObservedInFlight,
    breach: null,
    witnessActions: null,
    witnessSteps: null,
    witnessTruncated: false,
    witnessReplayOk: true,
    limitCode: null,
  };
};

interface ScheduleResult {
  readonly stepsExecuted: number;
  readonly maxObservedIdentityCost: bigint;
  readonly maxObservedGlobalDrain: bigint;
  readonly maxObservedInFlight: number;
  readonly breach: BreachInfo | null;
  readonly witnessSteps: ReadonlyArray<RevertCostWitnessStep> | null;
  readonly witnessTruncated: boolean;
}

const replaySchedule = (
  cfg: ModelConfig,
  schedule: RevertCostFaultSchedule,
  idIndexMap: ReadonlyMap<string, number>,
  violations: Array<AdversarialRevertCostFinding>
): ScheduleResult => {
  let state = initialMachineState(cfg.identityIds.length);
  let maxObservedIdentityCost = 0n;
  let maxObservedGlobalDrain = 0n;
  let maxObservedInFlight = 0;
  let stepsExecuted = 0;
  const witness: Array<RevertCostWitnessStep> = [];

  for (let i = 0; i < schedule.events.length; i += 1) {
    const ev = schedule.events[i];
    if (ev === undefined) continue;
    if (ev.action === "rollover") {
      if (ev.identity !== undefined || ev.ok !== undefined) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          message: `Rollover event ${String(i)} in schedule ${schedule.id} must not set identity or ok`,
        });
        return {
          stepsExecuted,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessSteps: null,
          witnessTruncated: false,
        };
      }
      if (state.epoch + 1 >= cfg.epochs) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          message: `Rollover event ${String(i)} in schedule ${schedule.id} exceeds declared epochs (${String(cfg.epochs)})`,
        });
        return {
          stepsExecuted,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessSteps: null,
          witnessTruncated: false,
        };
      }
      if (
        cfg.settlement.crossEpochSettlement === "wait-drain" &&
        state.inFlightTxs.length > 0
      ) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          message: `Rollover event ${String(i)} in schedule ${schedule.id} requires empty in-flight queue under wait-drain`,
        });
        return {
          stepsExecuted,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessSteps: null,
          witnessTruncated: false,
        };
      }
      state = applyRollover(cfg, state);
      stepsExecuted += 1;
      witness.push(
        makeWitnessStep(
          witness.length,
          {
            action: "rollover",
            idIdx: undefined,
            ok: undefined,
            txIdx: undefined,
          },
          cfg,
          state
        )
      );
      continue;
    }

    if (ev.identity === undefined) {
      violations.push({
        code: "malformed-schedule-event",
        schedule: schedule.id,
        message: `Event ${String(i)} (${ev.action}) in schedule ${schedule.id} requires identity`,
      });
      return {
        stepsExecuted,
        maxObservedIdentityCost,
        maxObservedGlobalDrain,
        maxObservedInFlight,
        breach: null,
        witnessSteps: null,
        witnessTruncated: false,
      };
    }
    const idIdx = idIndexMap.get(ev.identity);
    if (idIdx === undefined) {
      violations.push({
        code: "unknown-schedule-identity",
        schedule: schedule.id,
        identity: ev.identity,
        message: `Event ${String(i)} in schedule ${schedule.id} references unknown identity ${ev.identity}`,
      });
      return {
        stepsExecuted,
        maxObservedIdentityCost,
        maxObservedGlobalDrain,
        maxObservedInFlight,
        breach: null,
        witnessSteps: null,
        witnessTruncated: false,
      };
    }

    if (ev.action === "admit" || ev.action === "retry") {
      if (ev.ok !== undefined) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          identity: ev.identity,
          message: `Event ${String(i)} (${ev.action}) in schedule ${schedule.id} must not set ok`,
        });
        return {
          stepsExecuted,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessSteps: null,
          witnessTruncated: false,
        };
      }
      const isRetry = ev.action === "retry";
      const idState = state.identities[idIdx];
      if (isRetry && (idState === undefined || !canRetry(cfg, idState))) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          identity: ev.identity,
          message: `Retry event ${String(i)} in schedule ${schedule.id} for ${ev.identity} requires prior spend and available retry budget`,
        });
        return {
          stepsExecuted,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessSteps: null,
          witnessTruncated: false,
        };
      }
      if (!canAdmit(cfg, state, idIdx, isRetry)) {
        continue;
      }
      state = applyAdmit(cfg, state, idIdx, isRetry);
      stepsExecuted += 1;
      witness.push(
        makeWitnessStep(
          witness.length,
          { action: ev.action, idIdx, ok: undefined, txIdx: undefined },
          cfg,
          state
        )
      );
    } else {
      if (ev.ok === undefined) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          identity: ev.identity,
          message: `Settle event ${String(i)} in schedule ${schedule.id} requires ok`,
        });
        return {
          stepsExecuted,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessSteps: null,
          witnessTruncated: false,
        };
      }
      const txIdx = Arr.findFirstIndex(
        state.inFlightTxs,
        (tx) => tx.idIdx === idIdx
      );
      if (Option.isNone(txIdx)) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          identity: ev.identity,
          message: `Settle event ${String(i)} in schedule ${schedule.id} has no in-flight tx for ${ev.identity}`,
        });
        return {
          stepsExecuted,
          maxObservedIdentityCost,
          maxObservedGlobalDrain,
          maxObservedInFlight,
          breach: null,
          witnessSteps: null,
          witnessTruncated: false,
        };
      }
      const next = applySettle(cfg, state, txIdx.value, ev.ok);
      if (next === null) continue;
      state = next;
      stepsExecuted += 1;
      witness.push(
        makeWitnessStep(
          witness.length,
          { action: "settle", idIdx, ok: ev.ok, txIdx: txIdx.value },
          cfg,
          state
        )
      );
    }

    if (state.actualWorkerSpent > maxObservedGlobalDrain) {
      maxObservedGlobalDrain = state.actualWorkerSpent;
    }
    if (state.inFlightTxs.length > maxObservedInFlight) {
      maxObservedInFlight = state.inFlightTxs.length;
    }
    for (const id of state.identities) {
      if (id.actualCost > maxObservedIdentityCost) {
        maxObservedIdentityCost = id.actualCost;
      }
    }

    const breach = checkInvariant(cfg, state);
    if (breach !== null) {
      const truncated = witness.length > cfg.limits.maxWitnessSteps;
      const steps = truncated
        ? Arr.take(cfg.limits.maxWitnessSteps)(witness)
        : witness;
      return {
        stepsExecuted,
        maxObservedIdentityCost,
        maxObservedGlobalDrain,
        maxObservedInFlight,
        breach,
        witnessSteps: steps,
        witnessTruncated: truncated,
      };
    }
  }

  return {
    stepsExecuted,
    maxObservedIdentityCost,
    maxObservedGlobalDrain,
    maxObservedInFlight,
    breach: null,
    witnessSteps: null,
    witnessTruncated: false,
  };
};

const validateSuppliedSources = (
  sources: ReadonlyArray<AdversarialRevertCostSource>,
  violations: Array<AdversarialRevertCostFinding>
): boolean => {
  let ok = true;
  let malformedPathCount = 0;
  const malformedContentPaths = new Set<string>();
  let malformedContentAnonCount = 0;
  const seenPaths = new Set<string>();
  const duplicatePaths = new Set<string>();

  for (const s of sources) {
    if (!s.path.isWellFormed()) {
      malformedPathCount += 1;
      ok = false;
    } else {
      if (seenPaths.has(s.path)) duplicatePaths.add(s.path);
      seenPaths.add(s.path);
    }
    if (s.content !== null && !s.content.isWellFormed()) {
      ok = false;
      if (isNonBlankWellFormed(s.path)) {
        malformedContentPaths.add(s.path);
      } else {
        malformedContentAnonCount += 1;
      }
    }
  }

  if (malformedPathCount > 0) {
    violations.push({
      code: "invalid-input",
      schedule: "<sources>",
      message: "Supplied source path contains malformed UTF-16",
    });
  }
  for (const pathName of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(malformedContentPaths))
  )) {
    violations.push({
      code: "invalid-input",
      schedule: "<sources>",
      message: `Supplied source content for ${pathName} contains malformed UTF-16`,
    });
  }
  if (malformedContentAnonCount > 0) {
    violations.push({
      code: "invalid-input",
      schedule: "<sources>",
      message: "Supplied source content contains malformed UTF-16",
    });
  }
  if (duplicatePaths.size > 0) {
    ok = false;
    for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
      sortStrings(Arr.fromIterable(duplicatePaths))
    )) {
      const label = isNonBlankWellFormed(dup) ? dup : "<path>";
      violations.push({
        code: "invalid-input",
        schedule: "<sources>",
        message: `Duplicate source path ${label} provided in sources`,
      });
    }
  }
  return ok;
};

const verifySources = (
  specs: ReadonlyArray<AdversarialRevertCostSourceSpec>,
  sources: ReadonlyArray<AdversarialRevertCostSource>,
  violations: Array<AdversarialRevertCostFinding>
): void => {
  const sourceMap = new Map(
    Arr.map(sources, (s) => [s.path, s.content] as const)
  );
  const strippedCache = new Map<string, string>();
  const checkedSpecs = new Set<string>();
  for (const spec of specs) {
    const specKey = canonicalSourceSpecKey(spec);
    if (checkedSpecs.has(specKey)) continue;
    checkedSpecs.add(specKey);
    const content = sourceMap.get(spec.path) ?? null;
    if (content === null) {
      violations.push({
        code: "unresolved-source",
        schedule: "<sources>",
        message: `Guard source ${spec.path} for role ${spec.role} is missing or unreadable`,
      });
      continue;
    }
    const cacheKey = `${spec.target}\0${spec.path}`;
    let stripped = strippedCache.get(cacheKey);
    if (stripped === undefined) {
      stripped = stripCommentsAndStrings(content, spec.target);
      strippedCache.set(cacheKey, stripped);
    }
    if (!containsSymbolInStripped(stripped, spec.symbol)) {
      violations.push({
        code: "unwired-guard-symbol",
        schedule: "<sources>",
        message: `Guard symbol ${spec.symbol} (${spec.role}) is not present in ${spec.path}`,
      });
    }
  }
};

const checkStructuralPolicy = (
  cfg: ModelConfig,
  violations: Array<AdversarialRevertCostFinding>
): void => {
  const { pricing, settlement, epochs } = cfg;
  if (pricing.workerSuccessCost === 0n && pricing.workerRevertCost === 0n) {
    violations.push({
      code: "vacuous-pricing",
      schedule: "<policy>",
      message:
        "Pricing declares zero worker cost for both success and revert transitions",
    });
    return;
  }

  const maxWorkerCost = bigMax(
    pricing.workerRevertCost,
    pricing.workerSuccessCost
  );

  if (settlement.perIdentityOnRevert === "reset-to-zero") {
    violations.push({
      code: "per-identity-revert-cap-reset",
      schedule: "<policy>",
      observedCost: "0",
      limitCost: String(
        pricing.workerRevertCost > 0n ? pricing.workerRevertCost : maxWorkerCost
      ),
      message:
        "settle(ok: false) resets per-identity daily cap spend to zero, erasing previously accumulated spend",
    });
  } else if (settlement.perIdentityOnRevert === "refund") {
    violations.push({
      code: "per-identity-revert-refund",
      schedule: "<policy>",
      observedCost: "0",
      limitCost: String(
        pricing.workerRevertCost > 0n ? pricing.workerRevertCost : maxWorkerCost
      ),
      message:
        "settle(ok: false) refunds per-identity daily cap spend, erasing previously accumulated spend",
    });
  } else if (pricing.identityRevertCharge < pricing.workerRevertCost) {
    violations.push({
      code: "per-identity-revert-undercharged",
      schedule: "<policy>",
      observedCost: String(pricing.identityRevertCharge),
      limitCost: String(pricing.workerRevertCost),
      message: `Per-identity revert charge ${String(pricing.identityRevertCharge)} is below worker revert cost ${String(pricing.workerRevertCost)}`,
    });
  }

  if (
    settlement.globalOnRevert === "refund" ||
    (pricing.workerRevertCost > 0n && settlement.globalOnRevert !== "charge")
  ) {
    violations.push({
      code: "global-revert-undercharged",
      schedule: "<policy>",
      observedCost: "0",
      limitCost: String(
        pricing.workerRevertCost > 0n ? pricing.workerRevertCost : maxWorkerCost
      ),
      message: `settle(ok: false) uses globalOnRevert=${settlement.globalOnRevert} without preserving global spend accounting`,
    });
  }

  if (settlement.retryAccounting !== "accumulate") {
    violations.push({
      code: "retry-accounting-loss",
      schedule: "<policy>",
      message: `Retry accounting mode ${settlement.retryAccounting} drops prior debit accounting on retries`,
    });
  }

  if (
    !settlement.perIdentityCapEnforcedOnAdmit ||
    !settlement.globalCapEnforcedOnAdmit
  ) {
    violations.push({
      code: "admit-cap-bypass",
      schedule: "<policy>",
      message:
        "Admission gate must enforce both per-identity and global daily caps before submission",
    });
  }

  if (
    (settlement.reservationMode !== "reserve-before-submit" &&
      settlement.maxConcurrentInFlight > 1) ||
    (settlement.reservationMode === "reserve-before-submit" &&
      pricing.reservationAmount < maxWorkerCost)
  ) {
    violations.push({
      code: "unbounded-concurrent-reservations",
      schedule: "<policy>",
      observedCost: String(
        settlement.reservationMode === "reserve-before-submit"
          ? pricing.reservationAmount
          : 0n
      ),
      limitCost: String(maxWorkerCost),
      message:
        "In-flight reservations do not fully cover worst-case worker cost before concurrent admission",
    });
  }

  if (epochs > 1 && settlement.epochRolloverResets !== "both") {
    violations.push({
      code: "epoch-rollover-accounting-leak",
      schedule: "<policy>",
      message: `Multi-epoch rollover mode ${settlement.epochRolloverResets} does not reset both per-identity and global budgets together`,
    });
  }

  if (epochs > 1 && settlement.crossEpochSettlement === "drop-stale") {
    violations.push({
      code: "cross-epoch-accounting-leak",
      schedule: "<policy>",
      message:
        "Cross-epoch settlement drops stale in-flight debits across day rollover boundaries",
    });
  }
};

const resolveLimits = (
  limits: AdversarialRevertCostLimits | undefined
): EffectiveLimits => ({
  maxIdentities:
    limits?.maxIdentities ?? DEFAULT_REVERT_COST_LIMITS.maxIdentities,
  maxEpochs: limits?.maxEpochs ?? DEFAULT_REVERT_COST_LIMITS.maxEpochs,
  maxInFlight: limits?.maxInFlight ?? DEFAULT_REVERT_COST_LIMITS.maxInFlight,
  maxSteps: limits?.maxSteps ?? DEFAULT_REVERT_COST_LIMITS.maxSteps,
  maxStates: limits?.maxStates ?? DEFAULT_REVERT_COST_LIMITS.maxStates,
  maxWitnessSteps:
    limits?.maxWitnessSteps ?? DEFAULT_REVERT_COST_LIMITS.maxWitnessSteps,
  maxScheduleEvents:
    limits?.maxScheduleEvents ?? DEFAULT_REVERT_COST_LIMITS.maxScheduleEvents,
  maxRetriesPerIdentity:
    limits?.maxRetriesPerIdentity ??
    DEFAULT_REVERT_COST_LIMITS.maxRetriesPerIdentity,
});

const evaluateDecoded = (
  input: AdversarialRevertCostInput,
  sources?: ReadonlyArray<AdversarialRevertCostSource>
): AdversarialRevertCostVerdict => {
  const violations: Array<AdversarialRevertCostFinding> = [];
  const limits = resolveLimits(input.limits);
  const epochs = input.epochs ?? 1;
  const inputDigest = computeAdversarialRevertCostInputDigest(input);
  const sourcesDigest =
    sources === undefined
      ? null
      : computeAdversarialRevertCostSourcesDigest(sources);

  const sortedRawIds = sortStrings(input.identities);
  const uniqueIds = Arr.dedupe(sortedRawIds);
  if (uniqueIds.length !== sortedRawIds.length) {
    const seen = new Set<string>();
    const dupes = new Set<string>();
    for (const id of sortedRawIds) {
      if (seen.has(id)) dupes.add(id);
      seen.add(id);
    }
    for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
      sortStrings(Arr.fromIterable(dupes))
    )) {
      violations.push({
        code: "duplicate-identity",
        schedule: "<input>",
        identity: dup,
        message: `Duplicate identity ${dup} declared in identities`,
      });
    }
  }

  const sortedSchedules =
    input.schedules === undefined
      ? []
      : kit.sortBy(input.schedules, canonicalScheduleKey);
  const scheduleSeen = new Set<string>();
  const scheduleDupes = new Set<string>();
  for (const sc of sortedSchedules) {
    if (scheduleSeen.has(sc.id)) scheduleDupes.add(sc.id);
    scheduleSeen.add(sc.id);
  }
  for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(scheduleDupes))
  )) {
    violations.push({
      code: "duplicate-schedule",
      schedule: dup,
      message: `Duplicate fault schedule id ${dup}`,
    });
  }

  const sortedSourceSpecs =
    input.sources === undefined
      ? []
      : kit.sortBy(input.sources, canonicalSourceSpecKey);
  const specSeen = new Set<string>();
  const specDupes = new Set<string>();
  for (const spec of sortedSourceSpecs) {
    const key = canonicalSourceSpecKey(spec);
    if (specSeen.has(key)) specDupes.add(key);
    specSeen.add(key);
  }
  for (const dup of Arr.take(MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS)(
    sortStrings(Arr.fromIterable(specDupes))
  )) {
    violations.push({
      code: "duplicate-source-spec",
      schedule: "<sources>",
      message: `Duplicate source guard spec ${dup}`,
    });
  }

  if (sources !== undefined) {
    const suppliedSourcesValid = validateSuppliedSources(sources, violations);
    if (suppliedSourcesValid && sortedSourceSpecs.length > 0) {
      verifySources(sortedSourceSpecs, sources, violations);
    }
  }

  if (uniqueIds.length > limits.maxIdentities) {
    violations.push({
      code: "state-limit-exceeded",
      schedule: "<limits>",
      message: `Identity count ${String(uniqueIds.length)} exceeds maxIdentities limit ${String(limits.maxIdentities)}`,
    });
  }
  if (epochs > limits.maxEpochs) {
    violations.push({
      code: "state-limit-exceeded",
      schedule: "<limits>",
      message: `Epoch count ${String(epochs)} exceeds maxEpochs limit ${String(limits.maxEpochs)}`,
    });
  }
  if (input.settlement.maxConcurrentInFlight > limits.maxInFlight) {
    violations.push({
      code: "state-limit-exceeded",
      schedule: "<limits>",
      message: `maxConcurrentInFlight ${String(input.settlement.maxConcurrentInFlight)} exceeds maxInFlight limit ${String(limits.maxInFlight)}`,
    });
  }
  if (sortedSchedules.length > MAX_REVERT_COST_SCHEDULES) {
    violations.push({
      code: "step-limit-exceeded",
      schedule: "<limits>",
      message: `Schedule count ${String(sortedSchedules.length)} exceeds limit ${String(MAX_REVERT_COST_SCHEDULES)}`,
    });
  }
  for (const sc of sortedSchedules) {
    if (sc.events.length > limits.maxScheduleEvents) {
      violations.push({
        code: "step-limit-exceeded",
        schedule: sc.id,
        message: `Schedule ${sc.id} event count ${String(sc.events.length)} exceeds maxScheduleEvents limit ${String(limits.maxScheduleEvents)}`,
      });
    }
  }

  const cfg: ModelConfig = {
    identityIds: uniqueIds,
    epochs,
    pricing: {
      workerSuccessCost: BigInt(input.pricing.workerSuccessCost),
      workerRevertCost: BigInt(input.pricing.workerRevertCost),
      identitySuccessCharge: BigInt(input.pricing.identitySuccessCharge),
      identityRevertCharge: BigInt(input.pricing.identityRevertCharge),
      reservationAmount: BigInt(input.pricing.reservationAmount),
    },
    caps: {
      maxDailyCostPerIdentity: BigInt(input.caps.maxDailyCostPerIdentity),
      globalDailyBudget: BigInt(input.caps.globalDailyBudget),
      maxGlobalDailyDrain: BigInt(input.caps.maxGlobalDailyDrain),
    },
    settlement: input.settlement,
    limits,
  };

  checkStructuralPolicy(cfg, violations);

  let exploredStates = 0;
  let exploredTransitions = 0;
  let maxObservedIdentityCost = 0n;
  let maxObservedGlobalDrain = 0n;
  let maxObservedInFlight = 0;
  let shortestCounterexample: ReadonlyArray<RevertCostWitnessStep> | null =
    null;
  let counterexampleTruncated = false;
  let shortestLength = Number.MAX_SAFE_INTEGER;
  const checkedSchedules: Array<string> = [];

  const recordCandidateWitness = (
    steps: ReadonlyArray<RevertCostWitnessStep> | null,
    truncated: boolean,
    fullLen: number
  ): void => {
    if (steps === null) return;
    if (fullLen < shortestLength) {
      shortestLength = fullLen;
      shortestCounterexample = steps;
      counterexampleTruncated = truncated;
    }
  };

  const recordBfsResult = (
    scheduleName: "adversary-100pct-revert" | "adversary-mixed-fault",
    res: BfsResult
  ): number | null => {
    exploredStates += res.exploredStates;
    exploredTransitions += res.exploredTransitions;
    maxObservedIdentityCost = bigMax(
      maxObservedIdentityCost,
      res.maxObservedIdentityCost
    );
    maxObservedGlobalDrain = bigMax(
      maxObservedGlobalDrain,
      res.maxObservedGlobalDrain
    );
    maxObservedInFlight = Math.max(
      maxObservedInFlight,
      res.maxObservedInFlight
    );
    if (res.limitCode !== null) {
      violations.push({
        code: res.limitCode,
        schedule: scheduleName,
        message: `${scheduleName} BFS exceeded ${res.limitCode === "state-limit-exceeded" ? `maxStates (${String(limits.maxStates)})` : `maxSteps (${String(limits.maxSteps)})`} without completing proof`,
      });
      return null;
    }
    if (res.breach !== null) {
      violations.push({
        code: res.breach.code,
        schedule: scheduleName,
        ...(res.breach.identity === undefined
          ? {}
          : { identity: res.breach.identity }),
        epoch: res.breach.epoch,
        observedCost: fmtAmount(res.breach.observedCost),
        limitCost: fmtAmount(res.breach.limitCost),
        message: res.breach.message,
      });
      if (!res.witnessReplayOk) {
        violations.push({
          code: "witness-replay-mismatch",
          schedule: scheduleName,
          message: `Reconstructed ${scheduleName} witness failed deterministic replay check`,
        });
      }
      const fullLen =
        res.witnessActions?.length ?? res.witnessSteps?.length ?? 0;
      recordCandidateWitness(res.witnessSteps, res.witnessTruncated, fullLen);
      return fullLen;
    }
    return null;
  };

  const canRunBfs =
    uniqueIds.length <= limits.maxIdentities &&
    epochs <= limits.maxEpochs &&
    input.settlement.maxConcurrentInFlight <= limits.maxInFlight &&
    (cfg.pricing.workerSuccessCost > 0n || cfg.pricing.workerRevertCost > 0n);

  if (canRunBfs) {
    checkedSchedules.push("adversary-100pct-revert");
    const revRes = runModelBfs(cfg, false);
    const revWitnessLen = recordBfsResult("adversary-100pct-revert", revRes);
    if (revRes.limitCode === null) {
      if (revWitnessLen === null) {
        checkedSchedules.push("adversary-mixed-fault");
        const mixedRes = runModelBfs(cfg, true);
        recordBfsResult("adversary-mixed-fault", mixedRes);
      } else if (revWitnessLen > 2) {
        checkedSchedules.push("adversary-mixed-fault");
        const mixedRes = runModelBfs(cfg, true, revWitnessLen - 1);
        recordBfsResult("adversary-mixed-fault", mixedRes);
      }
    }
  }

  const idIndexMap = new Map(
    Arr.map(uniqueIds, (id, idx) => [id, idx] as const)
  );
  const schedulesToReplay =
    sortedSchedules.length <= MAX_REVERT_COST_SCHEDULES
      ? sortedSchedules
      : Arr.take(MAX_REVERT_COST_SCHEDULES)(sortedSchedules);
  for (const sc of schedulesToReplay) {
    if (sc.events.length > limits.maxScheduleEvents) continue;
    checkedSchedules.push(sc.id);
    const scRes = replaySchedule(cfg, sc, idIndexMap, violations);
    exploredTransitions += scRes.stepsExecuted;
    maxObservedIdentityCost = bigMax(
      maxObservedIdentityCost,
      scRes.maxObservedIdentityCost
    );
    maxObservedGlobalDrain = bigMax(
      maxObservedGlobalDrain,
      scRes.maxObservedGlobalDrain
    );
    maxObservedInFlight = Math.max(
      maxObservedInFlight,
      scRes.maxObservedInFlight
    );
    if (scRes.breach !== null) {
      violations.push({
        code:
          scRes.breach.code === "accounting-overflow"
            ? "accounting-overflow"
            : "schedule-invariant-violation",
        schedule: sc.id,
        ...(scRes.breach.identity === undefined
          ? {}
          : { identity: scRes.breach.identity }),
        epoch: scRes.breach.epoch,
        observedCost: fmtAmount(scRes.breach.observedCost),
        limitCost: fmtAmount(scRes.breach.limitCost),
        message: scRes.breach.message,
      });
      recordCandidateWitness(
        scRes.witnessSteps,
        scRes.witnessTruncated,
        scRes.stepsExecuted
      );
    }
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest,
    sourcesDigest,
    checkedIdentities: uniqueIds,
    checkedSchedules,
    totals: {
      identities: uniqueIds.length,
      epochs,
      exploredStates,
      exploredTransitions,
      schedulesChecked: checkedSchedules.length,
      maxObservedIdentityCost: fmtAmount(maxObservedIdentityCost),
      maxObservedGlobalDrain: fmtAmount(maxObservedGlobalDrain),
      maxObservedInFlight,
    },
    shortestCounterexample,
    counterexampleTruncated,
    violations,
  });
};

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

export const evaluateAdversarialRevertCostSeam = (
  raw: unknown
): AdversarialRevertCostVerdict => {
  const boundsErr = checkRawInputBounds(raw);
  if (boundsErr !== null)
    return refuseWithSeamId(
      `Invalid adversarial-revert-cost input: ${boundsErr}`,
      extractSeamId(raw)
    );
  const decoded = decodeAdversarialRevertCostInput(raw);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid adversarial-revert-cost input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success);
};

export const evaluateAdversarialRevertCostSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<AdversarialRevertCostSource>;
}): AdversarialRevertCostVerdict => {
  const boundsErr = checkRawInputBounds(input.input);
  if (boundsErr !== null)
    return refuseWithSeamId(
      `Invalid adversarial-revert-cost input: ${boundsErr}`,
      extractSeamId(input.input)
    );
  const sourcesBoundsErr = checkRawSourcesBounds(input.sources);
  if (sourcesBoundsErr !== null)
    return refuseWithSeamId(
      `Invalid adversarial-revert-cost sources: ${sourcesBoundsErr}`,
      extractSeamId(input.input)
    );
  const decoded = decodeAdversarialRevertCostInput(input.input);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid adversarial-revert-cost input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateAdversarialRevertCostSeamJson = (
  raw: string
): AdversarialRevertCostVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseAdversarialRevertCost(parsed.failure.message);
  return evaluateAdversarialRevertCostSeam(parsed.success);
};
