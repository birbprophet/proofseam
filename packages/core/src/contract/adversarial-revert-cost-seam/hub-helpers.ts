import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { canonicalJson } from "../receipt.ts";
import { isNonBlankWellFormed } from "../seam-value.ts";
import { parseStrictJson } from "../strict-json.ts";
import { digestOf, type Sha256Digest as H, kit } from "../text.ts";
import { evalOps, type EvalRunTotals } from "./evaluate-helpers.ts";
import {
  type BfsResult,
  type BreachInfo,
  type EffectiveLimits,
  type IdentityState,
  type MachineState,
  type ModelConfig,
  modelOps,
  resolveLimits,
  type ScheduleResult,
} from "./model.ts";
import {
  type AdversarialRevertCostSource,
  type AdversarialRevertCostTargetKind,
  type AdversarialRevertCostTotals,
  canonicalSourceSpecKey,
  checkRawInputBounds,
  EMPTY_TOTALS,
  extractSeamId,
  type FindingShape,
  type InputShape,
  MAX_U128,
  type RevertCostFaultSchedule,
  type RevertCostObservedAmount,
  type RevertCostWitnessStep,
  sortStrings,
  type SourceSpecShape,
  type VerdictShape,
} from "./schema.ts";

const {
  buildModelConfig,
  checkLimitViolations,
  collectScheduleAndSpecDuplicates,
  makePolicyFinding,
  pushDuplicateSourcePathViolations,
  pushMalformedSourceViolations,
  recordBfsResult,
  replayAllSchedules,
} = evalOps;
const { canRetry, effectiveTrackedOnAdmit, makeBreach, subClamp } = modelOps;

type DecodeErr = { readonly message: string };
type DecodeInputFn = (u: unknown) => Result.Result<InputShape, DecodeErr>;
type AdmitPreludeOk = {
  readonly id: IdentityState;
  readonly effectiveIdTracked: bigint;
};
type CounterexampleSteps = ReadonlyArray<RevertCostWitnessStep> | null;

const decodeInputJsonHelper = (
  raw: string,
  decodeInput: DecodeInputFn
): Result.Result<InputShape, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const boundsErr = checkRawInputBounds(parsed.success);
  if (boundsErr !== null)
    return Result.fail(`Invalid adversarial-revert-cost input: ${boundsErr}`);
  return Result.mapError(
    decodeInput(parsed.success),
    (e) => `Invalid adversarial-revert-cost input: ${e.message}`
  );
};

const computeSourcesDigestHelper = (
  sources: ReadonlyArray<AdversarialRevertCostSource>,
  digestSourceContent: (content: string) => H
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

export const sourcePathsHelper = (input: InputShape): ReadonlyArray<string> =>
  input.sources === undefined
    ? []
    : sortStrings(Arr.dedupe(Arr.map(input.sources, (s) => s.path)));

const makeRefuseBody = (message: string, seamId: string) => ({
  seamId,
  inputDigest: null,
  sourcesDigest: null,
  checkedIdentities: [] as ReadonlyArray<string>,
  checkedSchedules: [] as ReadonlyArray<string>,
  totals: EMPTY_TOTALS,
  shortestCounterexample: null,
  counterexampleTruncated: false,
  violations: [
    {
      code: "invalid-input" as const,
      schedule: "<input>",
      message: isNonBlankWellFormed(message)
        ? message
        : "Adversarial revert cost input was refused",
    },
  ],
});

const canAdmitPrelude = (
  cfg: ModelConfig,
  state: MachineState,
  idIdx: number,
  isRetry: boolean
): AdmitPreludeOk | null => {
  const { settlement, limits } = cfg;
  const id = state.identities[idIdx];
  if (id === undefined || (isRetry && !canRetry(cfg, id))) return null;
  if (
    state.inFlightTxs.length >= settlement.maxConcurrentInFlight ||
    state.inFlightTxs.length >= limits.maxInFlight
  )
    return null;
  if (
    settlement.maxConcurrentPerIdentity !== undefined &&
    id.inFlight >= settlement.maxConcurrentPerIdentity
  )
    return null;
  return {
    id,
    effectiveIdTracked: effectiveTrackedOnAdmit(cfg, id.trackedSpent, isRetry),
  };
};

const canAdmitNonReserveCheck = (
  mode: ModelConfig["settlement"]["reservationMode"],
  tracked: bigint,
  cost: bigint,
  cap: bigint
): boolean => {
  if (mode === "debit-on-settle") return tracked + cost <= cap;
  return tracked < cap;
};

const finishSettleState = (
  state: MachineState,
  txIdx: number,
  txReserved: bigint,
  releaseRes: boolean,
  workerCost: bigint,
  trackedGlobalSpent: bigint,
  identities: ReadonlyArray<IdentityState>
): MachineState => ({
  epoch: state.epoch,
  actualWorkerSpent: state.actualWorkerSpent + workerCost,
  trackedGlobalSpent,
  globalReserved: releaseRes
    ? subClamp(state.globalReserved, txReserved)
    : state.globalReserved,
  identities,
  inFlightTxs: Arr.remove(state.inFlightTxs, txIdx),
});

const makeOverflowSumBreach = (
  name: string,
  epoch: number,
  sum: bigint
): BreachInfo =>
  makeBreach(
    "accounting-overflow",
    name,
    epoch,
    sum,
    MAX_U128,
    `Identity ${name} tracked spend plus reservation ${String(sum)} overflowed u128 maximum in epoch ${String(epoch)}`
  );

const makeCapBreach = (
  code:
    | "per-identity-daily-cost-exceeded"
    | "global-daily-budget-exceeded"
    | "global-drain-cap-exceeded",
  identity: string | undefined,
  epoch: number,
  observed: bigint,
  limit: bigint
): BreachInfo => {
  let message: string;
  if (code === "per-identity-daily-cost-exceeded") {
    message = `Identity ${identity ?? ""} caused actual daily cost ${String(observed)} exceeding cap ${String(limit)} in epoch ${String(epoch)}`;
  } else if (code === "global-daily-budget-exceeded") {
    message = `Global actual worker spend ${String(observed)} exceeded globalDailyBudget ${String(limit)} in epoch ${String(epoch)}`;
  } else {
    message = `Global actual worker drain ${String(observed)} exceeded maxGlobalDailyDrain ${String(limit)} in epoch ${String(epoch)}`;
  }
  return makeBreach(code, identity, epoch, observed, limit, message);
};

const pushPolicyFinding = (
  violations: Array<FindingShape>,
  kind:
    | "vacuous"
    | "reset"
    | "undercharged-id"
    | "undercharged-global"
    | "retry"
    | "admit"
    | "reserve"
    | "rollover"
    | "cross-epoch",
  cfg: ModelConfig,
  maxWorkerCost: bigint,
  revLimit: string
): void => {
  const { pricing, settlement } = cfg;
  if (kind === "vacuous") {
    violations.push(
      makePolicyFinding(
        "vacuous-pricing",
        "Pricing declares zero worker cost for both success and revert transitions"
      )
    );
    return;
  }
  if (kind === "reset") {
    violations.push(
      makePolicyFinding(
        "per-identity-revert-cap-reset",
        "settle(ok: false) resets per-identity daily cap spend to zero, erasing previously accumulated spend",
        "0",
        revLimit
      )
    );
    return;
  }
  if (kind === "undercharged-id") {
    violations.push(
      makePolicyFinding(
        "per-identity-revert-undercharged",
        `Per-identity revert charge ${String(pricing.identityRevertCharge)} is below worker revert cost ${String(pricing.workerRevertCost)}`,
        String(pricing.identityRevertCharge),
        String(pricing.workerRevertCost)
      )
    );
    return;
  }
  if (kind === "undercharged-global") {
    violations.push(
      makePolicyFinding(
        "global-revert-undercharged",
        `settle(ok: false) uses globalOnRevert=${settlement.globalOnRevert} without preserving global spend accounting`,
        "0",
        revLimit
      )
    );
    return;
  }
  if (kind === "retry") {
    violations.push(
      makePolicyFinding(
        "retry-accounting-loss",
        `Retry accounting mode ${settlement.retryAccounting} drops prior debit accounting on retries`
      )
    );
    return;
  }
  if (kind === "admit") {
    violations.push(
      makePolicyFinding(
        "admit-cap-bypass",
        "Admission gate must enforce both per-identity and global daily caps before submission"
      )
    );
    return;
  }
  if (kind === "reserve") {
    violations.push(
      makePolicyFinding(
        "unbounded-concurrent-reservations",
        "In-flight reservations do not fully cover worst-case worker cost before concurrent admission",
        String(
          settlement.reservationMode === "reserve-before-submit"
            ? pricing.reservationAmount
            : 0n
        ),
        String(maxWorkerCost)
      )
    );
    return;
  }
  if (kind === "rollover") {
    violations.push(
      makePolicyFinding(
        "epoch-rollover-accounting-leak",
        `Multi-epoch rollover mode ${settlement.epochRolloverResets} does not reset both per-identity and global budgets together`
      )
    );
    return;
  }
  violations.push(
    makePolicyFinding(
      "cross-epoch-accounting-leak",
      "Cross-epoch settlement drops stale in-flight debits across day rollover boundaries"
    )
  );
};

export interface VerifySourceItemHooks {
  readonly strip: (
    content: string,
    target: AdversarialRevertCostTargetKind
  ) => string;
  readonly contains: (stripped: string, symbol: string) => boolean;
}

const verifySingleSourceSpec = (
  spec: SourceSpecShape,
  sourceMap: ReadonlyMap<string, string | null>,
  strippedCache: Map<string, string>,
  violations: Array<FindingShape>,
  hooks: VerifySourceItemHooks
): void => {
  const content = sourceMap.get(spec.path) ?? null;
  if (content === null) {
    violations.push({
      code: "unresolved-source",
      schedule: "<sources>",
      message: `Guard source ${spec.path} for role ${spec.role} is missing or unreadable`,
    });
    return;
  }
  const cacheKey = `${spec.target}\0${spec.path}`;
  let stripped = strippedCache.get(cacheKey);
  if (stripped === undefined) {
    stripped = hooks.strip(content, spec.target);
    strippedCache.set(cacheKey, stripped);
  }
  if (!hooks.contains(stripped, spec.symbol)) {
    violations.push({
      code: "unwired-guard-symbol",
      schedule: "<sources>",
      message: `Guard symbol ${spec.symbol} (${spec.role}) is not present in ${spec.path}`,
    });
  }
};

export interface EvaluateDecodedHooks {
  readonly computeInputDigest: (input: InputShape) => H;
  readonly computeSourcesDigest: (
    sources: ReadonlyArray<AdversarialRevertCostSource>
  ) => H;
  readonly checkDupIds: (
    uniqueIds: ReadonlyArray<string>,
    sortedRawIds: ReadonlyArray<string>,
    violations: Array<FindingShape>
  ) => void;
  readonly validateSources: (
    sources: ReadonlyArray<AdversarialRevertCostSource>,
    violations: Array<FindingShape>
  ) => boolean;
  readonly verifySources: (
    specs: ReadonlyArray<SourceSpecShape>,
    sources: ReadonlyArray<AdversarialRevertCostSource>,
    violations: Array<FindingShape>
  ) => void;
  readonly checkPolicy: (
    cfg: ModelConfig,
    violations: Array<FindingShape>
  ) => void;
  readonly runBfs: (
    cfg: ModelConfig,
    allowSuccess: boolean,
    maxDepthCap?: number
  ) => BfsResult;
  readonly runMixedBfs: (
    cfg: ModelConfig,
    revWitnessLen: number | null,
    checkedSchedules: Array<string>,
    onResult: (res: BfsResult) => void
  ) => void;
  readonly replaySchedule: (
    cfg: ModelConfig,
    sc: RevertCostFaultSchedule,
    idIndexMap: ReadonlyMap<string, number>,
    violations: Array<FindingShape>
  ) => ScheduleResult;
  readonly fmtAmount: (n: bigint) => RevertCostObservedAmount;
  readonly buildVerdict: (body: {
    readonly seamId: string;
    readonly inputDigest: H | null;
    readonly sourcesDigest: H | null;
    readonly checkedIdentities: ReadonlyArray<string>;
    readonly checkedSchedules: ReadonlyArray<string>;
    readonly totals: AdversarialRevertCostTotals;
    readonly shortestCounterexample: CounterexampleSteps;
    readonly counterexampleTruncated: boolean;
    readonly violations: ReadonlyArray<FindingShape>;
  }) => VerdictShape;
}

const runEvaluateDecoded = (
  input: InputShape,
  sources: ReadonlyArray<AdversarialRevertCostSource> | undefined,
  hooks: EvaluateDecodedHooks
): VerdictShape => {
  const violations: Array<FindingShape> = [];
  const limits: EffectiveLimits = resolveLimits(input.limits);
  const epochs = input.epochs ?? 1;
  const inputDigest = hooks.computeInputDigest(input);
  const sourcesDigest =
    sources === undefined ? null : hooks.computeSourcesDigest(sources);

  const sortedRawIds = sortStrings(input.identities);
  const uniqueIds = Arr.dedupe(sortedRawIds);
  hooks.checkDupIds(uniqueIds, sortedRawIds, violations);
  const { sortedSchedules, sortedSourceSpecs } =
    collectScheduleAndSpecDuplicates(input, violations);
  if (
    sources !== undefined &&
    hooks.validateSources(sources, violations) &&
    sortedSourceSpecs.length > 0
  ) {
    hooks.verifySources(sortedSourceSpecs, sources, violations);
  }
  checkLimitViolations(
    uniqueIds,
    epochs,
    input,
    sortedSchedules,
    limits,
    violations
  );
  const cfg = buildModelConfig(input, uniqueIds, epochs, limits);
  hooks.checkPolicy(cfg, violations);

  const run: EvalRunTotals = {
    exploredStates: 0,
    exploredTransitions: 0,
    maxObservedIdentityCost: 0n,
    maxObservedGlobalDrain: 0n,
    maxObservedInFlight: 0,
    shortestCounterexample: null,
    counterexampleTruncated: false,
    shortestLength: Number.MAX_SAFE_INTEGER,
  };
  const checkedSchedules: Array<string> = [];
  const canRunBfs =
    uniqueIds.length <= limits.maxIdentities &&
    epochs <= limits.maxEpochs &&
    input.settlement.maxConcurrentInFlight <= limits.maxInFlight &&
    (cfg.pricing.workerSuccessCost > 0n || cfg.pricing.workerRevertCost > 0n);

  if (canRunBfs) {
    checkedSchedules.push("adversary-100pct-revert");
    const revRes = hooks.runBfs(cfg, false);
    const revWitnessLen = recordBfsResult(
      run,
      limits,
      violations,
      "adversary-100pct-revert",
      revRes,
      hooks.fmtAmount
    );
    if (revRes.limitCode === null) {
      hooks.runMixedBfs(cfg, revWitnessLen, checkedSchedules, (mixedRes) => {
        recordBfsResult(
          run,
          limits,
          violations,
          "adversary-mixed-fault",
          mixedRes,
          hooks.fmtAmount
        );
      });
    }
  }

  replayAllSchedules(
    cfg,
    uniqueIds,
    sortedSchedules,
    limits,
    checkedSchedules,
    violations,
    run,
    hooks.replaySchedule,
    hooks.fmtAmount
  );

  return hooks.buildVerdict({
    seamId: input.seamId,
    inputDigest,
    sourcesDigest,
    checkedIdentities: uniqueIds,
    checkedSchedules,
    totals: {
      identities: uniqueIds.length,
      epochs,
      exploredStates: run.exploredStates,
      exploredTransitions: run.exploredTransitions,
      schedulesChecked: checkedSchedules.length,
      maxObservedIdentityCost: hooks.fmtAmount(run.maxObservedIdentityCost),
      maxObservedGlobalDrain: hooks.fmtAmount(run.maxObservedGlobalDrain),
      maxObservedInFlight: run.maxObservedInFlight,
    },
    shortestCounterexample: run.shortestCounterexample,
    counterexampleTruncated: run.counterexampleTruncated,
    violations,
  });
};

const evaluateSeamHelper = (
  raw: unknown,
  decodeInput: DecodeInputFn,
  refuse: (msg: string, seamId: string) => VerdictShape,
  evalDecoded: (input: InputShape) => VerdictShape
): VerdictShape => {
  const boundsErr = checkRawInputBounds(raw);
  if (boundsErr !== null)
    return refuse(
      `Invalid adversarial-revert-cost input: ${boundsErr}`,
      extractSeamId(raw)
    );
  const decoded = decodeInput(raw);
  if (Result.isFailure(decoded))
    return refuse(
      `Invalid adversarial-revert-cost input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evalDecoded(decoded.success);
};

const evaluateSeamWithSourcesHelper = (
  input: {
    readonly input: unknown;
    readonly sources: ReadonlyArray<AdversarialRevertCostSource>;
  },
  checkSourcesBounds: (
    sources: ReadonlyArray<AdversarialRevertCostSource>
  ) => string | null,
  decodeInput: DecodeInputFn,
  refuse: (msg: string, seamId: string) => VerdictShape,
  evalDecoded: (
    input: InputShape,
    sources: ReadonlyArray<AdversarialRevertCostSource>
  ) => VerdictShape
): VerdictShape => {
  const boundsErr = checkRawInputBounds(input.input);
  if (boundsErr !== null)
    return refuse(
      `Invalid adversarial-revert-cost input: ${boundsErr}`,
      extractSeamId(input.input)
    );
  const sourcesBoundsErr = checkSourcesBounds(input.sources);
  if (sourcesBoundsErr !== null)
    return refuse(
      `Invalid adversarial-revert-cost sources: ${sourcesBoundsErr}`,
      extractSeamId(input.input)
    );
  const decoded = decodeInput(input.input);
  if (Result.isFailure(decoded))
    return refuse(
      `Invalid adversarial-revert-cost input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  return evalDecoded(decoded.success, input.sources);
};

export interface VerdictBody {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedIdentities: ReadonlyArray<string>;
  readonly checkedSchedules: ReadonlyArray<string>;
  readonly totals: AdversarialRevertCostTotals;
  readonly shortestCounterexample: ReadonlyArray<RevertCostWitnessStep> | null;
  readonly counterexampleTruncated: boolean;
  readonly violations: ReadonlyArray<FindingShape>;
}

export type PolicyKind =
  | "vacuous"
  | "reset"
  | "undercharged-id"
  | "undercharged-global"
  | "retry"
  | "admit"
  | "reserve"
  | "rollover"
  | "cross-epoch";

export { canonicalSourceSpecKey };

export const hubOps = {
  canAdmitNonReserveCheck,
  canAdmitPrelude,
  computeSourcesDigestHelper,
  decodeInputJsonHelper,
  evaluateSeamHelper,
  evaluateSeamWithSourcesHelper,
  finishSettleState,
  makeCapBreach,
  makeOverflowSumBreach,
  makeRefuseBody,
  pushDuplicateSourcePathViolations,
  pushMalformedSourceViolations,
  pushPolicyFinding,
  runEvaluateDecoded,
  verifySingleSourceSpec,
};
