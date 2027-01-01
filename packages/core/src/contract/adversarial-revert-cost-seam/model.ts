import * as Arr from "effect/Array";

import { kit } from "../text.ts";
import {
  type AdversarialRevertCostLimits,
  type AdversarialRevertCostViolationCode,
  DEFAULT_REVERT_COST_LIMITS,
  MAX_U128,
  type RevertCostObservedAmount,
  type RevertCostScheduleAction,
  type RevertCostWitnessStep,
  type RevertSettlementPolicy,
  sortStrings,
} from "./schema.ts";

export interface ParsedPricing {
  readonly workerSuccessCost: bigint;
  readonly workerRevertCost: bigint;
  readonly identitySuccessCharge: bigint;
  readonly identityRevertCharge: bigint;
  readonly reservationAmount: bigint;
}

export interface ParsedCaps {
  readonly maxDailyCostPerIdentity: bigint;
  readonly globalDailyBudget: bigint;
  readonly maxGlobalDailyDrain: bigint;
}

export interface EffectiveLimits {
  readonly maxIdentities: number;
  readonly maxEpochs: number;
  readonly maxInFlight: number;
  readonly maxSteps: number;
  readonly maxStates: number;
  readonly maxWitnessSteps: number;
  readonly maxScheduleEvents: number;
  readonly maxRetriesPerIdentity: number;
}

export interface InFlightTx {
  readonly idIdx: number;
  readonly epoch: number;
  readonly reserved: bigint;
}

export interface IdentityState {
  readonly actualCost: bigint;
  readonly trackedSpent: bigint;
  readonly reserved: bigint;
  readonly inFlight: number;
  readonly retries: number;
}

export interface MachineState {
  readonly epoch: number;
  readonly actualWorkerSpent: bigint;
  readonly trackedGlobalSpent: bigint;
  readonly globalReserved: bigint;
  readonly identities: ReadonlyArray<IdentityState>;
  readonly inFlightTxs: ReadonlyArray<InFlightTx>;
}

export interface ConcreteAction {
  readonly action: RevertCostScheduleAction;
  readonly idIdx: number | undefined;
  readonly ok: boolean | undefined;
  readonly txIdx: number | undefined;
}

export interface BreachInfo {
  readonly code: AdversarialRevertCostViolationCode;
  readonly identity: string | undefined;
  readonly epoch: number;
  readonly observedCost: bigint;
  readonly limitCost: bigint;
  readonly message: string;
}

export interface ModelConfig {
  readonly identityIds: ReadonlyArray<string>;
  readonly epochs: number;
  readonly pricing: ParsedPricing;
  readonly caps: ParsedCaps;
  readonly settlement: RevertSettlementPolicy;
  readonly limits: EffectiveLimits;
}

export interface BfsNode {
  readonly state: MachineState;
  readonly depth: number;
  readonly parent: number;
  readonly action: ConcreteAction | null;
}

export interface BfsResult {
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

export interface ScheduleResult {
  readonly stepsExecuted: number;
  readonly maxObservedIdentityCost: bigint;
  readonly maxObservedGlobalDrain: bigint;
  readonly maxObservedInFlight: number;
  readonly breach: BreachInfo | null;
  readonly witnessSteps: ReadonlyArray<RevertCostWitnessStep> | null;
  readonly witnessTruncated: boolean;
}

const bigMax = (a: bigint, b: bigint): bigint => (a >= b ? a : b);

const subClamp = (a: bigint, b: bigint): bigint => (a >= b ? a - b : 0n);

export const resolveLimits = (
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

export const initialMachineState = (idCount: number): MachineState => ({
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

export const canonicalStateKey = (state: MachineState): string => {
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

const canRetry = (cfg: ModelConfig, id: IdentityState): boolean =>
  id.actualCost > 0n && id.retries < cfg.limits.maxRetriesPerIdentity;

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

const applyRollover = (
  cfg: ModelConfig,
  state: MachineState
): MachineState => {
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

const checkIdentityBaseOverflows = (
  id: IdentityState,
  name: string,
  epoch: number
): BreachInfo | null => {
  if (id.actualCost > MAX_U128) {
    return {
      code: "accounting-overflow",
      identity: name,
      epoch,
      observedCost: id.actualCost,
      limitCost: MAX_U128,
      message: `Identity ${name} actual daily cost ${String(id.actualCost)} overflowed u128 maximum in epoch ${String(epoch)}`,
    };
  }
  if (id.trackedSpent > MAX_U128) {
    return {
      code: "accounting-overflow",
      identity: name,
      epoch,
      observedCost: id.trackedSpent,
      limitCost: MAX_U128,
      message: `Identity ${name} tracked spend ${String(id.trackedSpent)} overflowed u128 maximum in epoch ${String(epoch)}`,
    };
  }
  if (id.reserved > MAX_U128) {
    return {
      code: "accounting-overflow",
      identity: name,
      epoch,
      observedCost: id.reserved,
      limitCost: MAX_U128,
      message: `Identity ${name} reserved balance ${String(id.reserved)} overflowed u128 maximum in epoch ${String(epoch)}`,
    };
  }
  return null;
};

export const checkGlobalOverflows = (
  state: MachineState
): BreachInfo | null => {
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
  return null;
};

const makeWitnessStep = (
  step: number,
  act: ConcreteAction,
  cfg: ModelConfig,
  post: MachineState,
  fmtAmount: (n: bigint) => RevertCostObservedAmount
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

const buildWitnessFromNodes = (
  nodes: ReadonlyArray<BfsNode>,
  leafIdx: number,
  cfg: ModelConfig,
  fmtAmount: (n: bigint) => RevertCostObservedAmount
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
    makeWitnessStep(idx, r.act, cfg, r.post, fmtAmount)
  );
  const truncated = fullSteps.length > cfg.limits.maxWitnessSteps;
  const steps = truncated
    ? Arr.take(cfg.limits.maxWitnessSteps)(fullSteps)
    : fullSteps;
  return { actions, steps, truncated };
};

const replayWitnessActions = (
  cfg: ModelConfig,
  actions: ReadonlyArray<ConcreteAction>,
  canAdmit: (
    cfg: ModelConfig,
    state: MachineState,
    idIdx: number,
    isRetry: boolean
  ) => boolean,
  applySettle: (
    cfg: ModelConfig,
    state: MachineState,
    txIdx: number,
    ok: boolean
  ) => MachineState | null
): MachineState | null => {
  let state = initialMachineState(cfg.identityIds.length);
  for (const act of actions) {
    if (act.action === "admit" || act.action === "retry") {
      if (act.idIdx === undefined) return null;
      const isRetry = act.action === "retry";
      if (!canAdmit(cfg, state, act.idIdx, isRetry)) return null;
      state = applyAdmit(cfg, state, act.idIdx, isRetry);
    } else if (act.action === "settle") {
      if (act.txIdx === undefined || act.ok === undefined) return null;
      const next = applySettle(cfg, state, act.txIdx, act.ok);
      if (next === null) return null;
      state = next;
    } else {
      if (state.epoch + 1 >= cfg.epochs) return null;
      if (
        cfg.settlement.crossEpochSettlement === "wait-drain" &&
        state.inFlightTxs.length > 0
      ) {
        return null;
      }
      state = applyRollover(cfg, state);
    }
  }
  return state;
};

const makeBreach = (
  code: AdversarialRevertCostViolationCode,
  identity: string | undefined,
  epoch: number,
  observedCost: bigint,
  limitCost: bigint,
  message: string
): BreachInfo => ({
  code,
  identity,
  epoch,
  observedCost,
  limitCost,
  message,
});

export const modelOps = {
  applyAdmit,
  applyRollover,
  bigMax,
  buildWitnessFromNodes,
  canRetry,
  checkIdentityBaseOverflows,
  effectiveTrackedOnAdmit,
  makeBreach,
  makeWitnessStep,
  replayWitnessActions,
  subClamp,
};
