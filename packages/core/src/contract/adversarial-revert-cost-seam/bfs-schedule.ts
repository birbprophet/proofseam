import * as Arr from "effect/Array";
import * as Option from "effect/Option";

import {
  type BfsNode,
  type BfsResult,
  type BreachInfo,
  canonicalStateKey,
  type ConcreteAction,
  initialMachineState,
  type MachineState,
  type ModelConfig,
  modelOps,
  type ScheduleResult,
} from "./model.ts";
import type {
  FindingShape,
  RevertCostFaultSchedule,
  RevertCostObservedAmount,
  RevertCostScheduleEvent,
  RevertCostWitnessStep,
} from "./schema.ts";

const {
  applyAdmit,
  applyRollover,
  buildWitnessFromNodes,
  makeWitnessStep,
} = modelOps;

export interface BfsCandidate {
  readonly act: ConcreteAction;
  readonly next: MachineState;
}

export interface ObservedStats {
  maxObservedIdentityCost: bigint;
  maxObservedGlobalDrain: bigint;
  maxObservedInFlight: number;
}

const observeMachineState = (
  st: MachineState,
  stats: ObservedStats
): void => {
  if (st.actualWorkerSpent > stats.maxObservedGlobalDrain) {
    stats.maxObservedGlobalDrain = st.actualWorkerSpent;
  }
  if (st.inFlightTxs.length > stats.maxObservedInFlight) {
    stats.maxObservedInFlight = st.inFlightTxs.length;
  }
  for (const id of st.identities) {
    if (id.actualCost > stats.maxObservedIdentityCost) {
      stats.maxObservedIdentityCost = id.actualCost;
    }
  }
};

const collectBfsCandidates = (
  cfg: ModelConfig,
  st: MachineState,
  allowSuccess: boolean,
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
): ReadonlyArray<BfsCandidate> => {
  const candidates: Array<BfsCandidate> = [];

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

  return candidates;
};

const makePlainBfsResult = (
  exploredStates: number,
  exploredTransitions: number,
  stats: ObservedStats,
  limitCode: "state-limit-exceeded" | "step-limit-exceeded" | null
): BfsResult => ({
  exploredStates,
  exploredTransitions,
  maxObservedIdentityCost: stats.maxObservedIdentityCost,
  maxObservedGlobalDrain: stats.maxObservedGlobalDrain,
  maxObservedInFlight: stats.maxObservedInFlight,
  breach: null,
  witnessActions: null,
  witnessSteps: null,
  witnessTruncated: false,
  witnessReplayOk: true,
  limitCode,
});

const emptyScheduleResult = (
  stepsExecuted: number,
  stats: ObservedStats
): ScheduleResult => ({
  stepsExecuted,
  maxObservedIdentityCost: stats.maxObservedIdentityCost,
  maxObservedGlobalDrain: stats.maxObservedGlobalDrain,
  maxObservedInFlight: stats.maxObservedInFlight,
  breach: null,
  witnessSteps: null,
  witnessTruncated: false,
});

const stepScheduleRollover = (
  cfg: ModelConfig,
  state: MachineState,
  schedule: RevertCostFaultSchedule,
  ev: RevertCostScheduleEvent,
  eventIdx: number,
  witness: Array<RevertCostWitnessStep>,
  violations: Array<FindingShape>,
  fmtAmount: (n: bigint) => RevertCostObservedAmount
): MachineState | null => {
  if (ev.identity !== undefined || ev.ok !== undefined) {
    violations.push({
      code: "malformed-schedule-event",
      schedule: schedule.id,
      message: `Rollover event ${String(eventIdx)} in schedule ${schedule.id} must not set identity or ok`,
    });
    return null;
  }
  if (state.epoch + 1 >= cfg.epochs) {
    violations.push({
      code: "malformed-schedule-event",
      schedule: schedule.id,
      message: `Rollover event ${String(eventIdx)} in schedule ${schedule.id} exceeds declared epochs (${String(cfg.epochs)})`,
    });
    return null;
  }
  if (
    cfg.settlement.crossEpochSettlement === "wait-drain" &&
    state.inFlightTxs.length > 0
  ) {
    violations.push({
      code: "malformed-schedule-event",
      schedule: schedule.id,
      message: `Rollover event ${String(eventIdx)} in schedule ${schedule.id} requires empty in-flight queue under wait-drain`,
    });
    return null;
  }
  const next = applyRollover(cfg, state);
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
      next,
      fmtAmount
    )
  );
  return next;
};

interface SettleStepResult {
  readonly ok: boolean;
  readonly state: MachineState;
  readonly advanced: boolean;
}

const stepScheduleSettle = (
  cfg: ModelConfig,
  state: MachineState,
  schedule: RevertCostFaultSchedule,
  ev: RevertCostScheduleEvent,
  eventIdx: number,
  idIdx: number,
  identityName: string,
  witness: Array<RevertCostWitnessStep>,
  violations: Array<FindingShape>,
  applySettle: (
    cfg: ModelConfig,
    state: MachineState,
    txIdx: number,
    ok: boolean
  ) => MachineState | null,
  fmtAmount: (n: bigint) => RevertCostObservedAmount
): SettleStepResult => {
  if (ev.ok === undefined) {
    violations.push({
      code: "malformed-schedule-event",
      schedule: schedule.id,
      identity: identityName,
      message: `Settle event ${String(eventIdx)} in schedule ${schedule.id} requires ok`,
    });
    return { ok: false, state, advanced: false };
  }
  const txIdx = Arr.findFirstIndex(
    state.inFlightTxs,
    (tx) => tx.idIdx === idIdx
  );
  if (Option.isNone(txIdx)) {
    violations.push({
      code: "malformed-schedule-event",
      schedule: schedule.id,
      identity: identityName,
      message: `Settle event ${String(eventIdx)} in schedule ${schedule.id} has no in-flight tx for ${identityName}`,
    });
    return { ok: false, state, advanced: false };
  }
  const next = applySettle(cfg, state, txIdx.value, ev.ok);
  if (next === null) return { ok: true, state, advanced: false };
  witness.push(
    makeWitnessStep(
      witness.length,
      { action: "settle", idIdx, ok: ev.ok, txIdx: txIdx.value },
      cfg,
      next,
      fmtAmount
    )
  );
  return { ok: true, state: next, advanced: true };
};

export interface BfsHooks {
  readonly canAdmit: (
    cfg: ModelConfig,
    state: MachineState,
    idIdx: number,
    isRetry: boolean
  ) => boolean;
  readonly applySettle: (
    cfg: ModelConfig,
    state: MachineState,
    txIdx: number,
    ok: boolean
  ) => MachineState | null;
  readonly checkInvariant: (
    cfg: ModelConfig,
    state: MachineState
  ) => BreachInfo | null;
  readonly verifyWitnessReplay: (
    cfg: ModelConfig,
    actions: ReadonlyArray<ConcreteAction>,
    expected: BreachInfo
  ) => boolean;
  readonly fmtAmount: (n: bigint) => RevertCostObservedAmount;
  readonly isStepLimitExceeded: (
    cfg: ModelConfig,
    nextDepth: number
  ) => boolean;
  readonly isStateLimitExceeded: (
    cfg: ModelConfig,
    visited: ReadonlySet<string>
  ) => boolean;
}

const runBfsLoop = (
  cfg: ModelConfig,
  allowSuccess: boolean,
  maxDepthCap: number | undefined,
  hooks: BfsHooks
): BfsResult => {
  const root = initialMachineState(cfg.identityIds.length);
  const nodes: Array<BfsNode> = [
    { state: root, depth: 0, parent: -1, action: null },
  ];
  const visited = new Set<string>([canonicalStateKey(root)]);
  let head = 0;
  let exploredTransitions = 0;
  const stats: ObservedStats = {
    maxObservedIdentityCost: 0n,
    maxObservedGlobalDrain: 0n,
    maxObservedInFlight: 0,
  };

  while (head < nodes.length) {
    const current = nodes[head];
    const parentIdx = head;
    head += 1;
    if (current === undefined) break;
    if (maxDepthCap !== undefined && current.depth >= maxDepthCap) continue;
    const candidates = collectBfsCandidates(
      cfg,
      current.state,
      allowSuccess,
      hooks.canAdmit,
      hooks.applySettle
    );
    for (const cand of candidates) {
      exploredTransitions += 1;
      const nextDepth = current.depth + 1;
      if (hooks.isStepLimitExceeded(cfg, nextDepth)) {
        return makePlainBfsResult(
          visited.size,
          exploredTransitions,
          stats,
          "step-limit-exceeded"
        );
      }
      observeMachineState(cand.next, stats);
      const breach = hooks.checkInvariant(cfg, cand.next);
      if (breach !== null) {
        const leafIdx = nodes.length;
        nodes.push({
          state: cand.next,
          depth: nextDepth,
          parent: parentIdx,
          action: cand.act,
        });
        const built = buildWitnessFromNodes(
          nodes,
          leafIdx,
          cfg,
          hooks.fmtAmount
        );
        return {
          exploredStates: visited.size,
          exploredTransitions,
          maxObservedIdentityCost: stats.maxObservedIdentityCost,
          maxObservedGlobalDrain: stats.maxObservedGlobalDrain,
          maxObservedInFlight: stats.maxObservedInFlight,
          breach,
          witnessActions: built.actions,
          witnessSteps: built.steps,
          witnessTruncated: built.truncated,
          witnessReplayOk: hooks.verifyWitnessReplay(
            cfg,
            built.actions,
            breach
          ),
          limitCode: null,
        };
      }
      const key = canonicalStateKey(cand.next);
      if (visited.has(key)) continue;
      if (hooks.isStateLimitExceeded(cfg, visited)) {
        return makePlainBfsResult(
          visited.size,
          exploredTransitions,
          stats,
          "state-limit-exceeded"
        );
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
  return makePlainBfsResult(visited.size, exploredTransitions, stats, null);
};

export interface ScheduleHooks {
  readonly canAdmit: (
    cfg: ModelConfig,
    state: MachineState,
    idIdx: number,
    isRetry: boolean
  ) => boolean;
  readonly applySettle: (
    cfg: ModelConfig,
    state: MachineState,
    txIdx: number,
    ok: boolean
  ) => MachineState | null;
  readonly checkInvariant: (
    cfg: ModelConfig,
    state: MachineState
  ) => BreachInfo | null;
  readonly fmtAmount: (n: bigint) => RevertCostObservedAmount;
  readonly resolveScheduleIdentity: (
    schedule: RevertCostFaultSchedule,
    ev: RevertCostScheduleEvent,
    i: number,
    idIndexMap: ReadonlyMap<string, number>,
    violations: Array<FindingShape>
  ) => number | undefined;
  readonly checkRetryAllowed: (
    cfg: ModelConfig,
    state: MachineState,
    schedule: RevertCostFaultSchedule,
    ev: RevertCostScheduleEvent,
    i: number,
    idIdx: number,
    isRetry: boolean,
    violations: Array<FindingShape>
  ) => boolean;
}

const runScheduleLoop = (
  cfg: ModelConfig,
  schedule: RevertCostFaultSchedule,
  idIndexMap: ReadonlyMap<string, number>,
  violations: Array<FindingShape>,
  hooks: ScheduleHooks
): ScheduleResult => {
  let state = initialMachineState(cfg.identityIds.length);
  const stats: ObservedStats = {
    maxObservedIdentityCost: 0n,
    maxObservedGlobalDrain: 0n,
    maxObservedInFlight: 0,
  };
  let stepsExecuted = 0;
  const witness: Array<RevertCostWitnessStep> = [];

  for (let i = 0; i < schedule.events.length; i += 1) {
    const ev = schedule.events[i];
    if (ev === undefined) continue;
    if (ev.action === "rollover") {
      const next = stepScheduleRollover(
        cfg,
        state,
        schedule,
        ev,
        i,
        witness,
        violations,
        hooks.fmtAmount
      );
      if (next === null) return emptyScheduleResult(stepsExecuted, stats);
      state = next;
      stepsExecuted += 1;
      continue;
    }
    if (ev.identity === undefined) {
      violations.push({
        code: "malformed-schedule-event",
        schedule: schedule.id,
        message: `Event ${String(i)} (${ev.action}) in schedule ${schedule.id} requires identity`,
      });
      return emptyScheduleResult(stepsExecuted, stats);
    }
    const idIdx = hooks.resolveScheduleIdentity(
      schedule,
      ev,
      i,
      idIndexMap,
      violations
    );
    if (idIdx === undefined) return emptyScheduleResult(stepsExecuted, stats);

    if (ev.action === "admit" || ev.action === "retry") {
      if (ev.ok !== undefined) {
        violations.push({
          code: "malformed-schedule-event",
          schedule: schedule.id,
          identity: ev.identity,
          message: `Event ${String(i)} (${ev.action}) in schedule ${schedule.id} must not set ok`,
        });
        return emptyScheduleResult(stepsExecuted, stats);
      }
      const isRetry = ev.action === "retry";
      if (
        !hooks.checkRetryAllowed(
          cfg,
          state,
          schedule,
          ev,
          i,
          idIdx,
          isRetry,
          violations
        )
      ) {
        return emptyScheduleResult(stepsExecuted, stats);
      }
      if (!hooks.canAdmit(cfg, state, idIdx, isRetry)) continue;
      state = applyAdmit(cfg, state, idIdx, isRetry);
      stepsExecuted += 1;
      witness.push(
        makeWitnessStep(
          witness.length,
          { action: ev.action, idIdx, ok: undefined, txIdx: undefined },
          cfg,
          state,
          hooks.fmtAmount
        )
      );
    } else {
      const res = stepScheduleSettle(
        cfg,
        state,
        schedule,
        ev,
        i,
        idIdx,
        ev.identity,
        witness,
        violations,
        hooks.applySettle,
        hooks.fmtAmount
      );
      if (!res.ok) return emptyScheduleResult(stepsExecuted, stats);
      if (!res.advanced) continue;
      state = res.state;
      stepsExecuted += 1;
    }
    observeMachineState(state, stats);
    const breach = hooks.checkInvariant(cfg, state);
    if (breach !== null) {
      const truncated = witness.length > cfg.limits.maxWitnessSteps;
      return {
        stepsExecuted,
        maxObservedIdentityCost: stats.maxObservedIdentityCost,
        maxObservedGlobalDrain: stats.maxObservedGlobalDrain,
        maxObservedInFlight: stats.maxObservedInFlight,
        breach,
        witnessSteps: truncated
          ? Arr.take(cfg.limits.maxWitnessSteps)(witness)
          : witness,
        witnessTruncated: truncated,
      };
    }
  }
  return emptyScheduleResult(stepsExecuted, stats);
};

export const bfsOps = {
  collectBfsCandidates,
  emptyScheduleResult,
  makePlainBfsResult,
  observeMachineState,
  runBfsLoop,
  runScheduleLoop,
  stepScheduleRollover,
  stepScheduleSettle,
};
