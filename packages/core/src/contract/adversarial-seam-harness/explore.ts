import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { encodeSeamValue } from "../seam-value.ts";
import { strict } from "../text.ts";
import { type DecodeFn, exploreOps as eo } from "./explore-helpers.ts";
import { harnessOps as h } from "./helpers.ts";
import {
  type Scen,
  AdversarialSeamScenario,
  judgmentOps,
  type Br,
  type Obs,
  type Att,
  type Req,
  type Eff,
} from "./judgment.ts";
import { type AdvanceArgs, runtimeOps as rt } from "./runtime.ts";
import * as Sc from "./schema.ts";

const {
  deliveryFloors,
  mustAccept,
  ineligible,
  judgeOutcome,
  judgeState,
  buildVerdict,
} = judgmentOps;
const { bMsg } = eo;
const { freeze, observationKey, pathTo } = h;
export interface RunAdversarialSeamInput<E, R> {
  readonly seam: Sc.AdversarialSeam<E, R>;
  readonly scenario: Scen;
}
const explore = Effect.fnUntraced(function* <E, R>(
  input: RunAdversarialSeamInput<E, R> & {
    readonly follow?: ReadonlyArray<Sc.SeamWitnessStep>;
  }
): Effect.fn.Return<Sc.AdversarialSeamVerdict, never, R> {
  const decoded = S.decodeResult(AdversarialSeamScenario)(
    input.scenario,
    strict
  );
  if (Result.isFailure(decoded))
    return eo.invalidScenarioVerdict(decoded.failure.message, buildVerdict);
  const scenario = freeze(structuredClone(decoded.success));
  const { seam, follow } = input;
  const idOf = h.makeIntern();
  const changedKeys = h.makeChangedKeys(idOf);
  const st = rt.createExploreState(idOf);
  const { exercised, acceptedKinds, findings, queue, fail, push } = st;
  let transactions = 0;
  let followed = 0;

  const call = Effect.fnUntraced(function* <T>(
    name: string,
    run: () => Effect.Effect<unknown, E, R>,
    decode: DecodeFn<T>
  ): Effect.fn.Return<Result.Result<T, Br>, never, R> {
    const once = rt.makeOnce(name, run, (cloned) =>
      Result.mapBoth(decode(cloned, strict), {
        onSuccess: freeze,
        onFailure: (e) => eo.decodeFailureBreach(name, e.message),
      })
    );
    const first = yield* once;
    if (Result.isFailure(first)) return first;
    const second = yield* once;
    if (Result.isFailure(second)) return second;
    return encodeSeamValue(first.success) === encodeSeamValue(second.success)
      ? first
      : Result.fail(eo.nondeterministicBreach(name));
  });
  const { byDurable, observe, recover, takeStep } = eo.makeAdapters(
    seam,
    idOf,
    call
  );

  const bulkWrite = (
    start: Sc.SeamDurable,
    steps: ReadonlyArray<Sc.SeamSnapshot>,
    run: string
  ) => {
    const at = Arr.findFirstIndex(
      steps,
      (x, i) =>
        x.transaction !== true &&
        changedKeys(steps[i - 1]?.durable ?? start, x.durable) > 1
    );
    return at._tag === "None" ? [] : [bMsg.undeclaredRecover(run, at.value)];
  };
  const checkRecoveryIdem = (
    after: Result.Success<Obs, Br>,
    s: Result.Success<Obs, Br>,
    idx: number,
    seen: Result.Success<Obs, Br>
  ) => {
    const miss = () => [bMsg.recoveryNotIdem(idx, s.success, after.success)];
    return observationKey(after.success) === observationKey(seen.success)
      ? []
      : miss();
  };
  const recovered = h.memoEffect(byDurable, (durable: Sc.SeamDurable) =>
    rt.runRecoveryCheck({
      durable,
      recover,
      observe,
      bulkWrite,
      checkBulk: (bulk) => {
        if (bulk[0] !== undefined) return Result.fail(bulk[0]);
        return Result.succeed(undefined);
      },
      checkPartial: (partial, i, seen) =>
        rt.runPartialRecover({
          partial,
          i,
          seen,
          onTx: () => {
            transactions += 1;
          },
          recover,
          observe,
          bulkWrite,
          checkRerun: (rerun) => {
            if (rerun.length > 0) return rerun;
            return [];
          },
          checkIdem: (after, s, idx) => checkRecoveryIdem(after, s, idx, seen),
        }),
    })
  );

  const bump = (fault: Sc.SeamFault, delta: number) => {
    exercised[fault] += delta;
  };
  const countStart = (node: Sc.Node, index: number, skew: number) => {
    const request = scenario.requests[index]?.request;
    if (request === undefined) return;
    const { checked } = node;
    if (skew !== 0) bump("clock-skew", 1);
    if (request._tag === "spend") {
      const rivals = eo.hasRivalSpend(
        scenario.requests,
        node.attempts,
        request.pool
      );
      if (rivals) exercised.concurrency += 1;
      if (h.hasGrant(checked, request)) exercised.duplicate += 1;
      if (eo.hasIdCollision(checked.grants, request)) bump("id-collision", 1);
    }
    if (request._tag === "deliver") {
      if (h.hasEvent(checked, request)) exercised.replay += 1;
      if (eo.hasReorder(checked.subjects, request)) exercised.reorder += 1;
    }
    if (
      request._tag === "govern" &&
      request.epoch <= h.governanceNow(scenario, node).epoch
    )
      bump("stale-epoch", 1);
  };

  const settle = (node: Sc.Node, seen: Obs | undefined) =>
    rt.runSettle({
      node,
      seen,
      observe,
      judge: (a, b, n) => judgeState(scenario, a, b, n),
      clearAttempt: (a) => {
        const cleared: Att = {
          ...a,
          lost: null,
          lifts: null,
        };
        return cleared;
      },
      push,
      fail,
    });
  const crash = Effect.fnUntraced(function* (
    node: Sc.Node,
    via: Sc.SeamWitnessStep,
    durable: Sc.SeamDurable
  ): Effect.fn.Return<void, never, R> {
    exercised.crash += 1;
    followed = node.depth + 1;
    const cfg = {
      crashes: node.crashes + 1,
    };
    const next = rt.makeCrashNode(
      node,
      durable,
      via,
      cfg.crashes,
      h.crashAttempts(scenario, node, (a, request, i) => {
        const nextAttempt: Att = {
          ...Sc.PENDING,
          lifts: a.lifts,
          lost: a.wrote
            ? ineligible(scenario, a, request, `requests[${String(i)}]`)
            : null,
        };
        return nextAttempt;
      })
    );
    yield* rt.finishCrash({ next, durable, recovered, settle, fail });
  });

  const started = (node: Sc.Node, index: number, skew: number): Sc.Node => {
    const s = rt.prepStart(scenario, node, index, skew);
    if (s === null) return node;
    const { request, nowMs, alone, current } = s;
    const mayResume = (r: Req) =>
      r._tag === "govern" && r.mode === "active" && r.epoch > current.epoch;
    const resuming = h.resumingIndices(
      scenario.requests,
      node.attempts,
      mayResume
    );
    return {
      ...node,
      attempts: Arr.map(node.attempts, (a, i): Att => {
        if (i === index)
          return {
            ...a,
            phase: "running",
            nowMs,
            epochFloor: current.epoch,
            ...deliveryFloors(scenario, node, request),
            lifts:
              request._tag === "spend" && current.mode !== "active"
                ? resuming
                : null,
            mustAccept:
              alone && mustAccept(scenario, node.checked, request, nowMs),
          };
        return a.phase === "running"
          ? {
              ...a,
              mustAccept: false,
              lifts:
                a.lifts !== null && mayResume(request)
                  ? [...a.lifts, index]
                  : a.lifts,
            }
          : a;
      }),
    };
  };

  const advance = Effect.fnUntraced(function* (
    args: AdvanceArgs
  ): Effect.fn.Return<boolean, never, R> {
    const { node, from, index, allowed } = args;
    const prep = yield* rt.prepAdvance(args, scenario.requests, takeStep);
    if (prep === null) return false;
    const { attempt, request, via, lost, result } = prep;
    const step = Result.getOrUndefined(result);
    if (step?._tag === "wait") return false;
    if (!allowed(via) && !allowed(lost)) return true;
    if (allowed(via)) followed = node.depth + 1;
    if (rt.handleStepFailure(result, step, node, via, fail)) return true;
    if (step === undefined) return true;
    if (step.transaction === true) transactions += 1;
    else if (changedKeys(node.durable, step.durable) > 1) {
      fail(bMsg.undeclaredStep(index), [...pathTo(node), via]);
      return true;
    }
    const steps = attempt.steps + 1;
    const wrote = attempt.wrote || idOf(step.durable) !== idOf(node.durable);
    const spinning = rt.isSpinningAdvance(step, node, attempt, idOf);
    if (spinning || steps > scenario.maxStepsPerAttempt) {
      const msg = bMsg.stepBudget(index, scenario.maxStepsPerAttempt, spinning);
      fail(msg, [...pathTo(node), via]);
      return true;
    }
    const replace = (next: Att) =>
      Arr.map(from.attempts, (a, i) => (i === index ? next : a));
    if (step._tag === "advance")
      return rt.pushAdvanceStep(
        allowed,
        via,
        from,
        node,
        step,
        attempt,
        steps,
        wrote,
        replace,
        push
      );
    if (node.crashes < scenario.maxCrashes && allowed(lost))
      yield* crash(
        rt.crashBeforeReply(from, node, replace({ ...attempt, wrote })),
        lost,
        step.durable
      );
    if (!allowed(via)) return true;
    const next = rt.makeDoneNode(
      from,
      node,
      step.durable,
      via,
      replace({
        ...Sc.PENDING,
        phase: "done",
        lifts: attempt.lifts,
        outcome: step.outcome,
      })
    );
    const breaches = judgeOutcome(
      scenario,
      attempt,
      request,
      step.outcome,
      `requests[${String(index)}]`
    );
    yield* rt.finishDoneStep({
      node,
      via,
      next,
      outcome: step.outcome,
      request,
      acceptedKinds,
      breaches,
      fail,
      settle,
    });
    return true;
  });

  const states = yield* rt.runExploration({
    initial: seam.initial,
    scenario,
    queue,
    getBreachDepth: st.getBreachDepth,
    follow,
    observe,
    settle,
    started,
    advance,
    countStart,
    crash,
    fail,
  });
  if (states < queue.length)
    fail(bMsg.stateBudget(scenario.maxStates, "state-budget-exceeded"), []);
  if (
    follow !== undefined &&
    (followed !== follow.length || (follow.length === 0 && findings.size === 0))
  )
    fail(bMsg.unrealizable(follow.length, followed), []);
  if (findings.size === 0 && follow === undefined) {
    for (const fault of scenario.faults)
      if (exercised[fault] === 0) fail(bMsg.vacuousFault(fault), []);
    for (const { request } of scenario.requests)
      if (!acceptedKinds.has(request._tag))
        fail(bMsg.vacuousRequest(request._tag), []);
  }
  return buildVerdict(
    rt.verdictArgs(scenario.seamId, states, transactions, exercised, findings)
  );
});
export const runAdversarialSeam = <E = never, R = never>(
  input: RunAdversarialSeamInput<E, R>
): Eff<Sc.AdversarialSeamVerdict, R> => explore(input);
export const replaySeamWitness = <E = never, R = never>({
  seam,
  scenario,
  witness,
}: RunAdversarialSeamInput<E, R> & {
  readonly witness: ReadonlyArray<Sc.SeamWitnessStep>;
}): Eff<ReadonlyArray<Sc.AdversarialSeamFinding>, R> =>
  Effect.map(explore({ seam, scenario, follow: witness }), (v) => v.violations);
