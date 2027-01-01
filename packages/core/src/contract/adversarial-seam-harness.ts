import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  type DecodeFn,
  exploreOps as eo,
} from "./adversarial-seam-harness/explore-helpers.ts";
import { harnessOps as h } from "./adversarial-seam-harness/helpers.ts";
import {
  type AdvanceArgs,
  runtimeOps as rt,
} from "./adversarial-seam-harness/runtime.ts";
import * as Sc from "./adversarial-seam-harness/schema.ts";
import { canonicalJson } from "./receipt.ts";
import { encodeSeamValue } from "./seam-value.ts";
import { kit, strict } from "./text.ts";

export {
  ADVERSARIAL_SEAM_SCHEMA_VERSION,
  type AdversarialSeam,
  AdversarialSeamFinding,
  AdversarialSeamVerdict,
  AdversarialSeamViolationCode,
  type SeamDurable,
  SeamFault,
  SeamMode,
  SeamObservation,
  SeamOutcome,
  SeamRequest,
  SeamSnapshot,
  SeamStep,
  type SeamStepInput,
  SeamWitnessStep,
} from "./adversarial-seam-harness/schema.ts";

const { bMsg } = eo;
const {
  deliver,
  freeze,
  identity,
  judgeMsg: jm,
  observationKey,
  pathTo,
  sameEvent,
  sameGrant,
  slot,
} = h;

export const AdversarialSeamScenario = Sc.AdversarialSeamScenarioBase.check(
  S.makeFilter(
    (s) =>
      (kit.uniqueBy(s.pools, (p) => p.pool) &&
        kit.uniqueBy(s.faults, (f) => f) &&
        new Set(s.clockSkewsMs).size === s.clockSkewsMs.length) ||
      "pools, faults, and clock skews must be unique"
  ),
  S.makeFilter(
    (s) =>
      Arr.every(
        s.requests,
        ({ request: r }) =>
          r._tag !== "spend" || Arr.some(s.pools, (p) => p.pool === r.pool)
      ) || "every spend must name a declared pool"
  )
);
export type AdversarialSeamScenario = typeof AdversarialSeamScenario.Type;

type Scen = AdversarialSeamScenario;
type Req = Sc.SeamRequest;
type Obs = Sc.SeamObservation;
type Att = Sc.Attempt;
type Br = Sc.Breach;
type Eff<T, R> = Effect.Effect<T, never, R>;

const inWindow = (
  r: Extract<Req, { readonly _tag: "deliver" }>,
  nowMs: number,
  ttlMs: number
) => nowMs >= r.issuedAtMs && nowMs < r.issuedAtMs + ttlMs;

const deliveryFloors = (scenario: Scen, node: Sc.Node, request: Req) => {
  if (request._tag !== "deliver") return { nonceFloor: -1, versionFloor: -1 };
  const applied = h.appliedDelivers(scenario, node);
  return {
    nonceFloor: h.newestOf(applied, request.stream),
    versionFloor: Arr.reduce(applied, -1, (n, e) =>
      e.subject === request.subject && !sameEvent(e, request)
        ? Math.max(n, e.version)
        : n
    ),
  };
};

const mustAccept = (
  scenario: Scen,
  state: Obs,
  request: Req,
  nowMs: number
): boolean => {
  if (request._tag === "govern") return request.epoch > state.governance.epoch;
  if (request._tag === "spend") {
    const { cap, spent } = h.poolLookup(
      scenario.pools,
      state.pools,
      request.pool
    );
    return (
      state.governance.mode === "active" &&
      cap._tag === "Some" &&
      spent._tag === "Some" &&
      spent.value.spent + request.amount <= cap.value.cap &&
      !Arr.some(state.grants, (g) => identity(g) === identity(request))
    );
  }
  const newest = h.newestOf(state.events, request.stream);
  return (
    inWindow(request, nowMs, scenario.ttlMs) &&
    request.nonce > newest - scenario.nonceWindow &&
    !Arr.some(
      state.events,
      (e) => slot(e) === slot(request) || e.eventId === request.eventId
    ) &&
    Arr.every(
      state.subjects,
      (s) => s.subject !== request.subject || s.version < request.version
    )
  );
};

const ineligible = (
  scenario: Scen,
  attempt: Att,
  request: Req,
  target: string
): ReadonlyArray<Br> => {
  const out: Array<Br> = [];
  if (request._tag === "deliver") {
    if (!inWindow(request, attempt.nowMs, scenario.ttlMs))
      out.push(bMsg.expDel(target, scenario.ttlMs, request, attempt));
    if (request.nonce <= attempt.nonceFloor - scenario.nonceWindow)
      out.push(
        bMsg.expNonce(target, attempt, scenario.nonceWindow, request.nonce)
      );
    if (request.version <= attempt.versionFloor)
      out.push(
        bMsg.staleVersion(target, attempt.versionFloor, request.version)
      );
  }
  if (request._tag === "govern" && request.epoch <= attempt.epochFloor)
    out.push(bMsg.staleEpoch(target, attempt.epochFloor, request.epoch));
  return out;
};

const judgeOutcome = (
  scenario: Scen,
  attempt: Att,
  request: Req,
  outcome: Sc.SeamOutcome,
  target: string
): ReadonlyArray<Br> => {
  if (outcome === "accepted")
    return ineligible(scenario, attempt, request, target);
  return attempt.mustAccept
    ? [eo.bMsg.unjustifiedRefusal(target, outcome)]
    : [];
};

const judgeState = (
  scenario: Scen,
  attempts: ReadonlyArray<Att>,
  before: Obs,
  now: Obs
): ReadonlyArray<Br> => {
  const out: Array<Br> = [];
  const add = h.makeAdd(out);
  const calls = h.makeCalls(scenario.requests, attempts, Sc.PENDING);
  type Call = (typeof calls)[number];
  const isCurrent = eo.isCurrentGov(now);
  const tookEffect = ({ request: r, attempt }: Call) =>
    attempt.outcome === "accepted" ||
    (attempt.lost !== null &&
      (isCurrent(r) ||
        (r._tag === "govern" && r.epoch < now.governance.epoch)));
  const halted = ({ attempt: { lifts }, target }: Call) =>
    lifts === null ||
    Arr.some(calls, (c, i) => lifts.includes(i) && tookEffect(c))
      ? []
      : [bMsg.spendWhileHalted(target)];
  for (const call of calls)
    if (call.attempt.outcome === "accepted") out.push(...halted(call));
  const attribute = (matches: (r: Req) => boolean, unexplained: () => void) => {
    const sources = Arr.flatMap(calls, (call) => {
      const { outcome, lost } = call.attempt;
      if (!matches(call.request)) return [];
      if (outcome === "accepted") return [[]];
      return lost === null ? [] : [[...lost, ...halted(call)]];
    });
    if (Arr.some(sources, (breaches) => breaches.length === 0)) return;
    if (sources.length === 0) unexplained();
    out.push(...sources.flat());
  };
  const acceptedOnce = (matches: (r: Req) => boolean, target: string) => {
    const replies = Arr.filter(
      calls,
      ({ request, attempt }) =>
        attempt.outcome === "accepted" && matches(request)
    ).length;
    if (replies > 1) jm.dupAccept(add, target, replies);
  };
  const unique = h.makeUnique(add);

  unique(now.grants, identity, "double-spend");
  unique(now.events, slot, "event-replayed");
  unique(now.events, (e) => e.eventId, "event-replayed");
  h.forEachGrant(now, before, attribute, add, (from, g) => {
    acceptedOnce(from, identity(g));
  });
  h.forEachEvent(now, before, attribute, add, (from, e) => {
    acceptedOnce(from, slot(e));
  });

  const poolNames = Arr.map(now.pools, (p) => p.pool);
  if (
    canonicalJson(kit.sortBy(poolNames, (p) => p)) !==
    h.expectedPoolsKey(scenario.pools)
  )
    jm.poolsMismatch(add, poolNames);
  for (const { pool, cap } of scenario.pools) {
    const granted = h.grantedForPool(now.grants, pool);
    const spent = Arr.findFirst(now.pools, (p) => p.pool === pool);
    if (spent._tag === "Some" && BigInt(spent.value.spent) !== granted)
      jm.tornSpent(add, pool, granted, spent.value.spent);
    if (granted > BigInt(cap)) jm.overAlloc(add, pool, cap, granted);
  }

  for (const { request: r, attempt, target } of calls) {
    if (attempt.outcome === null || attempt.outcome === "refused") continue;
    const code =
      attempt.outcome === "accepted" ? "lost-write" : "phantom-duplicate";
    if (r._tag === "spend" && !Arr.some(now.grants, (g) => sameGrant(g, r)))
      add(code, target, `grant for ${identity(r)}`, "none");
    h.checkDeliverOutcome(r, attempt, target, code, now, add);
  }
  for (const g of before.grants)
    if (!Arr.some(now.grants, (x) => sameGrant(x, g)))
      add("lost-write", identity(g), "settled grant kept", "gone");
  h.checkSettledEvents(before, now, add);

  for (const [subject, want, got] of h.subjectEntries(now, add))
    if (want !== got) eo.addSubjectBreach(subject, want, got, add);

  const accepted = h.acceptedGoverns(calls);
  for (const [i, a] of accepted.entries())
    if (Arr.some(accepted.slice(0, i), (b) => a.epoch === b.epoch))
      jm.epochConflict(add, a.epoch);
  const floor = h.govFloor(accepted, before.governance.epoch);
  const { epoch, mode, proposalId } = now.governance;
  const torn = () => jm.tornGov(add, epoch, mode, proposalId);
  if (epoch < floor) jm.epochRegression(add, floor, epoch);
  else if (epoch === before.governance.epoch) {
    if (h.govChanged(now.governance, before.governance)) torn();
  } else eo.checkGovPostEpoch(epoch, accepted, isCurrent, attribute, torn);
  return out;
};

const buildVerdict = (
  input: Sc.BuildVerdictInput
): Sc.AdversarialSeamVerdict => {
  const body = {
    schemaVersion: Sc.ADVERSARIAL_SEAM_SCHEMA_VERSION,
    accepted: input.violations.length === 0,
    ...input,
  };
  return { ...body, verdictDigest: eo.verdictDigest(body) };
};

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

export const standardAdversarialScenarios = (
  seamId: string
): ReadonlyArray<Scen> =>
  eo.buildStandardScenarios(
    seamId,
    [
      deliver(10_000, 3, "order", 1),
      deliver(10_999, 3, "order", 1),
      deliver(10_000, 5, "order", 2),
      deliver(10_000, 2, "invoice", 1),
    ],
    [
      deliver(10_000, 5, "order", 1),
      deliver(10_000, 1, "invoice", 1),
      deliver(10_000, 2, "refund", 1),
    ]
  );
