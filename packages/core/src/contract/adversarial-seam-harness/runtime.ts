import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";

import { kit } from "../text.ts";
import { type BreachReporter, exploreOps as eo } from "./explore-helpers.ts";
import { harnessOps as h } from "./helpers.ts";
import {
  type AdversarialSeamFinding,
  type AdversarialSeamViolationCode,
  type Attempt,
  type Breach,
  type BuildVerdictInput,
  type Node,
  noneExercised,
  type ScenarioRequests,
  type SeamDurable,
  type SeamFault,
  type SeamObservation,
  type SeamOutcome,
  type SeamRequest,
  type SeamSnapshot,
  type SeamStep,
  type SeamWitnessStep,
} from "./schema.ts";

const { governanceNow, nodeQueueKey, pathTo } = h;

export interface AdvanceArgs {
  readonly node: Node;
  readonly from: Node;
  readonly index: number;
  readonly action: "start" | "step";
  readonly allowed: (via: SeamWitnessStep) => boolean;
}

type SnapshotsRes = Result.Result<ReadonlyArray<SeamSnapshot>, Breach>;
type ObsRes = Result.Result<SeamObservation, Breach>;

export type RecRes = Result.Result<
  { readonly durable: SeamDurable; readonly seen: SeamObservation },
  Breach
>;

const runRecoveryCheck = Effect.fnUntraced(function* <R>(args: {
  readonly durable: SeamDurable;
  readonly recover: (d: SeamDurable) => Effect.Effect<SnapshotsRes, never, R>;
  readonly observe: (d: SeamDurable) => Effect.Effect<ObsRes, never, R>;
  readonly bulkWrite: (
    start: SeamDurable,
    steps: ReadonlyArray<SeamSnapshot>,
    run: string
  ) => ReadonlyArray<Breach>;
  readonly checkBulk: (
    bulk: ReadonlyArray<Breach>
  ) => Result.Result<void, Breach>;
  readonly checkPartial: (
    partial: SeamSnapshot,
    i: number,
    seen: Result.Success<SeamObservation, Breach>
  ) => Effect.Effect<ReadonlyArray<Breach>, never, R>;
}): Effect.fn.Return<RecRes, never, R> {
  const snapshots = yield* args.recover(args.durable);
  if (Result.isFailure(snapshots)) return Result.fail(snapshots.failure);
  const last = snapshots.success.at(-1)?.durable ?? args.durable;
  const seen = yield* args.observe(last);
  if (Result.isFailure(seen)) return Result.fail(seen.failure);
  const bulkCheck = args.checkBulk(
    args.bulkWrite(args.durable, snapshots.success, "first")
  );
  if (Result.isFailure(bulkCheck)) return Result.fail(bulkCheck.failure);
  const problems = yield* Effect.forEach(
    snapshots.success,
    (partial, i) => args.checkPartial(partial, i, seen),
    { concurrency: 1 }
  );
  const problem = Arr.flatten(problems)[0];
  return problem === undefined
    ? Result.succeed({ durable: last, seen: seen.success })
    : Result.fail(problem);
});

const runSettle = Effect.fnUntraced(function* <R>(args: {
  readonly node: Node;
  readonly seen: SeamObservation | undefined;
  readonly observe: (
    d: SeamDurable
  ) => Effect.Effect<Result.Result<SeamObservation, Breach>, never, R>;
  readonly judge: (
    attempts: ReadonlyArray<Attempt>,
    before: SeamObservation,
    now: SeamObservation
  ) => ReadonlyArray<Breach>;
  readonly clearAttempt: (a: Attempt) => Attempt;
  readonly push: (node: Node) => void;
  readonly fail: BreachReporter;
}): Effect.fn.Return<void, never, R> {
  const { node, seen } = args;
  if (Arr.some(node.attempts, (a) => a.phase === "running")) {
    args.push(node);
    return;
  }
  const observed =
    seen === undefined
      ? yield* args.observe(node.durable)
      : Result.succeed(seen);
  if (Result.isFailure(observed)) {
    args.fail(observed.failure, pathTo(node));
    return;
  }
  const breaches = args.judge(node.attempts, node.checked, observed.success);
  for (const b of breaches) args.fail(b, pathTo(node));
  if (breaches.length === 0)
    args.push({
      ...node,
      attempts: Arr.map(node.attempts, args.clearAttempt),
      checked: observed.success,
    });
});

const finishCrash = Effect.fnUntraced(function* <R>(args: {
  readonly next: Node;
  readonly durable: SeamDurable;
  readonly recovered: (d: SeamDurable) => Effect.Effect<RecRes, never, R>;
  readonly settle: (
    n: Node,
    seen: SeamObservation | undefined
  ) => Effect.Effect<void, never, R>;
  readonly fail: BreachReporter;
}): Effect.fn.Return<void, never, R> {
  const result = yield* args.recovered(args.durable);
  if (Result.isFailure(result)) args.fail(result.failure, pathTo(args.next));
  else
    yield* args.settle(
      { ...args.next, durable: result.success.durable },
      result.success.seen
    );
});

const isSpinningAdvance = (
  step: {
    readonly _tag: string;
    readonly durable: SeamDurable;
    readonly local?: S.Json;
  },
  node: Node,
  attempt: Attempt,
  idOf: (v: S.Json | undefined) => number
): boolean =>
  step._tag === "advance" &&
  idOf(step.durable) === idOf(node.durable) &&
  idOf(step.local) === idOf(attempt.local);

const finishDoneStep = Effect.fnUntraced(function* <R>(args: {
  readonly node: Node;
  readonly via: SeamWitnessStep;
  readonly next: Node;
  readonly outcome: SeamOutcome;
  readonly request: SeamRequest;
  readonly acceptedKinds: Set<string>;
  readonly breaches: ReadonlyArray<Breach>;
  readonly fail: BreachReporter;
  readonly settle: (
    n: Node,
    seen: SeamObservation | undefined
  ) => Effect.Effect<void, never, R>;
}): Effect.fn.Return<void, never, R> {
  if (args.outcome === "accepted") args.acceptedKinds.add(args.request._tag);
  for (const b of args.breaches) args.fail(b, [...pathTo(args.node), args.via]);
  if (args.breaches.length === 0) yield* args.settle(args.next, undefined);
});

const runExploration = Effect.fnUntraced(function* <R>(args: {
  readonly initial: SeamDurable;
  readonly scenario: ScenarioRequests & {
    readonly maxStates: number;
    readonly clockSkewsMs: ReadonlyArray<number>;
    readonly maxCrashes: number;
  };
  readonly queue: ReadonlyArray<Node>;
  readonly getBreachDepth: () => number;
  readonly follow: ReadonlyArray<SeamWitnessStep> | undefined;
  readonly observe: (
    d: SeamDurable
  ) => Effect.Effect<Result.Result<SeamObservation, Breach>, never, R>;
  readonly settle: (
    n: Node,
    seen: SeamObservation | undefined
  ) => Effect.Effect<void, never, R>;
  readonly started: (node: Node, index: number, skew: number) => Node;
  readonly advance: (input: AdvanceArgs) => Effect.Effect<boolean, never, R>;
  readonly countStart: (node: Node, index: number, skew: number) => void;
  readonly crash: (
    node: Node,
    via: SeamWitnessStep,
    durable: SeamDurable
  ) => Effect.Effect<void, never, R>;
  readonly fail: BreachReporter;
}): Effect.fn.Return<number, never, R> {
  yield* eo.initRoot({
    initial: args.initial,
    requests: args.scenario.requests,
    observe: args.observe,
    settle: args.settle,
    fail: args.fail,
  });
  return yield* eo.runExploreLoop({
    queue: args.queue,
    maxStates: args.scenario.maxStates,
    expand: (node) =>
      eo.expandNode({
        node,
        breachDepth: args.getBreachDepth(),
        follow: args.follow,
        clockSkewsMs: args.scenario.clockSkewsMs,
        maxCrashes: args.scenario.maxCrashes,
        started: args.started,
        advance: args.advance,
        countStart: args.countStart,
        crash: args.crash,
        fail: args.fail,
      }),
  });
});

const createExploreState = (idOf: (value: S.Json | undefined) => number) => {
  const exercised = noneExercised();
  const acceptedKinds = new Set<string>();
  const findings = new Map<
    AdversarialSeamViolationCode,
    AdversarialSeamFinding
  >();
  const queue: Array<Node> = [];
  const visited = new Set<string>();
  let breachDepth = Number.POSITIVE_INFINITY;
  const fail: BreachReporter = (b, witness) => {
    if (!findings.has(b.code)) findings.set(b.code, { ...b, witness });
    breachDepth = Math.min(breachDepth, witness.length);
  };
  const push = (node: Node) => {
    const key = nodeQueueKey(node, idOf);
    if (visited.has(key)) return;
    visited.add(key);
    queue.push(node);
  };
  return {
    exercised,
    acceptedKinds,
    findings,
    queue,
    getBreachDepth: () => breachDepth,
    fail,
    push,
  };
};

const pushAdvanceStep = (
  allowed: (via: SeamWitnessStep) => boolean,
  via: SeamWitnessStep,
  from: Node,
  node: Node,
  step: Extract<SeamStep, { readonly _tag: "advance" }>,
  attempt: Attempt,
  steps: number,
  wrote: boolean,
  replace: (next: Attempt) => ReadonlyArray<Attempt>,
  push: (n: Node) => void
): boolean => {
  if (allowed(via))
    push({
      ...from,
      depth: node.depth + 1,
      durable: step.durable,
      attempts: replace({ ...attempt, local: step.local, steps, wrote }),
      parent: node,
      via,
    });
  return true;
};

const prepAdvance = Effect.fnUntraced(function* <R>(
  args: AdvanceArgs,
  requests: ScenarioRequests["requests"],
  takeStep: (i: {
    readonly durable: SeamDurable;
    readonly local: S.Json;
    readonly request: SeamRequest;
    readonly nowMs: number;
    readonly index: number;
  }) => Effect.Effect<Result.Result<SeamStep, Breach>, never, R>
) {
  const attempt = args.from.attempts[args.index];
  const request = requests[args.index]?.request;
  if (attempt === undefined || request === undefined) return null;
  const via: SeamWitnessStep = {
    action: args.action,
    attempt: args.index,
    nowMs: attempt.nowMs,
  };
  const lost: SeamWitnessStep = { ...via, action: "crash-before-reply" };
  const result = yield* takeStep({
    durable: args.node.durable,
    local: attempt.local,
    request,
    nowMs: attempt.nowMs,
    index: args.index,
  });
  return { attempt, request, via, lost, result };
});

const makeCrashNode = (
  node: Node,
  durable: SeamDurable,
  via: SeamWitnessStep,
  crashes: number,
  attempts: ReadonlyArray<Attempt>
): Node => ({
  ...node,
  durable,
  crashes,
  depth: node.depth + 1,
  attempts,
  parent: node,
  via,
});

const makeDoneNode = (
  from: Node,
  node: Node,
  durable: SeamDurable,
  via: SeamWitnessStep,
  attempts: ReadonlyArray<Attempt>
): Node => ({
  ...from,
  depth: node.depth + 1,
  durable,
  attempts,
  parent: node,
  via,
});

const crashBeforeReply = (
  from: Node,
  node: Node,
  attempts: ReadonlyArray<Attempt>
): Node => ({
  ...from,
  attempts,
  parent: node.parent,
  via: node.via,
});

const prepStart = (
  scenario: ScenarioRequests,
  node: Node,
  index: number,
  skew: number
) => {
  const entry = scenario.requests[index];
  if (entry === undefined) return null;
  return {
    request: entry.request,
    nowMs: entry.atMs + skew,
    alone: !Arr.some(node.attempts, (a) => a.phase === "running"),
    current: governanceNow(scenario, node),
  };
};

const handleStepFailure = (
  result: Result.Result<SeamStep, Breach>,
  step: SeamStep | undefined,
  node: Node,
  via: SeamWitnessStep,
  fail: BreachReporter
): boolean => {
  if (!Result.isFailure(result) && step !== undefined) return false;
  if (Result.isFailure(result)) fail(result.failure, [...pathTo(node), via]);
  return true;
};

const verdictArgs = (
  seamId: string,
  states: number,
  transactions: number,
  exercised: Readonly<Record<SeamFault, number>>,
  findings: ReadonlyMap<AdversarialSeamViolationCode, AdversarialSeamFinding>
): BuildVerdictInput => ({
  seamId,
  states,
  transactions,
  exercised,
  violations: kit.sortBy([...findings.values()], (f) => f.code),
});

const runPartialRecover = Effect.fnUntraced(function* <R>(args: {
  readonly partial: SeamSnapshot;
  readonly i: number;
  readonly seen: Result.Success<SeamObservation, Breach>;
  readonly onTx: () => void;
  readonly recover: (d: SeamDurable) => Effect.Effect<SnapshotsRes, never, R>;
  readonly observe: (d: SeamDurable) => Effect.Effect<ObsRes, never, R>;
  readonly bulkWrite: (
    start: SeamDurable,
    steps: ReadonlyArray<SeamSnapshot>,
    run: string
  ) => ReadonlyArray<Breach>;
  readonly checkRerun: (rerun: ReadonlyArray<Breach>) => ReadonlyArray<Breach>;
  readonly checkIdem: (
    after: Result.Success<SeamObservation, Breach>,
    seen: Result.Success<SeamObservation, Breach>,
    i: number
  ) => ReadonlyArray<Breach>;
}): Effect.fn.Return<ReadonlyArray<Breach>, never, R> {
  if (args.partial.transaction === true) args.onTx();
  const again = yield* args.recover(args.partial.durable);
  if (Result.isFailure(again)) return [again.failure];
  const rerun = args.checkRerun(
    args.bulkWrite(args.partial.durable, again.success, "resumed")
  );
  if (rerun.length > 0) return rerun;
  const after = yield* args.observe(
    again.success.at(-1)?.durable ?? args.partial.durable
  );
  if (Result.isFailure(after)) return [after.failure];
  return args.checkIdem(after, args.seen, args.i);
});

const makeOnce = <E, R, T>(
  name: string,
  run: () => Effect.Effect<unknown, E, R>,
  onCloned: (cloned: unknown) => Result.Result<T, Breach>
): Effect.Effect<Result.Result<T, Breach>, never, R> =>
  Effect.map(Effect.exit(Effect.suspend(run)), (exit) => {
    const cloned = eo.exitToCloned(name, exit);
    return Result.isFailure(cloned)
      ? Result.fail(cloned.failure)
      : onCloned(cloned.success);
  });

export const runtimeOps = {
  crashBeforeReply,
  createExploreState,
  finishCrash,
  finishDoneStep,
  handleStepFailure,
  isSpinningAdvance,
  makeCrashNode,
  makeDoneNode,
  makeOnce,
  prepAdvance,
  prepStart,
  pushAdvanceStep,
  runExploration,
  runPartialRecover,
  runRecoveryCheck,
  runSettle,
  verdictArgs,
};
