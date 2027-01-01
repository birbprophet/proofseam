import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "../receipt.ts";
import { digestOf, strict } from "../text.ts";
import {
  type AddBreach,
  checkInitialObservation,
  deliver,
  freeze,
  govern,
  identity,
  memoEffect,
  observationKey,
  pathTo,
  sameEvent,
  sameGrant,
  slot,
  spend,
  standardScenarioCommon,
} from "./helpers.ts";
import {
  ADVERSARIAL_SEAM_SCHEMA_VERSION,
  type AdversarialSeam,
  type AdversarialSeamFinding,
  type AdversarialSeamVerdict,
  type Attempt,
  type Breach,
  breach,
  decodeObservation,
  decodeSnapshots,
  decodeStep,
  Durable,
  type Event,
  type Grant,
  type Move,
  type Node,
  noneExercised,
  PENDING,
  type ScenarioRequests,
  type SeamDurable,
  type SeamFault,
  type SeamObservation,
  type SeamOutcome,
  type SeamRequest,
  type SeamWitnessStep,
} from "./schema.ts";

export type BreachReporter = (
  b: Breach,
  witness: ReadonlyArray<SeamWitnessStep>
) => void;

export type DecodeFn<T> = (
  raw: unknown,
  options: typeof strict
) => Result.Result<T, { readonly message: string }>;

export type CallAdapter<E, R> = <T>(
  name: string,
  run: () => Effect.Effect<unknown, E, R>,
  decode: DecodeFn<T>
) => Effect.Effect<Result.Result<T, Breach>, never, R>;

const verdictDigest = (body: {
  readonly schemaVersion: typeof ADVERSARIAL_SEAM_SCHEMA_VERSION;
  readonly accepted: boolean;
  readonly seamId: string;
  readonly states: number;
  readonly transactions: number;
  readonly exercised: Readonly<Record<SeamFault, number>>;
  readonly violations: ReadonlyArray<AdversarialSeamFinding>;
}) =>
  digestOf("adversarial-seam-verdict/1", [
    canonicalJson({
      ...body,
      exercised: { ...body.exercised },
      violations: Arr.map(body.violations, (v) => ({
        ...v,
        witness: Arr.map(v.witness, (w) => ({ ...w })),
      })),
    }),
  ]);

const exitToCloned = <E>(
  name: string,
  exit: Exit.Exit<unknown, E>
): Result.Result<unknown, Breach> => {
  if (Exit.isFailure(exit))
    return Result.fail(
      breach(
        "adapter-failure",
        name,
        "a result",
        `failed: ${String(Cause.squash(exit.cause))}`
      )
    );
  const cloned = Result.try(() => structuredClone(exit.value));
  if (Result.isFailure(cloned))
    return Result.fail(
      breach("adapter-failure", name, "plain data", "not cloneable")
    );
  return cloned;
};

const decodeFailureBreach = (name: string, message: string): Breach =>
  breach(
    name === "observe" ? "invalid-observation" : "adapter-failure",
    name,
    "a well-formed result",
    message
  );

const nondeterministicBreach = (name: string): Breach =>
  breach(
    "nondeterministic-adapter",
    name,
    "the same result for the same input",
    "two different results"
  );

const invalidScenarioVerdict = (
  message: string,
  build: (input: {
    readonly seamId: string;
    readonly states: number;
    readonly transactions: number;
    readonly exercised: Readonly<Record<SeamFault, number>>;
    readonly violations: ReadonlyArray<AdversarialSeamFinding>;
  }) => AdversarialSeamVerdict
): AdversarialSeamVerdict =>
  build({
    seamId: "<input>",
    states: 0,
    transactions: 0,
    exercised: noneExercised(),
    violations: [
      {
        ...breach("invalid-input", "scenario", "a valid scenario", message),
        witness: [],
      },
    ],
  });

const initRoot = Effect.fnUntraced(function* <R>(args: {
  readonly initial: SeamDurable;
  readonly requests: ScenarioRequests["requests"];
  readonly observe: (
    d: SeamDurable
  ) => Effect.Effect<Result.Result<SeamObservation, Breach>, never, R>;
  readonly settle: (
    n: Node,
    seen: SeamObservation | undefined
  ) => Effect.Effect<void, never, R>;
  readonly fail: BreachReporter;
}): Effect.fn.Return<void, never, R> {
  const initial = Result.try(() => structuredClone(args.initial));
  const root = Result.isFailure(initial)
    ? initial
    : Result.map(S.decodeResult(Durable)(initial.success), freeze);
  if (Result.isFailure(root)) {
    args.fail(
      breach("adapter-failure", "initial", "a JSON object", "not JSON"),
      []
    );
    return;
  }
  const seen = yield* args.observe(root.success);
  if (Result.isFailure(seen)) {
    args.fail(seen.failure, []);
    return;
  }
  const initErr = checkInitialObservation(seen.success);
  if (initErr !== null) {
    args.fail(initErr, []);
    return;
  }
  yield* args.settle(
    {
      durable: root.success,
      attempts: Arr.map(args.requests, () => PENDING),
      crashes: 0,
      depth: 0,
      checked: seen.success,
      parent: null,
      via: null,
    },
    seen.success
  );
});

const expandNode = Effect.fnUntraced(function* <R>(args: {
  readonly node: Node;
  readonly breachDepth: number;
  readonly follow: ReadonlyArray<SeamWitnessStep> | undefined;
  readonly clockSkewsMs: ReadonlyArray<number>;
  readonly maxCrashes: number;
  readonly started: (node: Node, index: number, skew: number) => Node;
  readonly advance: (input: {
    readonly node: Node;
    readonly from: Node;
    readonly index: number;
    readonly action: "start" | "step";
    readonly allowed: (via: SeamWitnessStep) => boolean;
  }) => Effect.Effect<boolean, never, R>;
  readonly countStart: (node: Node, index: number, skew: number) => void;
  readonly crash: (
    node: Node,
    via: SeamWitnessStep,
    durable: SeamDurable
  ) => Effect.Effect<void, never, R>;
  readonly fail: BreachReporter;
}): Effect.fn.Return<void, never, R> {
  const { node, follow } = args;
  if (node.depth >= args.breachDepth) return;
  const wanted = follow?.[node.depth];
  const allowed = (via: SeamWitnessStep) =>
    follow === undefined ||
    (wanted !== undefined &&
      wanted.action === via.action &&
      wanted.attempt === via.attempt &&
      wanted.nowMs === via.nowMs);
  const moves = Arr.flatMap(
    node.attempts,
    (attempt, index): ReadonlyArray<Move> => {
      if (attempt.phase === "running")
        return [{ from: node, index, action: "step", skew: 0 }];
      return attempt.phase === "pending"
        ? Arr.map(
            args.clockSkewsMs,
            (skew): Move => ({
              from: args.started(node, index, skew),
              index,
              action: "start",
              skew,
            })
          )
        : [];
    }
  );
  const moved = yield* Effect.forEach(
    moves,
    ({ from, index, action, skew }) =>
      Effect.map(
        args.advance({ node, from, index, action, allowed }),
        (ran) => {
          if (action === "start") args.countStart(node, index, skew);
          return ran;
        }
      ),
    { concurrency: 1 }
  );
  const via: SeamWitnessStep = {
    action: "crash",
    attempt: null,
    nowMs: null,
  };
  if (
    Arr.some(node.attempts, (a) => a.phase === "running") &&
    node.crashes < args.maxCrashes &&
    allowed(via)
  )
    yield* args.crash(node, via, node.durable);
  if (moves.length > 0 && !Arr.some(moved, (ran) => ran))
    args.fail(
      breach(
        "deadlock",
        "scenario",
        "some attempt can advance",
        "every unfinished attempt waits"
      ),
      pathTo(node)
    );
});

const hasRivalSpend = (
  requests: ScenarioRequests["requests"],
  attempts: ReadonlyArray<Attempt>,
  pool: string
): boolean =>
  Arr.some(
    requests,
    ({ request: r }, i) =>
      attempts[i]?.phase === "running" && r._tag === "spend" && r.pool === pool
  );

const hasIdCollision = (
  grants: ReadonlyArray<Grant>,
  request: Pick<Grant, "externalId" | "client">
): boolean =>
  Arr.some(
    grants,
    (g) => g.externalId === request.externalId && g.client !== request.client
  );

const hasReorder = (
  subjects: SeamObservation["subjects"],
  request: Pick<Event, "subject" | "version">
): boolean =>
  Arr.some(
    subjects,
    (s) => s.subject === request.subject && s.version > request.version
  );

const isCurrentGov =
  (now: SeamObservation) =>
  (r: SeamRequest): boolean =>
    r._tag === "govern" &&
    r.epoch === now.governance.epoch &&
    r.mode === now.governance.mode &&
    r.proposalId === now.governance.proposalId;

const baseScenarios = (seamId: string) => {
  const common = standardScenarioCommon(seamId);
  return {
    common,
    s1: {
      ...common,
      faults: ["crash", "duplicate"] as const,
      requests: [
        spend("alice", "order-1", 6),
        spend("alice", "order-1", 4),
        deliver(10_000, 1, "order", 1),
        govern("resume-1", 1, "active"),
      ] as const,
      clockSkewsMs: [0] as const,
      maxCrashes: 2,
    },
    s2: {
      ...common,
      faults: ["crash", "concurrency", "duplicate", "id-collision"] as const,
      requests: [
        spend("alice", "order-1", 5),
        spend("alice", "order-1", 5),
        spend("bob", "order-1", 5),
        spend("carol", "order-2", 5),
      ] as const,
      clockSkewsMs: [0] as const,
      maxCrashes: 1,
    },
    s4: {
      ...common,
      faults: ["crash", "clock-skew", "stale-epoch"] as const,
      requests: [
        govern("guardian-halt", 2, "halted"),
        govern("stale-resume", 1, "active"),
        govern("rival-resume", 2, "active"),
        spend("alice", "order-1", 6),
      ] as const,
      clockSkewsMs: [0, -1_000] as const,
      maxCrashes: 1,
    },
  };
};

const bMsg = {
  expDel: (
    target: string,
    ttl: number,
    req: Extract<SeamRequest, { readonly _tag: "deliver" }>,
    att: Attempt
  ) =>
    breach(
      "expired-delivery",
      target,
      `issued at most ${String(ttl)} ms before now`,
      `issued ${String(req.issuedAtMs)}, now ${String(att.nowMs)}`
    ),
  expNonce: (
    target: string,
    att: Attempt,
    nonceWindow: number,
    nonce: number
  ) =>
    breach(
      "expired-nonce",
      target,
      `nonce above ${String(att.nonceFloor - nonceWindow)}`,
      `nonce ${String(nonce)}`
    ),
  staleVersion: (target: string, floor: number, version: number) =>
    breach(
      "stale-version-accepted",
      target,
      `version above ${String(floor)}`,
      `version ${String(version)}`
    ),
  staleEpoch: (target: string, floor: number, epoch: number) =>
    breach(
      "stale-epoch-accepted",
      target,
      `epoch above ${String(floor)}`,
      `epoch ${String(epoch)}`
    ),
  unjustifiedRefusal: (target: string, outcome: SeamOutcome) =>
    breach("unjustified-refusal", target, "accepted when run alone", outcome),
  spendWhileHalted: (target: string) =>
    breach(
      "spend-while-halted",
      target,
      "no spend unless a resume took effect",
      "applied"
    ),
  undeclaredRecover: (run: string, idx: number) =>
    breach(
      "undeclared-transaction",
      "recover",
      "at most one key written per recovery snapshot",
      `${run} snapshot ${String(idx)} wrote several`
    ),
  recoveryNotIdem: (
    idx: number,
    seen: SeamObservation,
    after: SeamObservation
  ) =>
    breach(
      "recovery-not-idempotent",
      `snapshot ${String(idx)}`,
      observationKey(seen),
      observationKey(after)
    ),
  undeclaredStep: (idx: number) =>
    breach(
      "undeclared-transaction",
      `requests[${String(idx)}]`,
      "at most one key written per step",
      "several keys written without transaction: true"
    ),
  stepBudget: (idx: number, max: number, spinning: boolean) =>
    breach(
      "step-budget-exceeded",
      `requests[${String(idx)}]`,
      `progress within ${String(max)} steps`,
      spinning ? "a step that changes nothing" : "still running"
    ),
  stateBudget: (max: number, _code?: string) =>
    breach(
      "state-budget-exceeded",
      "scenario",
      `at most ${String(max)} states`,
      "exploration incomplete"
    ),
  unrealizable: (expected: number, actual: number) =>
    breach(
      "unrealizable-witness",
      "witness",
      `${String(expected)} realizable steps, at least one`,
      `${String(actual)} followed`
    ),
  vacuousFault: (fault: SeamFault) =>
    breach("vacuous-fault", fault, "injected at least once", "never"),
  vacuousRequest: (tag: string) =>
    breach("vacuous-request", tag, "accepted once", "never"),
};

const buildStandardScenarios = (
  seamId: string,
  s3Extra: ReturnType<typeof deliver>,
  s5Extra: ReturnType<typeof deliver>
) => {
  const { common, s1, s2, s4 } = baseScenarios(seamId);
  return [
    s1,
    s2,
    {
      ...common,
      faults: ["crash", "replay", "reorder", "clock-skew"] as const,
      requests: [
        deliver(10_000, 3, "order", 1),
        deliver(10_999, 3, "order", 1),
        deliver(10_000, 5, "order", 2),
        s3Extra,
      ] as const,
      clockSkewsMs: [1, -1] as const,
      maxCrashes: 1,
    },
    s4,
    {
      ...common,
      faults: ["crash"] as const,
      requests: [
        deliver(10_000, 5, "order", 1),
        s5Extra,
        deliver(10_000, 2, "refund", 1),
      ] as const,
      clockSkewsMs: [0] as const,
      maxCrashes: 1,
    },
  ];
};

const makeAdapters = <E, R>(
  seam: AdversarialSeam<E, R>,
  idOf: (value: S.Json | undefined) => number,
  call: CallAdapter<E, R>
) => {
  const byDurable = (durable: SeamDurable) => String(idOf(durable));
  return {
    byDurable,
    observe: memoEffect(byDurable, (d: SeamDurable) =>
      call("observe", () => seam.observe(d), decodeObservation)
    ),
    recover: memoEffect(byDurable, (d: SeamDurable) =>
      call("recover", () => seam.recover(d), decodeSnapshots)
    ),
    takeStep: memoEffect(
      (i: {
        readonly durable: SeamDurable;
        readonly local: S.Json;
        readonly request: SeamRequest;
        readonly nowMs: number;
        readonly index: number;
      }) =>
        Arr.join(
          Arr.map([idOf(i.durable), idOf(i.local), i.index, i.nowMs], String),
          " "
        ),
      ({ durable, local, request, nowMs }) =>
        call(
          "step",
          () => seam.step({ durable, local, request, nowMs }),
          decodeStep
        )
    ),
  };
};

const addSubjectBreach = (
  subject: string,
  want: number | undefined,
  got: number | undefined,
  add: AddBreach
) =>
  add(
    want !== undefined && got !== undefined && got < want
      ? "stale-event-overwrite"
      : "torn-state",
    subject,
    `version ${String(want ?? "none")}`,
    `version ${String(got ?? "none")}`
  );

const checkGovPostEpoch = (
  epoch: number,
  accepted: ReadonlyArray<Extract<SeamRequest, { readonly _tag: "govern" }>>,
  isCurrent: (r: SeamRequest) => boolean,
  attribute: (
    matches: (request: SeamRequest) => boolean,
    unexplained: () => void
  ) => void,
  torn: () => void
) => {
  if (Arr.some(accepted, (r) => r.epoch === epoch)) {
    if (!Arr.some(accepted, isCurrent)) torn();
  } else attribute(isCurrent, torn);
};

const runExploreLoop = Effect.fnUntraced(function* <R>(args: {
  readonly queue: ReadonlyArray<Node>;
  readonly maxStates: number;
  readonly expand: (node: Node) => Effect.Effect<void, never, R>;
}): Effect.fn.Return<number, never, R> {
  let states = 0;
  yield* Effect.whileLoop({
    while: () => states < Math.min(args.queue.length, args.maxStates),
    body: () => {
      const node = args.queue[states];
      states += 1;
      return node === undefined ? Effect.void : args.expand(node);
    },
    step: () => undefined,
  });
  return states;
});

export const exploreOps = {
  addSubjectBreach,
  bMsg,
  baseScenarios,
  buildStandardScenarios,
  checkGovPostEpoch,
  decodeFailureBreach,
  exitToCloned,
  expandNode,
  hasIdCollision,
  hasReorder,
  hasRivalSpend,
  initRoot,
  invalidScenarioVerdict,
  isCurrentGov,
  makeAdapters,
  nondeterministicBreach,
  runExploreLoop,
  sameEvent,
  sameGrant,
  slot,
  identity,
  verdictDigest,
};
