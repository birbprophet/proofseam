import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "../receipt.ts";
import { encodeSeamValue } from "../seam-value.ts";
import { kit } from "../text.ts";
import {
  ADVERSARIAL_SEAM_SCHEMA_VERSION,
  type AdversarialSeamViolationCode,
  type Attempt,
  type Breach,
  breach,
  type Event,
  type Grant,
  type Node,
  type ScenarioRequests,
  type SeamDurable,
  type SeamMode,
  SeamObservation,
  type SeamRequest,
  type SeamWitnessStep,
} from "./schema.ts";

const observationJson = S.encodeSync(SeamObservation);
export const observationKey = (o: SeamObservation) =>
  canonicalJson(observationJson(o));

const cached = <T extends object>(keyOf: (value: T) => string) => {
  const known = new WeakMap<T, string>();
  return (value: T): string => {
    const hit = known.get(value);
    if (hit !== undefined) return hit;
    const key = keyOf(value);
    if (Object.isFrozen(value)) known.set(value, key);
    return key;
  };
};

export const identity = cached((g: Pick<Grant, "client" | "externalId">) =>
  canonicalJson([g.client, g.externalId])
);

export const slot = cached((e: Pick<Event, "stream" | "nonce">) =>
  canonicalJson([e.stream, e.nonce])
);

export const sameGrant = (a: Grant, b: Grant) =>
  identity(a) === identity(b) && a.pool === b.pool && a.amount === b.amount;

export const sameEvent = (a: Event, b: Event) =>
  slot(a) === slot(b) &&
  a.eventId === b.eventId &&
  a.subject === b.subject &&
  a.version === b.version;

export const freeze = <T>(value: T): T => {
  if (typeof value === "object" && value !== null && !Object.isFrozen(value)) {
    Object.freeze(value);
    for (const child of Rec.values({ ...value })) freeze(child);
  }
  return value;
};

export const makeIntern = () => {
  const ids = new WeakMap<object, number>();
  const byText = new Map<string, number>();
  return (value: S.Json | undefined): number => {
    const known =
      typeof value === "object" && value !== null ? ids.get(value) : undefined;
    if (known !== undefined) return known;
    const text = encodeSeamValue(value);
    const id = byText.get(text) ?? byText.size;
    byText.set(text, id);
    if (typeof value === "object" && value !== null) ids.set(value, id);
    return id;
  };
};

export const pathTo = (node: Node): ReadonlyArray<SeamWitnessStep> => {
  const steps: Array<SeamWitnessStep> = [];
  for (let at: Node | null = node; at !== null; at = at.parent)
    if (at.via !== null) steps.push(at.via);
  return Arr.reverse(steps);
};

export const newestOf = (
  events: ReadonlyArray<Pick<Event, "stream" | "nonce">>,
  stream: string
) =>
  Arr.reduce(events, -1, (n, e) =>
    e.stream === stream ? Math.max(n, e.nonce) : n
  );

export const governanceNow = (
  scenario: ScenarioRequests,
  node: Node
): { readonly epoch: number; readonly mode: SeamMode } => {
  let top: { readonly epoch: number; readonly mode: SeamMode } =
    node.checked.governance;
  for (const [i, { request }] of scenario.requests.entries())
    if (
      request._tag === "govern" &&
      node.attempts[i]?.outcome === "accepted" &&
      request.epoch > top.epoch
    )
      top = request;
  return top;
};

export const makeChangedKeys = (
  idOf: (value: S.Json | undefined) => number
) => {
  const changes = new Map<string, number>();
  return (before: SeamDurable, after: SeamDurable): number => {
    const pair = `${String(idOf(before))} ${String(idOf(after))}`;
    const hit = changes.get(pair);
    if (hit !== undefined) return hit;
    const count = Arr.filter(
      Arr.dedupe([...Rec.keys(before), ...Rec.keys(after)]),
      (key) => idOf(before[key]) !== idOf(after[key])
    ).length;
    changes.set(pair, count);
    return count;
  };
};

export const memoEffect = <A, T, R>(
  keyOf: (input: A) => string,
  run: (input: A) => Effect.Effect<Result.Result<T, Breach>, never, R>
) => {
  const known = new Map<string, Result.Result<T, Breach>>();
  return (input: A): Effect.Effect<Result.Result<T, Breach>, never, R> => {
    const key = keyOf(input);
    const hit = known.get(key);
    return hit === undefined
      ? Effect.tap(run(input), (made) =>
          Effect.sync(() => {
            known.set(key, made);
          })
        )
      : Effect.succeed(hit);
  };
};

export const nodeQueueKey = (
  node: Node,
  idOf: (value: S.Json | undefined) => number
): string =>
  Arr.join(
    [
      String(idOf(node.durable)),
      String(node.crashes),
      String(idOf(node.checked)),
      ...Arr.map(node.attempts, (a) =>
        a.phase === "pending"
          ? "-"
          : Arr.join(
              Arr.map(
                [
                  a.phase,
                  idOf(a.local),
                  a.nowMs,
                  a.steps,
                  a.wrote,
                  a.epochFloor,
                  a.nonceFloor,
                  a.versionFloor,
                  canonicalJson(a.lifts),
                  a.mustAccept,
                  a.outcome,
                ],
                String
              ),
              ","
            )
      ),
    ],
    ";"
  );

export type AddBreach = (
  code: AdversarialSeamViolationCode,
  target: string,
  expected: string,
  actual: string
) => void;

export const checkUniqueItems = <T>(
  items: ReadonlyArray<T>,
  key: (item: T) => string,
  code: AdversarialSeamViolationCode,
  add: AddBreach
) => {
  const seen = new Set<string>();
  for (const item of items) {
    if (seen.has(key(item))) add(code, key(item), "one record", "two records");
    seen.add(key(item));
  }
};

export const checkSettledEvents = (
  before: SeamObservation,
  now: SeamObservation,
  add: AddBreach
) => {
  for (const e of before.events)
    if (!Arr.some(now.events, (x) => sameEvent(x, e)))
      add("lost-write", slot(e), "settled event kept", "gone");
};

export const checkDeliverOutcome = (
  r: SeamRequest,
  attempt: Attempt,
  target: string,
  code: AdversarialSeamViolationCode,
  now: SeamObservation,
  add: AddBreach
) => {
  if (
    r._tag === "deliver" &&
    !Arr.some(now.events, (e) =>
      attempt.outcome === "accepted" ? sameEvent(e, r) : slot(e) === slot(r)
    )
  )
    add(code, target, `event for ${slot(r)}`, "none");
};

export const collectSubjectMaps = (now: SeamObservation, add: AddBreach) => {
  const newest = new Map<string, number>();
  for (const e of now.events)
    newest.set(e.subject, Math.max(newest.get(e.subject) ?? 0, e.version));
  const subjects = new Map(
    Arr.map(now.subjects, (s) => [s.subject, s.version] as const)
  );
  if (subjects.size !== now.subjects.length)
    add("invalid-observation", "subjects", "unique subjects", "repeated");
  return { newest, subjects };
};

export const spend = (client: string, externalId: string, amount: number) => ({
  atMs: 10_000,
  request: {
    _tag: "spend" as const,
    client,
    externalId,
    pool: "sponsor",
    amount,
  },
});

export const deliver = (
  atMs: number,
  nonce: number,
  subject: string,
  version: number
) => ({
  atMs,
  request: {
    _tag: "deliver" as const,
    eventId: `event-${String(nonce)}`,
    stream: "webhook",
    nonce,
    subject,
    version,
    issuedAtMs: 10_000,
  },
});

export const govern = (proposalId: string, epoch: number, mode: SeamMode) => ({
  atMs: 10_000,
  request: { _tag: "govern" as const, proposalId, epoch, mode },
});

export const standardScenarioCommon = (seamId: string) => ({
  schemaVersion: ADVERSARIAL_SEAM_SCHEMA_VERSION,
  seamId,
  pools: [{ pool: "sponsor", cap: 10 }],
  ttlMs: 1_000,
  nonceWindow: 4,
  maxStepsPerAttempt: 12,
  maxStates: 200_000,
});

export const checkInitialObservation = (
  seen: SeamObservation
): Breach | null =>
  seen.grants.length > 0 ||
  seen.events.length > 0 ||
  seen.governance.mode !== "active"
    ? breach(
        "invalid-observation",
        "initial",
        "an active seam without grants or events",
        observationKey(seen)
      )
    : null;

export const judgeMsg = {
  dupAccept: (add: AddBreach, target: string, replies: number) =>
    add(
      "duplicate-acceptance",
      target,
      "one accepted reply per applied record",
      `${String(replies)} accepted replies`
    ),
  phantomGrant: (add: AddBreach, g: Grant) =>
    add("phantom-write", identity(g), "grant from an applied spend", "none"),
  phantomEvent: (add: AddBreach, e: Event) =>
    add("phantom-write", slot(e), "event from an applied delivery", "none"),
  poolsMismatch: (add: AddBreach, poolNames: ReadonlyArray<string>) =>
    add(
      "invalid-observation",
      "pools",
      "every declared pool once",
      canonicalJson(poolNames)
    ),
  tornSpent: (add: AddBreach, pool: string, granted: bigint, spent: number) =>
    add(
      "torn-state",
      pool,
      `spent equals granted ${String(granted)}`,
      `spent ${String(spent)}`
    ),
  overAlloc: (add: AddBreach, pool: string, cap: number, granted: bigint) =>
    add(
      "over-allocation",
      pool,
      `at most ${String(cap)}`,
      `granted ${String(granted)}`
    ),
  epochConflict: (add: AddBreach, epoch: number) =>
    add(
      "epoch-conflict",
      `epoch ${String(epoch)}`,
      "one accepted proposal",
      "two accepted proposals"
    ),
  epochRegression: (add: AddBreach, floor: number, epoch: number) =>
    add(
      "epoch-regression",
      "governance",
      `epoch at least ${String(floor)}`,
      `epoch ${String(epoch)}`
    ),
  tornGov: (
    add: AddBreach,
    epoch: number,
    mode: SeamMode,
    proposalId: string | null
  ) =>
    add(
      "torn-state",
      "governance",
      "exactly one applied proposal",
      canonicalJson([epoch, mode, proposalId])
    ),
};

export const expectedPoolsKey = (
  pools: ReadonlyArray<{ readonly pool: string }>
): string =>
  canonicalJson(
    kit.sortBy(
      Arr.map(pools, (p) => p.pool),
      (p) => p
    )
  );

export const grantedForPool = (
  grants: ReadonlyArray<Grant>,
  pool: string
): bigint =>
  Arr.reduce(grants, 0n, (n, g) => (g.pool === pool ? n + BigInt(g.amount) : n));

export const checkPhantomGrant = (
  before: SeamObservation,
  g: Grant,
  from: (r: SeamRequest) => boolean,
  attribute: (
    matches: (request: SeamRequest) => boolean,
    unexplained: () => void
  ) => void,
  add: AddBreach
) => {
  if (!Arr.some(before.grants, (x) => sameGrant(x, g)))
    attribute(from, () => judgeMsg.phantomGrant(add, g));
};

export const checkPhantomEvent = (
  before: SeamObservation,
  e: Event,
  from: (r: SeamRequest) => boolean,
  attribute: (
    matches: (request: SeamRequest) => boolean,
    unexplained: () => void
  ) => void,
  add: AddBreach
) => {
  if (!Arr.some(before.events, (x) => sameEvent(x, e)))
    attribute(from, () => judgeMsg.phantomEvent(add, e));
};

export const acceptedGoverns = (
  calls: ReadonlyArray<{
    readonly request: SeamRequest;
    readonly attempt: Attempt;
  }>
) =>
  Arr.flatMap(calls, ({ request: r, attempt }) =>
    r._tag === "govern" && attempt.outcome === "accepted" ? [r] : []
  );

export const govFloor = (
  accepted: ReadonlyArray<Extract<SeamRequest, { readonly _tag: "govern" }>>,
  initialEpoch: number
) => Arr.reduce(accepted, initialEpoch, (n, r) => Math.max(n, r.epoch));

export const govChanged = (
  a: SeamObservation["governance"],
  b: SeamObservation["governance"]
): boolean => a.mode !== b.mode || a.proposalId !== b.proposalId;

export const makeCalls = (
  requests: ScenarioRequests["requests"],
  attempts: ReadonlyArray<Attempt>,
  pending: Attempt
) =>
  Arr.map(requests, ({ request }, i) => ({
    request,
    attempt: attempts[i] ?? pending,
    target: `requests[${String(i)}]`,
  }));

export const makeAdd =
  (out: Array<Breach>): AddBreach =>
  (c, t, e, a) => {
    out.push(breach(c, t, e, a));
  };

export const makeUnique =
  (add: AddBreach) =>
  <T>(
    items: ReadonlyArray<T>,
    key: (item: T) => string,
    code: AdversarialSeamViolationCode
  ) =>
    checkUniqueItems(items, key, code, add);

export const isSingleGrant = (grants: ReadonlyArray<Grant>, g: Grant) =>
  Arr.filter(grants, (x) => sameGrant(x, g)).length === 1;

export const isSingleEvent = (events: ReadonlyArray<Event>, e: Event) =>
  Arr.filter(events, (x) => sameEvent(x, e)).length === 1;

export const hasGrant = (checked: SeamObservation, g: Pick<Grant, "client" | "externalId">) =>
  Arr.some(checked.grants, (x) => identity(x) === identity(g));

export const hasEvent = (checked: SeamObservation, e: Pick<Event, "stream" | "nonce">) =>
  Arr.some(checked.events, (x) => slot(x) === slot(e));

export const resumingIndices = (
  requests: ScenarioRequests["requests"],
  attempts: ReadonlyArray<Attempt>,
  mayResume: (r: SeamRequest) => boolean
): ReadonlyArray<number> =>
  Arr.flatMap(requests, ({ request: r }, i) =>
    mayResume(r) && attempts[i]?.phase === "running" ? [i] : []
  );

export const appliedDelivers = (
  scenario: ScenarioRequests,
  node: Node
): ReadonlyArray<Event> => {
  const accepted = Arr.flatMap(scenario.requests, ({ request: r }, i) =>
    r._tag === "deliver" && node.attempts[i]?.outcome === "accepted" ? [r] : []
  );
  return [...node.checked.events, ...accepted];
};

export const poolLookup = (
  pools: ReadonlyArray<{ readonly pool: string; readonly cap: number }>,
  statePools: SeamObservation["pools"],
  pool: string
) => ({
  cap: Arr.findFirst(pools, (p) => p.pool === pool),
  spent: Arr.findFirst(statePools, (p) => p.pool === pool),
});

export const subjectEntries = (
  now: SeamObservation,
  add: AddBreach
): ReadonlyArray<
  readonly [string, number | undefined, number | undefined]
> => {
  const { newest, subjects } = collectSubjectMaps(now, add);
  return Arr.map(
    [...new Set([...newest.keys(), ...subjects.keys()])],
    (subject) => [subject, newest.get(subject), subjects.get(subject)] as const
  );
};

export const forEachGrant = (
  now: SeamObservation,
  before: SeamObservation,
  attribute: (
    matches: (request: SeamRequest) => boolean,
    unexplained: () => void
  ) => void,
  add: AddBreach,
  onSingle: (from: (r: SeamRequest) => boolean, g: Grant) => void
) => {
  for (const g of now.grants) {
    const from = (r: SeamRequest) => r._tag === "spend" && sameGrant(r, g);
    if (isSingleGrant(now.grants, g)) onSingle(from, g);
    checkPhantomGrant(before, g, from, attribute, add);
  }
};

export const forEachEvent = (
  now: SeamObservation,
  before: SeamObservation,
  attribute: (
    matches: (request: SeamRequest) => boolean,
    unexplained: () => void
  ) => void,
  add: AddBreach,
  onSingle: (from: (r: SeamRequest) => boolean, e: Event) => void
) => {
  for (const e of now.events) {
    const from = (r: SeamRequest) => r._tag === "deliver" && sameEvent(r, e);
    if (isSingleEvent(now.events, e)) onSingle(from, e);
    checkPhantomEvent(before, e, from, attribute, add);
  }
};

export const crashAttempts = (
  scenario: ScenarioRequests,
  node: Node,
  onRunning: (a: Attempt, request: SeamRequest, i: number) => Attempt
): ReadonlyArray<Attempt> =>
  Arr.map(node.attempts, (a, i) => {
    const request = scenario.requests[i]?.request;
    if (a.phase !== "running" || request === undefined) return a;
    return onRunning(a, request, i);
  });

export const harnessOps = {
  acceptedGoverns,
  appliedDelivers,
  checkDeliverOutcome,
  checkInitialObservation,
  checkPhantomEvent,
  checkPhantomGrant,
  checkSettledEvents,
  checkUniqueItems,
  collectSubjectMaps,
  crashAttempts,
  deliver,
  expectedPoolsKey,
  forEachEvent,
  forEachGrant,
  freeze,
  govChanged,
  govFloor,
  govern,
  governanceNow,
  grantedForPool,
  hasEvent,
  hasGrant,
  identity,
  isSingleEvent,
  isSingleGrant,
  judgeMsg,
  makeAdd,
  makeCalls,
  makeChangedKeys,
  makeIntern,
  makeUnique,
  memoEffect,
  newestOf,
  nodeQueueKey,
  observationKey,
  pathTo,
  poolLookup,
  resumingIndices,
  sameEvent,
  sameGrant,
  slot,
  spend,
  standardScenarioCommon,
  subjectEntries,
};

