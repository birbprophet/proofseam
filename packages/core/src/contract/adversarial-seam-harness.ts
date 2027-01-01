import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import { encodeSeamValue } from "./seam-value.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  WellFormedString as NE,
  strict,
} from "./text.ts";

export const ADVERSARIAL_SEAM_SCHEMA_VERSION = "adversarial-seam/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));

export const SeamMode = Lit(["active", "paused", "halted"]);
export type SeamMode = typeof SeamMode.Type;

const Grant = St({ client: NE, externalId: NE, pool: NE, amount: Pos });
type Grant = typeof Grant.Type;
const Event = St({
  eventId: NE,
  stream: NE,
  nonce: Nat,
  subject: NE,
  version: Nat,
});
type Event = typeof Event.Type;

export const SeamRequest = S.TaggedUnion({
  spend: Grant.fields,
  deliver: { ...Event.fields, issuedAtMs: Nat },
  govern: { proposalId: NE, epoch: Pos, mode: SeamMode },
});
export type SeamRequest = typeof SeamRequest.Type;

export const SeamFault = Lit([
  "crash",
  "concurrency",
  "duplicate",
  "replay",
  "reorder",
  "clock-skew",
  "id-collision",
  "stale-epoch",
]);
export type SeamFault = typeof SeamFault.Type;

export const AdversarialSeamScenario = St({
  schemaVersion: L(ADVERSARIAL_SEAM_SCHEMA_VERSION),
  seamId: NE,
  faults: S.NonEmptyArray(SeamFault),
  pools: A(St({ pool: NE, cap: Nat })),
  requests: S.NonEmptyArray(St({ atMs: Nat, request: SeamRequest })).check(
    S.isMaxLength(8)
  ),
  ttlMs: Pos,
  nonceWindow: Pos,
  clockSkewsMs: S.NonEmptyArray(S.Int).check(S.isMaxLength(4)),
  maxCrashes: Nat.check(S.isLessThanOrEqualTo(2)),
  maxStepsPerAttempt: Pos,
  maxStates: Pos.check(S.isLessThanOrEqualTo(1_000_000)),
}).check(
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

export const SeamObservation = St({
  pools: A(St({ pool: NE, spent: Nat })),
  grants: A(Grant),
  events: A(Event),
  subjects: A(St({ subject: NE, version: Nat })),
  governance: St({ epoch: Nat, mode: SeamMode, proposalId: S.NullOr(NE) }),
});
export type SeamObservation = typeof SeamObservation.Type;

const Durable = S.Record(S.String, S.Json);
export type SeamDurable = typeof Durable.Type;

export const SeamOutcome = Lit(["accepted", "duplicate", "refused"]);
export type SeamOutcome = typeof SeamOutcome.Type;

export const SeamStep = S.TaggedUnion({
  advance: { durable: Durable, local: S.Json, transaction: Opt(S.Boolean) },
  wait: {},
  done: { durable: Durable, outcome: SeamOutcome, transaction: Opt(S.Boolean) },
});
export type SeamStep = typeof SeamStep.Type;

export interface SeamStepInput {
  readonly durable: SeamDurable;
  readonly local: S.Json;
  readonly request: SeamRequest;
  readonly nowMs: number;
}

export const SeamSnapshot = St({
  durable: Durable,
  transaction: Opt(S.Boolean),
});
export type SeamSnapshot = typeof SeamSnapshot.Type;

export interface AdversarialSeam<E = never, R = never> {
  readonly initial: SeamDurable;
  readonly step: (input: SeamStepInput) => Effect.Effect<SeamStep, E, R>;
  readonly recover: (
    durable: SeamDurable
  ) => Effect.Effect<ReadonlyArray<SeamSnapshot>, E, R>;
  readonly observe: (
    durable: SeamDurable
  ) => Effect.Effect<SeamObservation, E, R>;
}

export const AdversarialSeamViolationCode = Lit([
  "invalid-input",
  "adapter-failure",
  "nondeterministic-adapter",
  "undeclared-transaction",
  "invalid-observation",
  "recovery-not-idempotent",
  "torn-state",
  "lost-write",
  "phantom-write",
  "phantom-duplicate",
  "double-spend",
  "over-allocation",
  "spend-while-halted",
  "event-replayed",
  "expired-delivery",
  "expired-nonce",
  "stale-event-overwrite",
  "stale-version-accepted",
  "duplicate-acceptance",
  "unrealizable-witness",
  "stale-epoch-accepted",
  "epoch-conflict",
  "epoch-regression",
  "unjustified-refusal",
  "deadlock",
  "step-budget-exceeded",
  "state-budget-exceeded",
  "vacuous-fault",
  "vacuous-request",
]);
export type AdversarialSeamViolationCode =
  typeof AdversarialSeamViolationCode.Type;

export const SeamWitnessStep = St({
  action: Lit(["start", "step", "crash", "crash-before-reply"]),
  attempt: S.NullOr(Nat),
  nowMs: S.NullOr(S.Int),
});
export type SeamWitnessStep = typeof SeamWitnessStep.Type;

export const AdversarialSeamFinding = St({
  code: AdversarialSeamViolationCode,
  target: NE,
  expected: NE,
  actual: NE,
  witness: A(SeamWitnessStep),
});
export type AdversarialSeamFinding = typeof AdversarialSeamFinding.Type;

const Exercised = S.Record(SeamFault, Nat);

export const AdversarialSeamVerdict = St({
  schemaVersion: L(ADVERSARIAL_SEAM_SCHEMA_VERSION),
  seamId: NE,
  accepted: S.Boolean,
  states: Nat,
  transactions: Nat,
  exercised: Exercised,
  violations: A(AdversarialSeamFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type AdversarialSeamVerdict = typeof AdversarialSeamVerdict.Type;

const observationJson = S.encodeSync(SeamObservation);
const observationKey = (o: SeamObservation) =>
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
const identity = cached((g: Pick<Grant, "client" | "externalId">) =>
  canonicalJson([g.client, g.externalId])
);
const slot = cached((e: Pick<Event, "stream" | "nonce">) =>
  canonicalJson([e.stream, e.nonce])
);
const sameGrant = (a: Grant, b: Grant) =>
  identity(a) === identity(b) && a.pool === b.pool && a.amount === b.amount;
const sameEvent = (a: Event, b: Event) =>
  slot(a) === slot(b) &&
  a.eventId === b.eventId &&
  a.subject === b.subject &&
  a.version === b.version;

interface Attempt {
  readonly phase: "pending" | "running" | "done";
  readonly local: S.Json;
  readonly nowMs: number;
  readonly steps: number;
  readonly wrote: boolean;
  readonly lost: ReadonlyArray<Breach> | null;
  readonly epochFloor: number;
  readonly nonceFloor: number;
  readonly versionFloor: number;
  readonly lifts: ReadonlyArray<number> | null;
  readonly mustAccept: boolean;
  readonly outcome: SeamOutcome | null;
}

interface Node {
  readonly durable: SeamDurable;
  readonly attempts: ReadonlyArray<Attempt>;
  readonly crashes: number;
  readonly depth: number;
  readonly checked: SeamObservation;
  readonly parent: Node | null;
  readonly via: SeamWitnessStep | null;
}

interface Move {
  readonly from: Node;
  readonly index: number;
  readonly action: "start" | "step";
  readonly skew: number;
}

interface Breach {
  readonly code: AdversarialSeamViolationCode;
  readonly target: string;
  readonly expected: string;
  readonly actual: string;
}
const breach = (
  code: AdversarialSeamViolationCode,
  target: string,
  expected: string,
  actual: string
): Breach => ({ code, target, expected, actual });

const PENDING: Attempt = {
  phase: "pending",
  local: null,
  nowMs: 0,
  steps: 0,
  wrote: false,
  lost: null,
  epochFloor: 0,
  nonceFloor: -1,
  versionFloor: -1,
  lifts: null,
  mustAccept: false,
  outcome: null,
};

const freeze = <T>(value: T): T => {
  if (typeof value === "object" && value !== null && !Object.isFrozen(value)) {
    Object.freeze(value);
    for (const child of Rec.values({ ...value })) freeze(child);
  }
  return value;
};

const makeIntern = () => {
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

const pathTo = (node: Node): ReadonlyArray<SeamWitnessStep> => {
  const steps: Array<SeamWitnessStep> = [];
  for (let at: Node | null = node; at !== null; at = at.parent)
    if (at.via !== null) steps.push(at.via);
  return Arr.reverse(steps);
};

const inWindow = (
  r: Extract<SeamRequest, { readonly _tag: "deliver" }>,
  nowMs: number,
  ttlMs: number
) => nowMs >= r.issuedAtMs && nowMs < r.issuedAtMs + ttlMs;

const newestOf = (
  events: ReadonlyArray<Pick<Event, "stream" | "nonce">>,
  stream: string
) =>
  Arr.reduce(events, -1, (n, e) =>
    e.stream === stream ? Math.max(n, e.nonce) : n
  );

const deliveryFloors = (
  scenario: AdversarialSeamScenario,
  node: Node,
  request: SeamRequest
): { readonly nonceFloor: number; readonly versionFloor: number } => {
  if (request._tag !== "deliver") return { nonceFloor: -1, versionFloor: -1 };
  const accepted = Arr.flatMap(scenario.requests, ({ request: r }, i) =>
    r._tag === "deliver" && node.attempts[i]?.outcome === "accepted" ? [r] : []
  );
  const applied = [...node.checked.events, ...accepted];
  return {
    nonceFloor: newestOf(applied, request.stream),
    versionFloor: Arr.reduce(applied, -1, (n, e) =>
      e.subject === request.subject && !sameEvent(e, request)
        ? Math.max(n, e.version)
        : n
    ),
  };
};

const mustAccept = (
  scenario: AdversarialSeamScenario,
  state: SeamObservation,
  request: SeamRequest,
  nowMs: number
): boolean => {
  if (request._tag === "govern") return request.epoch > state.governance.epoch;
  if (request._tag === "spend") {
    const cap = Arr.findFirst(scenario.pools, (p) => p.pool === request.pool);
    const spent = Arr.findFirst(state.pools, (p) => p.pool === request.pool);
    return (
      state.governance.mode === "active" &&
      cap._tag === "Some" &&
      spent._tag === "Some" &&
      spent.value.spent + request.amount <= cap.value.cap &&
      !Arr.some(state.grants, (g) => identity(g) === identity(request))
    );
  }
  const newest = newestOf(state.events, request.stream);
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

const governanceNow = (
  scenario: AdversarialSeamScenario,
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

const ineligible = (
  scenario: AdversarialSeamScenario,
  attempt: Attempt,
  request: SeamRequest,
  target: string
): ReadonlyArray<Breach> => {
  const out: Array<Breach> = [];
  if (
    request._tag === "deliver" &&
    !inWindow(request, attempt.nowMs, scenario.ttlMs)
  )
    out.push(
      breach(
        "expired-delivery",
        target,
        `issued at most ${String(scenario.ttlMs)} ms before now`,
        `issued ${String(request.issuedAtMs)}, now ${String(attempt.nowMs)}`
      )
    );
  if (
    request._tag === "deliver" &&
    request.nonce <= attempt.nonceFloor - scenario.nonceWindow
  )
    out.push(
      breach(
        "expired-nonce",
        target,
        `nonce above ${String(attempt.nonceFloor - scenario.nonceWindow)}`,
        `nonce ${String(request.nonce)}`
      )
    );
  if (request._tag === "deliver" && request.version <= attempt.versionFloor)
    out.push(
      breach(
        "stale-version-accepted",
        target,
        `version above ${String(attempt.versionFloor)}`,
        `version ${String(request.version)}`
      )
    );
  if (request._tag === "govern" && request.epoch <= attempt.epochFloor)
    out.push(
      breach(
        "stale-epoch-accepted",
        target,
        `epoch above ${String(attempt.epochFloor)}`,
        `epoch ${String(request.epoch)}`
      )
    );
  return out;
};

const judgeOutcome = (
  scenario: AdversarialSeamScenario,
  attempt: Attempt,
  request: SeamRequest,
  outcome: SeamOutcome,
  target: string
): ReadonlyArray<Breach> => {
  if (outcome === "accepted")
    return ineligible(scenario, attempt, request, target);
  return attempt.mustAccept
    ? [
        breach(
          "unjustified-refusal",
          target,
          "accepted when run alone",
          outcome
        ),
      ]
    : [];
};

const judgeState = (
  scenario: AdversarialSeamScenario,
  attempts: ReadonlyArray<Attempt>,
  before: SeamObservation,
  now: SeamObservation
): ReadonlyArray<Breach> => {
  const out: Array<Breach> = [];
  const add = (
    code: AdversarialSeamViolationCode,
    target: string,
    expected: string,
    actual: string
  ) => out.push(breach(code, target, expected, actual));
  const calls = Arr.map(scenario.requests, ({ request }, i) => ({
    request,
    attempt: attempts[i] ?? PENDING,
    target: `requests[${String(i)}]`,
  }));
  type Call = (typeof calls)[number];
  const isCurrent = (r: SeamRequest) =>
    r._tag === "govern" &&
    r.epoch === now.governance.epoch &&
    r.mode === now.governance.mode &&
    r.proposalId === now.governance.proposalId;
  const tookEffect = ({ request: r, attempt }: Call) =>
    attempt.outcome === "accepted" ||
    (attempt.lost !== null &&
      (isCurrent(r) ||
        (r._tag === "govern" && r.epoch < now.governance.epoch)));
  const halted = ({ attempt: { lifts }, target }: Call) =>
    lifts === null ||
    Arr.some(calls, (c, i) => lifts.includes(i) && tookEffect(c))
      ? []
      : [
          breach(
            "spend-while-halted",
            target,
            "no spend unless a resume took effect",
            "applied"
          ),
        ];
  for (const call of calls)
    if (call.attempt.outcome === "accepted") out.push(...halted(call));
  const attribute = (
    matches: (request: SeamRequest) => boolean,
    unexplained: () => void
  ) => {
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
  const acceptedOnce = (
    matches: (request: SeamRequest) => boolean,
    target: string
  ) => {
    const replies = Arr.filter(
      calls,
      ({ request, attempt }) =>
        attempt.outcome === "accepted" && matches(request)
    ).length;
    if (replies > 1)
      add(
        "duplicate-acceptance",
        target,
        "one accepted reply per applied record",
        `${String(replies)} accepted replies`
      );
  };
  const unique = <T>(
    items: ReadonlyArray<T>,
    key: (item: T) => string,
    code: AdversarialSeamViolationCode
  ) => {
    const seen = new Set<string>();
    for (const item of items) {
      if (seen.has(key(item)))
        add(code, key(item), "one record", "two records");
      seen.add(key(item));
    }
  };

  unique(now.grants, identity, "double-spend");
  unique(now.events, slot, "event-replayed");
  unique(now.events, (e) => e.eventId, "event-replayed");
  for (const g of now.grants) {
    const from = (r: SeamRequest) => r._tag === "spend" && sameGrant(r, g);
    if (Arr.filter(now.grants, (x) => sameGrant(x, g)).length === 1)
      acceptedOnce(from, identity(g));
    if (!Arr.some(before.grants, (x) => sameGrant(x, g)))
      attribute(from, () =>
        add("phantom-write", identity(g), "grant from an applied spend", "none")
      );
  }
  for (const e of now.events) {
    const from = (r: SeamRequest) => r._tag === "deliver" && sameEvent(r, e);
    if (Arr.filter(now.events, (x) => sameEvent(x, e)).length === 1)
      acceptedOnce(from, slot(e));
    if (!Arr.some(before.events, (x) => sameEvent(x, e)))
      attribute(from, () =>
        add("phantom-write", slot(e), "event from an applied delivery", "none")
      );
  }

  const poolNames = Arr.map(now.pools, (p) => p.pool);
  if (
    canonicalJson(kit.sortBy(poolNames, (p) => p)) !==
    canonicalJson(
      kit.sortBy(
        Arr.map(scenario.pools, (p) => p.pool),
        (p) => p
      )
    )
  )
    add(
      "invalid-observation",
      "pools",
      "every declared pool once",
      canonicalJson(poolNames)
    );
  for (const { pool, cap } of scenario.pools) {
    const granted = Arr.reduce(now.grants, 0n, (n, g) =>
      g.pool === pool ? n + BigInt(g.amount) : n
    );
    const spent = Arr.findFirst(now.pools, (p) => p.pool === pool);
    if (spent._tag === "Some" && BigInt(spent.value.spent) !== granted)
      add(
        "torn-state",
        pool,
        `spent equals granted ${String(granted)}`,
        `spent ${String(spent.value.spent)}`
      );
    if (granted > BigInt(cap))
      add(
        "over-allocation",
        pool,
        `at most ${String(cap)}`,
        `granted ${String(granted)}`
      );
  }

  for (const { request: r, attempt, target } of calls) {
    if (attempt.outcome === null || attempt.outcome === "refused") continue;
    const code =
      attempt.outcome === "accepted" ? "lost-write" : "phantom-duplicate";
    if (r._tag === "spend" && !Arr.some(now.grants, (g) => sameGrant(g, r)))
      add(code, target, `grant for ${identity(r)}`, "none");
    if (
      r._tag === "deliver" &&
      !Arr.some(now.events, (e) =>
        attempt.outcome === "accepted" ? sameEvent(e, r) : slot(e) === slot(r)
      )
    )
      add(code, target, `event for ${slot(r)}`, "none");
  }
  for (const g of before.grants)
    if (!Arr.some(now.grants, (x) => sameGrant(x, g)))
      add("lost-write", identity(g), "settled grant kept", "gone");
  for (const e of before.events)
    if (!Arr.some(now.events, (x) => sameEvent(x, e)))
      add("lost-write", slot(e), "settled event kept", "gone");

  const newest = new Map<string, number>();
  for (const e of now.events)
    newest.set(e.subject, Math.max(newest.get(e.subject) ?? 0, e.version));
  const subjects = new Map(
    Arr.map(now.subjects, (s) => [s.subject, s.version] as const)
  );
  if (subjects.size !== now.subjects.length)
    add("invalid-observation", "subjects", "unique subjects", "repeated");
  for (const subject of new Set([...newest.keys(), ...subjects.keys()])) {
    const [want, got] = [newest.get(subject), subjects.get(subject)];
    if (want !== got)
      add(
        want !== undefined && got !== undefined && got < want
          ? "stale-event-overwrite"
          : "torn-state",
        subject,
        `version ${String(want ?? "none")}`,
        `version ${String(got ?? "none")}`
      );
  }

  const accepted = Arr.flatMap(calls, ({ request: r, attempt }) =>
    r._tag === "govern" && attempt.outcome === "accepted" ? [r] : []
  );
  for (const [i, a] of accepted.entries())
    if (Arr.some(accepted.slice(0, i), (b) => a.epoch === b.epoch))
      add(
        "epoch-conflict",
        `epoch ${String(a.epoch)}`,
        "one accepted proposal",
        "two accepted proposals"
      );
  const floor = Arr.reduce(accepted, before.governance.epoch, (n, r) =>
    Math.max(n, r.epoch)
  );
  const { epoch, mode, proposalId } = now.governance;
  const torn = () =>
    add(
      "torn-state",
      "governance",
      "exactly one applied proposal",
      canonicalJson([epoch, mode, proposalId])
    );
  if (epoch < floor)
    add(
      "epoch-regression",
      "governance",
      `epoch at least ${String(floor)}`,
      `epoch ${String(epoch)}`
    );
  else if (epoch === before.governance.epoch) {
    if (
      mode !== before.governance.mode ||
      proposalId !== before.governance.proposalId
    )
      torn();
  } else if (Arr.some(accepted, (r) => r.epoch === epoch)) {
    if (!Arr.some(accepted, isCurrent)) torn();
  } else attribute(isCurrent, torn);
  return out;
};

const decodeStep = S.decodeUnknownResult(SeamStep);
const decodeSnapshots = S.decodeUnknownResult(A(SeamSnapshot));
const decodeObservation = S.decodeUnknownResult(SeamObservation);

const buildVerdict = (input: {
  readonly seamId: string;
  readonly states: number;
  readonly transactions: number;
  readonly exercised: Readonly<Record<SeamFault, number>>;
  readonly violations: ReadonlyArray<AdversarialSeamFinding>;
}): AdversarialSeamVerdict => {
  const body = {
    schemaVersion: ADVERSARIAL_SEAM_SCHEMA_VERSION,
    accepted: input.violations.length === 0,
    ...input,
  };
  return {
    ...body,
    verdictDigest: digestOf("adversarial-seam-verdict/1", [
      canonicalJson({
        ...body,
        exercised: { ...body.exercised },
        violations: Arr.map(body.violations, (v) => ({
          ...v,
          witness: Arr.map(v.witness, (w) => ({ ...w })),
        })),
      }),
    ]),
  };
};

const noneExercised = (): Record<SeamFault, number> => ({
  crash: 0,
  concurrency: 0,
  duplicate: 0,
  replay: 0,
  reorder: 0,
  "clock-skew": 0,
  "id-collision": 0,
  "stale-epoch": 0,
});

export interface RunAdversarialSeamInput<E, R> {
  readonly seam: AdversarialSeam<E, R>;
  readonly scenario: AdversarialSeamScenario;
}

const explore = Effect.fnUntraced(function* <E, R>(
  input: RunAdversarialSeamInput<E, R> & {
    readonly follow?: ReadonlyArray<SeamWitnessStep>;
  }
): Effect.fn.Return<AdversarialSeamVerdict, never, R> {
  const decoded = S.decodeResult(AdversarialSeamScenario)(
    input.scenario,
    strict
  );
  if (Result.isFailure(decoded))
    return buildVerdict({
      seamId: "<input>",
      states: 0,
      transactions: 0,
      exercised: noneExercised(),
      violations: [
        {
          ...breach(
            "invalid-input",
            "scenario",
            "a valid scenario",
            decoded.failure.message
          ),
          witness: [],
        },
      ],
    });
  const scenario = freeze(structuredClone(decoded.success));
  const { seam, follow } = input;
  const exercised = noneExercised();
  const acceptedKinds = new Set<string>();
  const findings = new Map<
    AdversarialSeamViolationCode,
    AdversarialSeamFinding
  >();
  let transactions = 0;
  let breachDepth = Number.POSITIVE_INFINITY;
  let followed = 0;
  const fail = (b: Breach, witness: ReadonlyArray<SeamWitnessStep>) => {
    if (!findings.has(b.code)) findings.set(b.code, { ...b, witness });
    breachDepth = Math.min(breachDepth, witness.length);
  };

  const call = Effect.fnUntraced(function* <T>(
    name: string,
    run: () => Effect.Effect<unknown, E, R>,
    decode: (
      raw: unknown,
      options: typeof strict
    ) => Result.Result<T, { readonly message: string }>
  ): Effect.fn.Return<Result.Result<T, Breach>, never, R> {
    const once = Effect.map(
      Effect.exit(Effect.suspend(run)),
      (exit): Result.Result<T, Breach> => {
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
        return Result.mapBoth(decode(cloned.success, strict), {
          onSuccess: freeze,
          onFailure: (e) =>
            breach(
              name === "observe" ? "invalid-observation" : "adapter-failure",
              name,
              "a well-formed result",
              e.message
            ),
        });
      }
    );
    const first = yield* once;
    if (Result.isFailure(first)) return first;
    const second = yield* once;
    if (Result.isFailure(second)) return second;
    return encodeSeamValue(first.success) === encodeSeamValue(second.success)
      ? first
      : Result.fail(
          breach(
            "nondeterministic-adapter",
            name,
            "the same result for the same input",
            "two different results"
          )
        );
  });
  const idOf = makeIntern();
  const changes = new Map<string, number>();
  const changedKeys = (before: SeamDurable, after: SeamDurable): number => {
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
  const memo = <A, T>(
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
  const byDurable = (durable: SeamDurable) => String(idOf(durable));
  const observe = memo(byDurable, (durable: SeamDurable) =>
    call("observe", () => seam.observe(durable), decodeObservation)
  );
  const recover = memo(byDurable, (durable: SeamDurable) =>
    call("recover", () => seam.recover(durable), decodeSnapshots)
  );
  const takeStep = memo(
    (i: SeamStepInput & { readonly index: number }) =>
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
  );

  const recovered = memo(
    byDurable,
    Effect.fnUntraced(function* (
      durable: SeamDurable
    ): Effect.fn.Return<
      Result.Result<
        { readonly durable: SeamDurable; readonly seen: SeamObservation },
        Breach
      >,
      never,
      R
    > {
      const snapshots = yield* recover(durable);
      if (Result.isFailure(snapshots)) return Result.fail(snapshots.failure);
      const last = snapshots.success.at(-1)?.durable ?? durable;
      const seen = yield* observe(last);
      if (Result.isFailure(seen)) return Result.fail(seen.failure);
      const bulkWrite = (
        start: SeamDurable,
        steps: ReadonlyArray<SeamSnapshot>,
        run: string
      ): ReadonlyArray<Breach> => {
        const at = Arr.findFirstIndex(
          steps,
          (x, i) =>
            x.transaction !== true &&
            changedKeys(steps[i - 1]?.durable ?? start, x.durable) > 1
        );
        return at._tag === "None"
          ? []
          : [
              breach(
                "undeclared-transaction",
                "recover",
                "at most one key written per recovery snapshot",
                `${run} snapshot ${String(at.value)} wrote several`
              ),
            ];
      };
      const bulk = bulkWrite(durable, snapshots.success, "first");
      if (bulk[0] !== undefined) return Result.fail(bulk[0]);
      const problems = yield* Effect.forEach(
        snapshots.success,
        Effect.fnUntraced(function* (partial, i): Effect.fn.Return<
          ReadonlyArray<Breach>,
          never,
          R
        > {
          if (partial.transaction === true) transactions += 1;
          const again = yield* recover(partial.durable);
          if (Result.isFailure(again)) return [again.failure];
          const rerun = bulkWrite(partial.durable, again.success, "resumed");
          if (rerun.length > 0) return rerun;
          const after = yield* observe(
            again.success.at(-1)?.durable ?? partial.durable
          );
          if (Result.isFailure(after)) return [after.failure];
          return observationKey(after.success) === observationKey(seen.success)
            ? []
            : [
                breach(
                  "recovery-not-idempotent",
                  `snapshot ${String(i)}`,
                  observationKey(seen.success),
                  observationKey(after.success)
                ),
              ];
        }),
        { concurrency: 1 }
      );
      const problem = Arr.flatten(problems)[0];
      return problem === undefined
        ? Result.succeed({ durable: last, seen: seen.success })
        : Result.fail(problem);
    })
  );

  const bump = (fault: SeamFault, delta: number) => {
    exercised[fault] += delta;
  };

  const countStart = (node: Node, index: number, skew: number) => {
    const request = scenario.requests[index]?.request;
    if (request === undefined) return;
    const { checked } = node;
    if (skew !== 0) bump("clock-skew", 1);
    if (request._tag === "spend") {
      const rivals = Arr.some(
        scenario.requests,
        ({ request: r }, i) =>
          node.attempts[i]?.phase === "running" &&
          r._tag === "spend" &&
          r.pool === request.pool
      );
      if (rivals) exercised.concurrency += 1;
      if (Arr.some(checked.grants, (g) => identity(g) === identity(request)))
        exercised.duplicate += 1;
      if (
        Arr.some(
          checked.grants,
          (g) =>
            g.externalId === request.externalId && g.client !== request.client
        )
      )
        bump("id-collision", 1);
    }
    if (request._tag === "deliver") {
      if (Arr.some(checked.events, (e) => slot(e) === slot(request)))
        exercised.replay += 1;
      if (
        Arr.some(
          checked.subjects,
          (s) => s.subject === request.subject && s.version > request.version
        )
      )
        exercised.reorder += 1;
    }
    if (
      request._tag === "govern" &&
      request.epoch <= governanceNow(scenario, node).epoch
    )
      bump("stale-epoch", 1);
  };

  const queue: Array<Node> = [];
  const visited = new Set<string>();
  const push = (node: Node) => {
    const key = Arr.join(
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
    if (visited.has(key)) return;
    visited.add(key);
    queue.push(node);
  };
  const settle = Effect.fnUntraced(function* (
    node: Node,
    seen: SeamObservation | undefined
  ): Effect.fn.Return<void, never, R> {
    if (Arr.some(node.attempts, (a) => a.phase === "running")) {
      push(node);
      return;
    }
    const observed =
      seen === undefined ? yield* observe(node.durable) : Result.succeed(seen);
    if (Result.isFailure(observed)) {
      fail(observed.failure, pathTo(node));
      return;
    }
    const breaches = judgeState(
      scenario,
      node.attempts,
      node.checked,
      observed.success
    );
    for (const b of breaches) fail(b, pathTo(node));
    if (breaches.length === 0)
      push({
        ...node,
        attempts: Arr.map(node.attempts, (a) => ({
          ...a,
          lost: null,
          lifts: null,
        })),
        checked: observed.success,
      });
  });
  const crash = Effect.fnUntraced(function* (
    node: Node,
    via: SeamWitnessStep,
    durable: SeamDurable
  ): Effect.fn.Return<void, never, R> {
    exercised.crash += 1;
    followed = node.depth + 1;
    const next: Node = {
      ...node,
      durable,
      crashes: node.crashes + 1,
      depth: node.depth + 1,
      attempts: Arr.map(node.attempts, (a, i) => {
        const request = scenario.requests[i]?.request;
        if (a.phase !== "running" || request === undefined) return a;
        return {
          ...PENDING,
          lifts: a.lifts,
          lost: a.wrote
            ? ineligible(scenario, a, request, `requests[${String(i)}]`)
            : null,
        };
      }),
      parent: node,
      via,
    };
    const result = yield* recovered(durable);
    if (Result.isFailure(result)) fail(result.failure, pathTo(next));
    else
      yield* settle(
        { ...next, durable: result.success.durable },
        result.success.seen
      );
  });

  const started = (node: Node, index: number, skew: number): Node => {
    const entry = scenario.requests[index];
    if (entry === undefined) return node;
    const { request } = entry;
    const nowMs = entry.atMs + skew;
    const alone = !Arr.some(node.attempts, (a) => a.phase === "running");
    const current = governanceNow(scenario, node);
    const mayResume = (r: SeamRequest) =>
      r._tag === "govern" && r.mode === "active" && r.epoch > current.epoch;
    const resuming = Arr.flatMap(scenario.requests, ({ request: r }, i) =>
      mayResume(r) && node.attempts[i]?.phase === "running" ? [i] : []
    );
    return {
      ...node,
      attempts: Arr.map(node.attempts, (a, i): Attempt => {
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

  const advance = Effect.fnUntraced(function* ({
    node,
    from,
    index,
    action,
    allowed,
  }: {
    readonly node: Node;
    readonly from: Node;
    readonly index: number;
    readonly action: "start" | "step";
    readonly allowed: (via: SeamWitnessStep) => boolean;
  }): Effect.fn.Return<boolean, never, R> {
    const attempt = from.attempts[index];
    const request = scenario.requests[index]?.request;
    if (attempt === undefined || request === undefined) return false;
    const via: SeamWitnessStep = {
      action,
      attempt: index,
      nowMs: attempt.nowMs,
    };
    const lost: SeamWitnessStep = { ...via, action: "crash-before-reply" };
    const result = yield* takeStep({
      durable: node.durable,
      local: attempt.local,
      request,
      nowMs: attempt.nowMs,
      index,
    });
    const step = Result.getOrUndefined(result);
    if (step?._tag === "wait") return false;
    if (!allowed(via) && !allowed(lost)) return true;
    if (allowed(via)) followed = node.depth + 1;
    if (Result.isFailure(result) || step === undefined) {
      if (Result.isFailure(result))
        fail(result.failure, [...pathTo(node), via]);
      return true;
    }
    if (step.transaction === true) transactions += 1;
    else if (changedKeys(node.durable, step.durable) > 1) {
      fail(
        breach(
          "undeclared-transaction",
          `requests[${String(index)}]`,
          "at most one key written per step",
          "several keys written without transaction: true"
        ),
        [...pathTo(node), via]
      );
      return true;
    }
    const steps = attempt.steps + 1;
    const wrote = attempt.wrote || idOf(step.durable) !== idOf(node.durable);
    const spinning =
      step._tag === "advance" &&
      idOf(step.durable) === idOf(node.durable) &&
      idOf(step.local) === idOf(attempt.local);
    if (spinning || steps > scenario.maxStepsPerAttempt) {
      fail(
        breach(
          "step-budget-exceeded",
          `requests[${String(index)}]`,
          `progress within ${String(scenario.maxStepsPerAttempt)} steps`,
          spinning ? "a step that changes nothing" : "still running"
        ),
        [...pathTo(node), via]
      );
      return true;
    }
    const replace = (next: Attempt): ReadonlyArray<Attempt> =>
      Arr.map(from.attempts, (a, i) => (i === index ? next : a));
    if (step._tag === "advance") {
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
    }
    if (node.crashes < scenario.maxCrashes && allowed(lost))
      yield* crash(
        {
          ...from,
          attempts: replace({ ...attempt, wrote }),
          parent: node.parent,
          via: node.via,
        },
        lost,
        step.durable
      );
    if (!allowed(via)) return true;
    const next: Node = {
      ...from,
      depth: node.depth + 1,
      durable: step.durable,
      attempts: replace({
        ...PENDING,
        phase: "done",
        lifts: attempt.lifts,
        outcome: step.outcome,
      }),
      parent: node,
      via,
    };
    if (step.outcome === "accepted") acceptedKinds.add(request._tag);
    const breaches = judgeOutcome(
      scenario,
      attempt,
      request,
      step.outcome,
      `requests[${String(index)}]`
    );
    for (const b of breaches) fail(b, [...pathTo(node), via]);
    if (breaches.length === 0) yield* settle(next, undefined);
    return true;
  });

  const initial = Result.try(() => structuredClone(seam.initial));
  const root = Result.isFailure(initial)
    ? initial
    : Result.map(S.decodeResult(Durable)(initial.success), freeze);
  if (Result.isFailure(root))
    fail(breach("adapter-failure", "initial", "a JSON object", "not JSON"), []);
  else {
    const seen = yield* observe(root.success);
    if (Result.isFailure(seen)) fail(seen.failure, []);
    else if (
      seen.success.grants.length > 0 ||
      seen.success.events.length > 0 ||
      seen.success.governance.mode !== "active"
    )
      fail(
        breach(
          "invalid-observation",
          "initial",
          "an active seam without grants or events",
          observationKey(seen.success)
        ),
        []
      );
    else
      yield* settle(
        {
          durable: root.success,
          attempts: Arr.map(scenario.requests, () => PENDING),
          crashes: 0,
          depth: 0,
          checked: seen.success,
          parent: null,
          via: null,
        },
        seen.success
      );
  }

  const expand = Effect.fnUntraced(function* (
    node: Node
  ): Effect.fn.Return<void, never, R> {
    if (node.depth >= breachDepth) return;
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
          ? Arr.map(scenario.clockSkewsMs, (skew): Move => ({
              from: started(node, index, skew),
              index,
              action: "start",
              skew,
            }))
          : [];
      }
    );
    const moved = yield* Effect.forEach(
      moves,
      ({ from, index, action, skew }) =>
        Effect.map(advance({ node, from, index, action, allowed }), (ran) => {
          if (action === "start") countStart(node, index, skew);
          return ran;
        }),
      { concurrency: 1 }
    );
    const via: SeamWitnessStep = {
      action: "crash",
      attempt: null,
      nowMs: null,
    };
    if (
      Arr.some(node.attempts, (a) => a.phase === "running") &&
      node.crashes < scenario.maxCrashes &&
      allowed(via)
    )
      yield* crash(node, via, node.durable);
    if (moves.length > 0 && !Arr.some(moved, (ran) => ran))
      fail(
        breach(
          "deadlock",
          "scenario",
          "some attempt can advance",
          "every unfinished attempt waits"
        ),
        pathTo(node)
      );
  });
  let states = 0;
  yield* Effect.whileLoop({
    while: () => states < Math.min(queue.length, scenario.maxStates),
    body: () => {
      const node = queue[states];
      states += 1;
      return node === undefined ? Effect.void : expand(node);
    },
    step: () => undefined,
  });
  if (states < queue.length)
    fail(
      breach(
        "state-budget-exceeded",
        "scenario",
        `at most ${String(scenario.maxStates)} states`,
        "exploration incomplete"
      ),
      []
    );

  if (
    follow !== undefined &&
    (followed !== follow.length || (follow.length === 0 && findings.size === 0))
  )
    fail(
      breach(
        "unrealizable-witness",
        "witness",
        `${String(follow.length)} realizable steps, at least one`,
        `${String(followed)} followed`
      ),
      []
    );
  if (findings.size === 0 && follow === undefined) {
    for (const fault of scenario.faults)
      if (exercised[fault] === 0)
        fail(
          breach("vacuous-fault", fault, "injected at least once", "never"),
          []
        );
    for (const { request } of scenario.requests)
      if (!acceptedKinds.has(request._tag))
        fail(
          breach("vacuous-request", request._tag, "accepted once", "never"),
          []
        );
  }
  return buildVerdict({
    seamId: scenario.seamId,
    states,
    transactions,
    exercised,
    violations: kit.sortBy([...findings.values()], (f) => f.code),
  });
});

export const runAdversarialSeam = <E = never, R = never>({
  seam,
  scenario,
}: RunAdversarialSeamInput<E, R>): Effect.Effect<
  AdversarialSeamVerdict,
  never,
  R
> => explore({ seam, scenario });

export const replaySeamWitness = <E = never, R = never>({
  seam,
  scenario,
  witness,
}: RunAdversarialSeamInput<E, R> & {
  readonly witness: ReadonlyArray<SeamWitnessStep>;
}): Effect.Effect<ReadonlyArray<AdversarialSeamFinding>, never, R> =>
  Effect.map(
    explore({ seam, scenario, follow: witness }),
    (verdict) => verdict.violations
  );

const spend = (client: string, externalId: string, amount: number) => ({
  atMs: 10_000,
  request: {
    _tag: "spend" as const,
    client,
    externalId,
    pool: "sponsor",
    amount,
  },
});
const deliver = (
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
const govern = (proposalId: string, epoch: number, mode: SeamMode) => ({
  atMs: 10_000,
  request: { _tag: "govern" as const, proposalId, epoch, mode },
});

export const standardAdversarialScenarios = (
  seamId: string
): ReadonlyArray<AdversarialSeamScenario> => {
  const common = {
    schemaVersion: ADVERSARIAL_SEAM_SCHEMA_VERSION,
    seamId,
    pools: [{ pool: "sponsor", cap: 10 }],
    ttlMs: 1_000,
    nonceWindow: 4,
    maxStepsPerAttempt: 12,
    maxStates: 200_000,
  };
  return [
    {
      ...common,
      faults: ["crash", "duplicate"],
      requests: [
        spend("alice", "order-1", 6),
        spend("alice", "order-1", 4),
        deliver(10_000, 1, "order", 1),
        govern("resume-1", 1, "active"),
      ],
      clockSkewsMs: [0],
      maxCrashes: 2,
    },
    {
      ...common,
      faults: ["crash", "concurrency", "duplicate", "id-collision"],
      requests: [
        spend("alice", "order-1", 5),
        spend("alice", "order-1", 5),
        spend("bob", "order-1", 5),
        spend("carol", "order-2", 5),
      ],
      clockSkewsMs: [0],
      maxCrashes: 1,
    },
    {
      ...common,
      faults: ["crash", "replay", "reorder", "clock-skew"],
      requests: [
        deliver(10_000, 3, "order", 1),
        deliver(10_999, 3, "order", 1),
        deliver(10_000, 5, "order", 2),
        deliver(10_000, 2, "invoice", 1),
      ],
      clockSkewsMs: [1, -1],
      maxCrashes: 1,
    },
    {
      ...common,
      faults: ["crash", "clock-skew", "stale-epoch"],
      requests: [
        govern("guardian-halt", 2, "halted"),
        govern("stale-resume", 1, "active"),
        govern("rival-resume", 2, "active"),
        spend("alice", "order-1", 6),
      ],
      clockSkewsMs: [0, -1_000],
      maxCrashes: 1,
    },
    {
      ...common,
      faults: ["crash"],
      requests: [
        deliver(10_000, 5, "order", 1),
        deliver(10_000, 1, "invoice", 1),
        deliver(10_000, 2, "refund", 1),
      ],
      clockSkewsMs: [0],
      maxCrashes: 1,
    },
  ];
};
