import { assert, describe, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { checkTapeRuns } from "../tape-replay.fake.ts";
import * as C from "./reconciliation-convergence-seam.ts";

const HOUR = 3_600_000;
const SMALL: C.ReconciliationScenario = {
  schemaVersion: C.RECONCILIATION_CONVERGENCE_SCHEMA_VERSION,
  seamId: "alerts",
  horizonMs: 3,
  probeStepMs: 1,
  nowMs: 1_000,
  states: [
    { state: "missing", external: "open" },
    { state: "filled", external: null },
  ],
  maxFlips: 2,
  maxFaults: 1,
  maxTicks: 5,
  maxOpsPerTick: 8,
  maxStates: 100_000,
};
const LABELLED: C.ReconciliationScenario = {
  ...SMALL,
  states: [
    { state: "missing", external: "open" },
    { state: "filled", external: "closed" },
  ],
};
const WEEK: C.ReconciliationScenario = {
  ...SMALL,
  horizonMs: 168 * HOUR,
  probeStepMs: 24 * HOUR,
  nowMs: 1_000 * HOUR,
  maxStates: 1_000_000,
};

interface Memory {
  readonly cursor: number;
  readonly known: Readonly<Record<string, string | null>>;
  readonly latched: ReadonlyArray<string>;
  readonly settledAt: Readonly<Record<string, number>>;
}
const isPlainRecord = (v: unknown): v is Readonly<Record<string, unknown>> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);
const readMemory = (v: unknown) => {
  if (!isPlainRecord(v)) throw new Error("invalid memory");
  const { cursor, known, latched, settledAt } = v;
  if (
    typeof cursor !== "number" ||
    !Number.isInteger(cursor) ||
    !isPlainRecord(known) ||
    !Arr.isArray(latched) ||
    !isPlainRecord(settledAt)
  )
    throw new Error("invalid memory");
  const knownOut: Record<string, string | null> = {};
  for (const k in known) {
    if (!Rec.has(known, k)) continue;
    const val = known[k];
    if (val !== null && typeof val !== "string")
      throw new Error("invalid known");
    knownOut[k] = val;
  }
  const latchedOut: Array<string> = [];
  for (const val of latched) {
    if (typeof val !== "string") throw new Error("invalid latched");
    latchedOut.push(val);
  }
  const settledOut: Record<string, number> = {};
  for (const k in settledAt) {
    if (!Rec.has(settledAt, k)) continue;
    const val = settledAt[k];
    if (typeof val !== "number" || !Number.isInteger(val))
      throw new Error("invalid settledAt");
    settledOut[k] = val;
  }
  return {
    cursor,
    known: knownOut,
    latched: latchedOut,
    settledAt: settledOut,
  };
};
const EMPTY: Memory = { cursor: -1, known: {}, latched: [], settledAt: {} };

const COMPLIANT = [
  "mutatesSaved",
  "diffs",
  "rewrites",
  "creates",
  "retries",
  "doublesOnRetry",
  "mutatesInput",
] as const;
const BROKEN = [
  "fails",
  "throws",
  "overspends",
  "malformedWrite",
  "excessWrite",
  "malformedCache",
  "malformedRetry",
  "leaksPort",
  "createsBlind",
  "assumesDone",
  "trustsPending",
  "hidden",
  "zombie",
  "neverRemoves",
  "settledLatch",
  "window",
  "almostHorizon",
  "hole",
  "windowCached",
  "staleCache",
  "cursor",
  "diffsCache",
  "savesFirst",
  "ignoresLostAck",
  "cacheLatch",
  "externalLatch",
  "handledOnce",
] as const;
type Kind = (typeof COMPLIANT)[number] | (typeof BROKEN)[number];

class WorkerDown extends S.TaggedError<
  WorkerDown,
  { readonly brand: unique symbol }
>()("WorkerDown", {}) {}
type Failure = C.ReconciliationAckLost | WorkerDown;

const forgedJson = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is S.Json => true)
);
const forgedWrite = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is C.ReconciliationWrite => true)
);
const forgedScenario = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is C.ReconciliationScenario => true)
);

const worker = (
  kind: Kind,
  scenario: C.ReconciliationScenario,
  skips: (ageMs: number) => boolean = () => false
): C.ReconciliationSeam<Failure> => {
  const remembered = new Set<string>();
  let leaked: C.ReconciliationTickInput["write"] | undefined;
  const goals = new Map<string, string | null>();
  for (const s of scenario.states) goals.set(s.state, s.external);
  const goalOf = (state: string): string | null => goals.get(state) ?? null;
  const isBlind = (ageMs: number, atMs: number, memory: Memory) => {
    if (kind === "window" || kind === "windowCached") return ageMs >= 1;
    if (kind === "almostHorizon") return ageMs >= scenario.horizonMs - 1;
    if (kind === "hole") return ageMs === 1;
    return kind === "cursor" ? atMs <= memory.cursor : skips(ageMs);
  };
  const usesLatch =
    kind === "cacheLatch" || kind === "trustsPending" || kind === "handledOnce";
  const isCacheDriven =
    kind === "diffsCache" ||
    kind === "savesFirst" ||
    kind === "ignoresLostAck" ||
    kind === "createsBlind";
  const isLatching = kind === "cacheLatch" || kind === "trustsPending";
  const tick = Effect.fnUntraced(function* (
    input: C.ReconciliationTickInput
  ): Effect.fn.Return<void, Failure> {
    if (kind === "throws") return yield* Effect.die("worker bug");
    if (kind === "fails") return yield* WorkerDown.make({});
    const memory = readMemory(input.cache);
    const { external, nowMs, save } = input;
    leaked ??= input.write;
    const write = kind === "leaksPort" ? leaked : input.write;
    const put = (request: C.ReconciliationWrite) => {
      if (kind === "retries" || kind === "doublesOnRetry")
        return Effect.catch(write(request), () => write(request));
      if (kind === "ignoresLostAck" || kind === "assumesDone")
        return Effect.catch(write(request), () => Effect.void);
      if (kind === "malformedRetry")
        return Effect.catch(write(request), () =>
          write(forgedWrite({ _tag: "set", key: "" }))
        );
      return write(request);
    };
    const known =
      kind === "assumesDone" || kind === "createsBlind"
        ? { ...memory.known }
        : memory.known;
    const settledAt = memory.settledAt;
    const latched = usesLatch ? new Set(memory.latched) : null;
    const snapshot = (): S.Json => ({
      cursor: nowMs,
      known: { ...known },
      latched: latched === null ? [] : [...latched],
      settledAt: { ...settledAt },
    });
    const plan: Array<C.ReconciliationWrite> = [];
    for (let i = 0; i < input.truth.length; i += 1) {
      const item = input.truth[i];
      if (item === undefined) continue;
      const { key, atMs, state } = item;
      let matchCount = 0;
      let singleState: string | null = null;
      let hasClosed = false;
      for (let j = 0; j < external.length; j += 1) {
        const r = external[j];
        if (r !== undefined && r.key === key) {
          matchCount += 1;
          singleState = r.state;
          if (r.state === "closed") hasClosed = true;
        }
      }
      const goal =
        kind === "staleCache" && key in known
          ? (known[key] ?? null)
          : goalOf(state);
      const isSettled =
        goal === null
          ? matchCount === 0
          : matchCount === 1 && singleState === goal;
      const wasKnown = key in known;
      const isRemembered = (known[key] ?? null) === goal;
      if (isBlind(nowMs - atMs, atMs, memory)) continue;
      if (isLatching && latched !== null && latched.has(key)) continue;
      const visit = `${key} ${state}`;
      if (kind === "handledOnce" && latched !== null && latched.has(visit))
        continue;
      if (kind === "handledOnce" && latched !== null) latched.add(visit);
      if (kind === "settledLatch" && nowMs - (settledAt[key] ?? nowMs) >= 1)
        continue;
      settledAt[key] ??= nowMs;
      if (kind === "cacheLatch" && state === "filled" && latched !== null)
        latched.add(key);
      if (kind === "externalLatch" && hasClosed) continue;
      if (kind === "neverRemoves" && goal === null) continue;
      if (kind === "hidden") {
        if (remembered.has(visit)) continue;
        remembered.add(visit);
      }
      known[key] = goal;
      if (kind === "assumesDone" && wasKnown && memory.known[key] === goal)
        continue;
      if (isCacheDriven ? isRemembered : isSettled && kind !== "rewrites")
        continue;
      const isCreated =
        goal !== null &&
        (kind === "createsBlind"
          ? !wasKnown || memory.known[key] === null
          : (kind === "creates" || kind === "doublesOnRetry") &&
            matchCount === 0);
      plan.push(
        isCreated
          ? { _tag: "create" as const, key, state: goal }
          : { _tag: "set" as const, key, state: goal }
      );
    }
    if (kind === "zombie")
      yield* write({ _tag: "set", key: "zombie", state: "open" });
    if (kind === "malformedWrite")
      yield* write(forgedWrite({ _tag: "set", key: "probe", state: 7 }));
    if (kind === "excessWrite")
      yield* write(
        forgedWrite({ _tag: "set", key: "probe", state: "open", note: "x" })
      );
    if (kind === "malformedCache") yield* save(Number.NaN);
    if (kind === "savesFirst") yield* save(snapshot());
    if (kind === "trustsPending") {
      if (latched !== null) for (const { key } of plan) latched.add(key);
      return yield* Effect.catch(
        Effect.gen(function* () {
          yield* save(snapshot());
          for (const req of plan) yield* put(req);
          latched?.clear();
          yield* save(snapshot());
        }),
        () => {
          latched?.clear();
          return save(snapshot());
        }
      );
    }
    if (kind === "overspends")
      for (let n = 1; n <= 9; n += 1) yield* save(snapshot());
    for (const req of plan) yield* put(req);
    if (kind === "mutatesInput") {
      Reflect.set(input.truth, "length", 0);
      Reflect.set(input.external, "0", { key: "ghost", state: "open" });
    }
    const saved = snapshot();
    if (kind !== "savesFirst") yield* save(saved);
    if (kind === "mutatesSaved") Reflect.set(Object(saved), "known", 3);
  });
  return { empty: { ...EMPTY }, tick };
};

const LOST = "lost-ack-divergence";
const COLD = "cold-start-divergence";
const FLIP = "missed-flip";
const DRIFT = "desired-divergence";
const BAD = "adapter-failure";
const EXPECTED: ReadonlyArray<
  readonly [
    (typeof BROKEN)[number],
    C.ReconciliationScenario,
    ReadonlyArray<C.ReconciliationViolationCode>,
  ]
> = [
  ["fails", SMALL, [BAD]],
  ["throws", SMALL, [BAD]],
  ["overspends", SMALL, [BAD]],
  ["malformedWrite", SMALL, [BAD]],
  ["excessWrite", SMALL, [BAD]],
  ["malformedCache", SMALL, [BAD]],
  ["malformedRetry", SMALL, [BAD]],
  ["leaksPort", SMALL, [BAD, "nondeterministic-adapter"]],
  ["createsBlind", SMALL, [COLD, DRIFT, LOST, FLIP]],
  ["assumesDone", SMALL, [COLD, LOST]],
  ["trustsPending", SMALL, [COLD, LOST]],
  ["hidden", SMALL, [DRIFT, "nondeterministic-adapter"]],
  ["zombie", SMALL, [DRIFT]],
  ["neverRemoves", SMALL, [DRIFT, FLIP]],
  ["settledLatch", SMALL, [COLD, DRIFT, LOST, FLIP]],
  ["window", SMALL, [DRIFT, LOST, FLIP]],
  ["almostHorizon", SMALL, [DRIFT, LOST, FLIP]],
  ["hole", SMALL, [DRIFT, LOST, FLIP]],
  ["windowCached", SMALL, [DRIFT, LOST, FLIP]],
  ["staleCache", SMALL, [COLD, DRIFT, FLIP]],
  ["cursor", SMALL, [COLD, DRIFT, FLIP]],
  ["diffsCache", SMALL, [COLD, DRIFT, LOST, FLIP]],
  ["savesFirst", SMALL, [COLD, DRIFT, LOST, FLIP]],
  ["ignoresLostAck", SMALL, [COLD, DRIFT, LOST, FLIP]],
  ["cacheLatch", SMALL, [COLD, DRIFT, FLIP]],
  ["externalLatch", LABELLED, [DRIFT, FLIP]],
  ["handledOnce", SMALL, [COLD, FLIP]],
];

const FAULT_NEEDED = new Map<Kind, C.ReconciliationFault["kind"]>([
  ["createsBlind", "lost-ack"],
  ["assumesDone", "lost-request"],
  ["trustsPending", "crash"],
]);

const codesOf = (v: C.ReconciliationVerdict) =>
  Arr.map(v.violations, (f) => f.code);
const run = (
  seam: C.ReconciliationSeam<Failure>,
  scenario: C.ReconciliationScenario
) =>
  Effect.map(C.runReconciliationConvergence({ seam, scenario }), (v) => {
    assert.isTrue(S.is(C.ReconciliationVerdict)(v));
    return v;
  });

const show = (world: ReadonlyMap<string, ReadonlyArray<string>>) =>
  JSON.stringify(
    Arr.sort(
      Arr.filter([...world], ([, states]) => states.length > 0),
      Order.mapInput(Order.String, ([key]: readonly [string, unknown]) => key)
    )
  );

const replay = Effect.fnUntraced(function* (
  kind: Kind,
  scenario: C.ReconciliationScenario,
  finding: C.ReconciliationFinding,
  witness: ReadonlyArray<C.ReconciliationWitnessStep>
) {
  const seam = worker(kind, scenario);
  const age = finding.probeAgeMs ?? 0;
  const initial = finding.initialState ?? "";
  const truth = new Map([
    ["probe", { atMs: scenario.nowMs - age, trail: [initial] }],
    [
      "peer",
      {
        atMs: scenario.nowMs - Math.max(age, scenario.horizonMs - 1 - age),
        trail: [initial],
      },
    ],
  ]);
  let world = new Map<string, ReadonlyArray<string>>();
  let memory = seam.empty;
  let clock = scenario.nowMs - age;
  const tickOnce = Effect.fnUntraced(function* (
    before: ReadonlyMap<string, ReadonlyArray<string>>,
    from: S.Json,
    fault: C.ReconciliationFault | null
  ) {
    const next = new Map(before);
    let saved = from;
    let op = 0;
    let dead = false;
    const guarded = (act: () => void) =>
      Effect.suspend(() => {
        op += 1;
        const mode = fault?.op === op ? fault.kind : undefined;
        if (dead) return Effect.interrupt;
        if (mode !== "lost-request") act();
        dead = mode === "crash";
        if (dead) return Effect.interrupt;
        return mode === undefined
          ? Effect.void
          : Effect.fail(C.ReconciliationAckLost.make({ op }));
      });
    yield* Effect.exit(
      seam.tick({
        cache: from,
        nowMs: clock,
        truth: Arr.map([...truth], ([key, { atMs, trail }]) => ({
          key,
          atMs,
          state: trail.at(-1) ?? "",
        })),
        external: Arr.flatMap([...before], ([key, states]) =>
          Arr.map(states, (state) => ({ key, state }))
        ),
        write: (w) =>
          guarded(() => {
            const kept = w._tag === "create" ? (next.get(w.key) ?? []) : [];
            next.set(w.key, w.state === null ? kept : [...kept, w.state]);
          }),
        save: (cache) =>
          guarded(() => {
            saved = cache;
          }),
      })
    );
    return { next, saved };
  });
  let calm: {
    readonly next: ReadonlyMap<string, ReadonlyArray<string>>;
    readonly saved: S.Json;
  } | null = null;
  const differs = (
    a: ReadonlyMap<string, ReadonlyArray<string>>,
    b: ReadonlyMap<string, ReadonlyArray<string>>
  ) =>
    Arr.filter(
      [...truth.keys()],
      (key) =>
        JSON.stringify(a.get(key) ?? []) !== JSON.stringify(b.get(key) ?? [])
    );
  const visit = Effect.fnUntraced(function* (
    step: C.ReconciliationWitnessStep
  ) {
    if (step._tag === "wait") {
      const isLater = step.nowMs > clock;
      clock = step.nowMs;
      return isLater ? [] : ["unrealizable"];
    }
    if (step._tag === "flip") {
      const item = truth.get(step.key);
      const isReal = item !== undefined && item.trail.at(-1) !== step.state;
      item?.trail.push(step.state);
      return isReal ? [] : ["unrealizable"];
    }
    const from = step.cache === "empty" ? seam.empty : memory;
    const clean = yield* tickOnce(world, from, null);
    const cold = yield* tickOnce(world, seam.empty, null);
    const goal = new Map(
      Arr.map([...truth], ([key, { trail }]) => {
        const external = Arr.flatMap(scenario.states, (s) =>
          s.state === trail.at(-1) && s.external !== null ? [s.external] : []
        );
        return [key, external] as const;
      })
    );
    const codes: Array<string> = [];
    if (show(clean.next) !== show(cold.next)) codes.push(COLD);
    if (show(clean.next) !== show(goal)) {
      const twin =
        calm === null
          ? null
          : yield* tickOnce(
              calm.next,
              step.cache === "empty" ? seam.empty : calm.saved,
              null
            );
      const healed = twin === null ? null : differs(twin.next, goal);
      const off = differs(clean.next, goal);
      if (off.length === 0) codes.push(DRIFT);
      for (const key of off) {
        const trail = truth.get(key)?.trail ?? [];
        const unfaulted = new Set(trail).size < trail.length ? FLIP : DRIFT;
        codes.push(healed === null || healed.includes(key) ? unfaulted : LOST);
      }
    }
    calm = step.fault === null ? null : clean;
    const { next, saved } =
      step.fault === null ? clean : yield* tickOnce(world, from, step.fault);
    world = next;
    memory = saved;
    return codes;
  });
  const visits = yield* Effect.forEach(witness, visit, { concurrency: 1 });
  return Arr.flatten(visits.slice(0, -1)).length > 0
    ? []
    : (visits.at(-1) ?? []);
});

const passes = (verdict: { readonly _tag: string }) => {
  assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
};

describe("reconciliation convergence seam", () => {
  it.effect(
    "refuses undelivered faults, diverged fault prefixes, and nondeterministic op order",
    () => {
      const scenario: C.ReconciliationScenario = {
        ...SMALL,
        horizonMs: 2,
        nowMs: 10,
      };
      const goalOf = (state: string) =>
        state === "missing" ? ("open" as const) : null;
      const modes = [
        "undelivered",
        "divergedBeforeFault",
        "divergedAtFault",
        "cleanOpOrder",
      ] as const;
      return Effect.map(
        exhaustive({
          axes: { mode: modes },
          prop: ({ mode }) => {
            const seen = new Map<string, number>();
            const seam: C.ReconciliationSeam<Failure> = {
              empty: { step: 0 },
              tick: Effect.fnUntraced(function* (input) {
                const sig = JSON.stringify([
                  input.truth,
                  input.external,
                  input.cache,
                  input.nowMs,
                ]);
                const call = (seen.get(sig) ?? 0) + 1;
                seen.set(sig, call);
                if (mode === "undelivered" && call > 2) return;
                const writes = Arr.flatMap(input.truth, ({ key, state }) => {
                  const goal = goalOf(state);
                  const now = Arr.flatMap(input.external, (r) =>
                    r.key === key ? [r.state] : []
                  );
                  const ok =
                    goal === null
                      ? now.length === 0
                      : Arr.join(now, ",") === goal;
                  return ok ? [] : [{ _tag: "set" as const, key, state: goal }];
                });
                const saveFirst =
                  (mode === "divergedBeforeFault" && call > 2) ||
                  (mode === "cleanOpOrder" && call === 2);
                const tag = mode === "divergedAtFault" && call > 2 ? 2 : 1;
                if (saveFirst) yield* input.save({ step: tag });
                for (const req of writes) yield* input.write(req);
                if (!saveFirst) yield* input.save({ step: tag });
              }),
            };
            return Effect.map(run(seam, scenario), (v) => {
              assert.isFalse(v.accepted, mode);
              assert.include(codesOf(v), "nondeterministic-adapter", mode);
              if (mode === "undelivered")
                assert.strictEqual(v.faultsInjected, 0, mode);
            });
          },
        }),
        passes
      );
    },
    90_000
  );

  it.effect(
    "breaks shared-reference aliasing and fails closed on cyclic or oversized caches",
    () => {
      const scenario: C.ReconciliationScenario = {
        ...SMALL,
        horizonMs: 2,
        nowMs: 10,
      };
      const goalOf = (state: string) =>
        state === "missing" ? ("open" as const) : null;
      const containers = ["array", "object", "nested"] as const;
      type Container = (typeof containers)[number];
      const makeAliased = (
        container: Container,
        leaf: { readonly flag: number }
      ): S.Json => {
        if (container === "array") return [leaf, leaf];
        if (container === "object") return { left: leaf, right: leaf };
        return { items: [{ node: leaf }, { node: leaf }] };
      };
      const isObj = (
        value: unknown
      ): value is Readonly<Record<string, unknown>> =>
        typeof value === "object" && value !== null && !Arr.isArray(value);
      const extractPair = (
        container: Container,
        cache: S.Json
      ): readonly [unknown, unknown] => {
        if (container === "array" && Arr.isArray(cache))
          return [cache[0], cache[1]];
        if (container === "object" && isObj(cache))
          return [cache.left, cache.right];
        if (isObj(cache) && Arr.isArray(cache.items)) {
          const [first, second] = cache.items;
          if (isObj(first) && isObj(second)) return [first.node, second.node];
        }
        return [undefined, undefined];
      };
      const reconcile = Effect.fnUntraced(function* (
        input: C.ReconciliationTickInput
      ) {
        for (const { key, state } of input.truth) {
          const goal = goalOf(state);
          const now = Arr.flatMap(input.external, (r) =>
            r.key === key ? [r.state] : []
          );
          const ok =
            goal === null ? now.length === 0 : Arr.join(now, ",") === goal;
          if (!ok) yield* input.write({ _tag: "set", key, state: goal });
        }
      });
      const makeBadCache = (
        bad: "cyclic-array" | "cyclic-object" | "oversized-dag" | "date"
      ): S.Json => {
        if (bad === "cyclic-array") {
          const cycle: Array<unknown> = [];
          cycle.push(cycle);
          return forgedJson(cycle);
        }
        if (bad === "cyclic-object") {
          const cycle: Record<string, unknown> = {};
          cycle.self = cycle;
          return forgedJson(cycle);
        }
        if (bad === "oversized-dag") {
          let node: S.Json = { leaf: 0 };
          for (let depth = 0; depth < 14; depth += 1) node = [node, node];
          return node;
        }
        return forgedJson(new Date(0));
      };
      return Effect.gen(function* () {
        passes(
          yield* exhaustive({
            axes: {
              source: ["empty", "save"] as const,
              container: containers,
              requiresAlias: [true, false],
            },
            prop: ({ source, container, requiresAlias }) => {
              const sharedEmpty = { flag: 0 };
              const empty =
                source === "empty"
                  ? makeAliased(container, sharedEmpty)
                  : makeAliased(container, { flag: 0 });
              const seam: C.ReconciliationSeam<Failure> = {
                empty,
                tick: Effect.fnUntraced(function* (input) {
                  const [first, second] = extractPair(container, input.cache);
                  const aliased = first !== undefined && first === second;
                  if (!requiresAlias && isObj(first))
                    assert.strictEqual(first.flag, 0, `${source} ${container}`);
                  if (isObj(first)) Reflect.set(first, "flag", 99);
                  const leakedMutation = isObj(second) && second.flag === 99;
                  const sawLeak = aliased || leakedMutation;
                  if (requiresAlias && !sawLeak) {
                    const nextLeaf = { flag: 0 };
                    yield* input.save(makeAliased(container, nextLeaf));
                    return;
                  }
                  if (!requiresAlias && isObj(first) && !sawLeak) {
                    const prev = extractPair(container, input.cache)[1];
                    assert.isTrue(isObj(prev) && prev.flag === 0);
                  }
                  yield* reconcile(input);
                  const nextLeaf = { flag: 0 };
                  yield* input.save(makeAliased(container, nextLeaf));
                  Reflect.set(nextLeaf, "flag", 77);
                }),
              };
              return Effect.map(run(seam, scenario), (v) => {
                assert.strictEqual(
                  v.accepted,
                  !requiresAlias,
                  `${source} ${container}`
                );
                if (requiresAlias) assert.include(codesOf(v), DRIFT);
              });
            },
          })
        );
        passes(
          yield* exhaustive({
            axes: {
              variant: [
                "aliased-clean-unaliased-fault",
                "unaliased-clean-aliased-fault",
                "aliased-key-order-diverge",
              ] as const,
            },
            prop: ({ variant }) => {
              const seen = new Map<string, number>();
              const seam: C.ReconciliationSeam<Failure> = {
                empty: [
                  { a: 0, b: 0 },
                  { a: 0, b: 0 },
                ],
                tick: Effect.fnUntraced(function* (input) {
                  assert.isTrue(
                    Arr.isArray(input.cache) &&
                      input.cache[0] !== input.cache[1],
                    variant
                  );
                  const sig = JSON.stringify([
                    input.truth,
                    input.external,
                    input.cache,
                    input.nowMs,
                  ]);
                  const call = (seen.get(sig) ?? 0) + 1;
                  seen.set(sig, call);
                  yield* reconcile(input);
                  const ab = { a: 0, b: 0 };
                  const ba = { b: 0, a: 0 };
                  const saved = ((): S.Json => {
                    if (variant === "aliased-clean-unaliased-fault")
                      return call <= 2
                        ? [ab, ab]
                        : [
                            { a: 0, b: 0 },
                            { a: 0, b: 0 },
                          ];
                    if (variant === "unaliased-clean-aliased-fault")
                      return call <= 2
                        ? [
                            { a: 0, b: 0 },
                            { a: 0, b: 0 },
                          ]
                        : [ab, ab];
                    return call <= 2 ? [ab, ab] : [ba, ba];
                  })();
                  yield* input.save(saved);
                }),
              };
              return Effect.map(run(seam, scenario), (v) => {
                if (variant === "aliased-key-order-diverge") {
                  assert.isFalse(v.accepted, variant);
                  assert.include(codesOf(v), "nondeterministic-adapter");
                } else {
                  assert.isTrue(v.accepted, variant);
                }
              });
            },
          })
        );
        passes(
          yield* exhaustive({
            axes: {
              place: ["empty", "save"] as const,
              bad: [
                "cyclic-array",
                "cyclic-object",
                "oversized-dag",
                "date",
              ] as const,
            },
            prop: ({ place, bad }) => {
              const payload = makeBadCache(bad);
              const seam: C.ReconciliationSeam<Failure> = {
                empty: place === "empty" ? payload : { ok: true },
                tick: Effect.fnUntraced(function* (input) {
                  yield* reconcile(input);
                  yield* input.save(place === "save" ? payload : { ok: true });
                }),
              };
              return Effect.map(
                run(seam, { ...scenario, maxStates: 8 }),
                (v) => {
                  assert.isFalse(v.accepted, `${place} ${bad}`);
                  assert.deepStrictEqual(
                    codesOf(v),
                    [place === "empty" ? "invalid-input" : BAD],
                    `${place} ${bad}`
                  );
                }
              );
            },
          })
        );
      });
    },
    90_000
  );

  it.effect(
    "fails closed on unexpected worker failures, defects, and interruptions during faults",
    () => {
      const scenario: C.ReconciliationScenario = {
        ...SMALL,
        horizonMs: 2,
        nowMs: 10,
      };
      const goalOf = (state: string) =>
        state === "missing" ? ("open" as const) : null;
      const modes = [
        "diesOnAckLost",
        "failsOnAckLost",
        "interruptsOnAckLost",
        "forgesAckLost",
        "diesInAckFinalizer",
        "diesOnCrash",
        "swallowsCrash",
        "swallowsMalformed",
        "interruptsClean",
        "interruptsBeforeFault",
      ] as const;
      return Effect.map(
        exhaustive({
          axes: { mode: modes },
          prop: ({ mode }) => {
            const seen = new Map<string, number>();
            const seam: C.ReconciliationSeam<Failure> = {
              empty: { ok: true },
              tick: Effect.fnUntraced(function* (input) {
                if (mode === "interruptsClean") return yield* Effect.interrupt;
                if (mode === "swallowsMalformed") {
                  yield* Effect.catchCauseIf(
                    input.write(
                      forgedWrite({ _tag: "set", key: "probe", state: 7 })
                    ),
                    Cause.hasInterruptsOnly,
                    () => Effect.void
                  );
                  return;
                }
                const sig = JSON.stringify([
                  input.truth,
                  input.external,
                  input.nowMs,
                ]);
                const call = (seen.get(sig) ?? 0) + 1;
                seen.set(sig, call);
                if (
                  mode === "interruptsBeforeFault" &&
                  (call === 7 || call === 8)
                )
                  return yield* Effect.interrupt;
                const act = (
                  req: C.ReconciliationWrite
                ): Effect.Effect<void, Failure> => {
                  const base = input.write(req);
                  if (mode === "diesOnAckLost")
                    return Effect.catch(base, () =>
                      Effect.die("retry handler crashed")
                    );
                  if (mode === "failsOnAckLost")
                    return Effect.flatMap(Effect.result(base), (res) =>
                      Result.isFailure(res)
                        ? Effect.fail(WorkerDown.make({}))
                        : Effect.void
                    );
                  if (mode === "interruptsOnAckLost")
                    return Effect.catch(base, () => Effect.interrupt);
                  if (mode === "forgesAckLost")
                    return Effect.flatMap(Effect.result(base), (res) =>
                      Result.isFailure(res)
                        ? Effect.fail(C.ReconciliationAckLost.make({ op: 99 }))
                        : Effect.void
                    );
                  if (mode === "diesInAckFinalizer")
                    return Effect.onError(base, () =>
                      Effect.die("cleanup crashed")
                    );
                  if (mode === "diesOnCrash")
                    return Effect.onInterrupt(base, () =>
                      Effect.die("interrupt cleanup crashed")
                    );
                  return base;
                };
                const sw = <A, E>(eff: Effect.Effect<A, E>) =>
                  mode === "swallowsCrash"
                    ? Effect.catchCauseIf(
                        eff,
                        Cause.hasInterruptsOnly,
                        () => Effect.void
                      )
                    : eff;
                for (const { key, state } of input.truth) {
                  const goal = goalOf(state);
                  const now = Arr.flatMap(input.external, (r) =>
                    r.key === key ? [r.state] : []
                  );
                  const ok =
                    goal === null
                      ? now.length === 0
                      : Arr.join(now, ",") === goal;
                  if (!ok) yield* sw(act({ _tag: "set", key, state: goal }));
                }
                yield* sw(input.save({ ok: true }));
              }),
            };
            return Effect.map(run(seam, scenario), (v) => {
              assert.isFalse(v.accepted, mode);
              assert.include(codesOf(v), BAD, mode);
            });
          },
        }),
        passes
      );
    },
    90_000
  );

  it.effect(
    "distinguishes worker-observable cache representations without canonical collisions",
    () => {
      const scenario: C.ReconciliationScenario = {
        ...SMALL,
        horizonMs: 2,
        nowMs: 10,
      };
      const goalOf = (state: string) =>
        state === "missing" ? ("open" as const) : null;
      const shapes = [
        "top-ab-to-ba",
        "top-ba-to-ab",
        "nested",
        "array",
        "neg-zero",
        "proto-key",
      ] as const;
      const isJsonObject = (
        value: unknown
      ): value is Readonly<Record<string, S.Json>> =>
        typeof value === "object" && value !== null && !Arr.isArray(value);
      const firstKey = (value: Readonly<Record<string, S.Json>>) =>
        Rec.toEntries(value)[0]?.[0];
      const makeSpec = (shape: (typeof shapes)[number]) => {
        switch (shape) {
          case "top-ab-to-ba":
            return {
              empty: { a: 0, b: 0 } as S.Json,
              saved: { b: 0, a: 0 } as S.Json,
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && firstKey(cache) === "b",
            };
          case "top-ba-to-ab":
            return {
              empty: { b: 0, a: 0 } as S.Json,
              saved: { a: 0, b: 0 } as S.Json,
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && firstKey(cache) === "a",
            };
          case "nested":
            return {
              empty: { box: { a: 0, b: 0 } } as S.Json,
              saved: { box: { b: 0, a: 0 } } as S.Json,
              isTrigger: (cache: S.Json) => {
                if (!isJsonObject(cache)) return false;
                const box = cache.box;
                return isJsonObject(box) && firstKey(box) === "b";
              },
            };
          case "array":
            return {
              empty: [{ a: 0, b: 0 }] as S.Json,
              saved: [{ b: 0, a: 0 }] as S.Json,
              isTrigger: (cache: S.Json) => {
                if (!Arr.isArray(cache)) return false;
                const head = cache[0];
                return isJsonObject(head) && firstKey(head) === "b";
              },
            };
          case "neg-zero":
            return {
              empty: { z: 0 } as S.Json,
              saved: { z: -0 } as S.Json,
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && Object.is(cache.z, -0),
            };
          case "proto-key":
            return {
              empty: S.decodeSync(S.fromJsonString(S.Json))(
                '{"a":0,"__proto__":0}'
              ),
              saved: S.decodeSync(S.fromJsonString(S.Json))(
                '{"__proto__":0,"a":0}'
              ),
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && firstKey(cache) === "__proto__",
            };
        }
      };
      return Effect.map(
        exhaustive({
          axes: { shape: shapes, sensitive: [true, false] },
          prop: ({ shape, sensitive }) => {
            const spec = makeSpec(shape);
            const seam: C.ReconciliationSeam<Failure> = {
              empty: spec.empty,
              tick: Effect.fnUntraced(function* (input) {
                if (sensitive && spec.isTrigger(input.cache)) {
                  yield* input.save(spec.saved);
                  return;
                }
                for (const { key, state } of input.truth) {
                  const goal = goalOf(state);
                  const now = Arr.flatMap(input.external, (r) =>
                    r.key === key ? [r.state] : []
                  );
                  const ok =
                    goal === null
                      ? now.length === 0
                      : Arr.join(now, ",") === goal;
                  if (!ok)
                    yield* input.write({ _tag: "set", key, state: goal });
                }
                yield* input.save(spec.saved);
              }),
            };
            return Effect.map(run(seam, scenario), (v) => {
              assert.strictEqual(v.accepted, !sensitive, shape);
              if (sensitive) {
                assert.include(codesOf(v), COLD, shape);
                assert.include(codesOf(v), DRIFT, shape);
                const cold = Arr.findFirst(
                  v.violations,
                  (f) => f.code === COLD
                );
                assert.isTrue(cold._tag === "Some", shape);
                if (cold._tag === "Some") {
                  const state = new Map([
                    ["peer", cold.value.initialState ?? ""],
                    ["probe", cold.value.initialState ?? ""],
                  ]);
                  for (const step of cold.value.witness)
                    if (step._tag === "flip") state.set(step.key, step.state);
                  const desired = JSON.stringify(
                    Arr.flatMap(["peer", "probe"], (key) =>
                      state.get(key) === "missing" ? [[key, "open"]] : []
                    )
                  );
                  assert.strictEqual(cold.value.expected, desired, shape);
                  assert.notStrictEqual(cold.value.actual, desired, shape);
                }
              } else {
                assert.deepStrictEqual(v.violations, [], shape);
              }
            });
          },
        }),
        passes
      );
    },
    90_000
  );

  it.effect(
    "refuses malformed, vacuous, and unfinished scenarios",
    () => {
      const [missing, filled] = SMALL.states;
      const refused: ReadonlyArray<unknown> = [
        { ...SMALL, extra: 1 },
        { ...SMALL, schemaVersion: "reconciliation-convergence/2" },
        { ...SMALL, states: [missing] },
        { ...SMALL, states: [missing, missing, filled] },
        { ...SMALL, states: [missing, { state: "late", external: "open" }] },
        { ...SMALL, horizonMs: 1, probeStepMs: 1, nowMs: 0 },
        { ...SMALL, horizonMs: 1, probeStepMs: 1 },
        { ...SMALL, nowMs: 1 },
        { ...SMALL, horizonMs: 10_001, nowMs: 20_000 },
        { ...SMALL, probeStepMs: 0 },
        { ...SMALL, maxFlips: 1 },
        { ...SMALL, maxFaults: 0 },
        { ...SMALL, maxTicks: 4 },
      ];
      const minHorizon: C.ReconciliationScenario = {
        ...SMALL,
        horizonMs: 2,
        probeStepMs: 1,
        nowMs: 1,
      };
      return Effect.gen(function* () {
        assert.isTrue(
          Result.isSuccess(
            C.decodeReconciliationScenario({ ...SMALL, nowMs: 2 })
          )
        );
        assert.isTrue(
          Result.isSuccess(C.decodeReconciliationScenario(minHorizon))
        );
        assert.deepStrictEqual(
          C.decodeReconciliationScenarioJson(JSON.stringify(SMALL)),
          Result.succeed(SMALL)
        );
        assert.isTrue(
          Result.isFailure(
            C.decodeReconciliationScenarioJson(
              `{"seamId":"alerts",${Str.slice(1)(JSON.stringify(SMALL))}`
            )
          )
        );
        yield* checkTapeRuns({
          seed: 0x0337_0002,
          runs: refused.length,
          concurrency: 1,
          gen: (_t, i) => refused[i],
          prop: (scenario) =>
            Effect.gen(function* () {
              assert.isTrue(
                Result.isFailure(C.decodeReconciliationScenario(scenario))
              );
              const v = yield* run(
                worker("diffs", SMALL),
                forgedScenario(scenario)
              );
              assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
            }),
        });
        const noCache = yield* run(
          { ...worker("diffs", SMALL), empty: Number.NaN },
          SMALL
        );
        assert.deepStrictEqual(codesOf(noCache), ["invalid-input"]);
        const minOk = yield* run(worker("diffs", minHorizon), minHorizon);
        assert.isTrue(minOk.accepted);
        assert.strictEqual(minOk.probes, 2);
        const minWindow = yield* run(worker("window", minHorizon), minHorizon);
        assert.include(codesOf(minWindow), DRIFT);
        const minWait = yield* run(
          worker("settledLatch", minHorizon),
          minHorizon
        );
        assert.include(codesOf(minWait), DRIFT);
        assert.include(codesOf(minWait), COLD);
        const full = yield* run(worker("diffs", SMALL), SMALL);
        const exact = yield* run(worker("diffs", SMALL), {
          ...SMALL,
          maxStates: full.states,
        });
        assert.isTrue(exact.accepted);
        const cut = yield* run(worker("diffs", SMALL), {
          ...SMALL,
          maxStates: full.states - 1,
        });
        assert.deepStrictEqual(codesOf(cut), ["state-budget-exceeded"]);
        assert.notStrictEqual(cut.verdictDigest, full.verdictDigest);
        assert.isFalse(
          S.is(C.ReconciliationVerdict)({ ...cut, accepted: true })
        );
      });
    },
    90_000
  );

  for (const [index, entry] of EXPECTED.entries()) {
    it.effect(
      `names exactly the laws each broken reconciler violates with a minimal replayable witness for ${entry[0]}`,
      () =>
        checkTapeRuns({
          seed: 0x0337_0001 + index,
          runs: 1,
          concurrency: 1,
          gen: () => entry,
          prop: ([kind, scenario, codes]) =>
            Effect.gen(function* () {
              const v = yield* run(worker(kind, scenario), scenario);
              assert.deepStrictEqual(codesOf(v), [...codes], kind);
              assert.isFalse(v.accepted);
              if (kind === "hidden") return;
              const needed = FAULT_NEEDED.get(kind);
              if (needed !== undefined) {
                const lost = Arr.filter(v.violations, (f) => f.code === LOST);
                assert.deepStrictEqual(
                  Arr.flatMap(lost, ({ witness }) =>
                    Arr.flatMap(witness, (step) =>
                      step._tag === "tick" && step.fault !== null
                        ? [step.fault.kind]
                        : []
                    )
                  ),
                  [needed],
                  kind
                );
              }
              const laws = Arr.filter(v.violations, ({ code }) =>
                [LOST, COLD, FLIP, DRIFT].includes(code)
              );
              yield* Effect.forEach(
                laws,
                Effect.fnUntraced(function* (finding) {
                  const { code, witness } = finding;
                  const label = `${kind} ${code} ${JSON.stringify(witness)}`;
                  const again = yield* replay(kind, scenario, finding, witness);
                  assert.include(again, code, label);
                  yield* Effect.forEach(
                    witness,
                    (_step, cut) =>
                      Effect.map(
                        replay(
                          kind,
                          scenario,
                          finding,
                          Arr.remove(witness, cut)
                        ),
                        (less) => {
                          assert.notInclude(less, code, `${label} cut ${cut}`);
                        }
                      ),
                    { concurrency: 1, discard: true }
                  );
                }),
                { concurrency: 1, discard: true }
              );
            }),
        }),
      90_000
    );
  }

  it.effect(
    "accepts every level-triggered reconciler with faults and returning flips exercised",
    () =>
      Effect.map(
        exhaustive({
          axes: { kind: COMPLIANT, scenario: [SMALL, LABELLED] },
          prop: ({ kind, scenario }) =>
            Effect.map(run(worker(kind, scenario), scenario), (v) => {
              assert.deepStrictEqual(v.violations, [], kind);
              assert.isTrue(v.accepted);
              assert.strictEqual(v.probes, 3);
              assert.isAbove(v.faultsInjected, 0);
              assert.isAbove(v.flipsReturned, 0);
            }),
        }),
        passes
      ),
    90_000
  );

  it.effect(
    "refutes a blind interval at any age and accepts only an empty one",
    () =>
      Effect.map(
        exhaustive({
          axes: { from: [0, 1, 2, 3], width: [1, 2, 0] },
          prop: ({ from, width }) => {
            const scenario = { ...SMALL, horizonMs: 4 };
            const isBlind = (age: number) => age >= from && age < from + width;
            return Effect.map(
              run(worker("diffs", scenario, isBlind), scenario),
              (v) => {
                assert.strictEqual(v.accepted, width === 0);
                assert.strictEqual(codesOf(v).includes(DRIFT), width > 0);
                assert.strictEqual(v.probes, 4);
              }
            );
          },
        }),
        passes
      ),
    90_000
  );

  it.effect(
    "refutes every scan shorter than the full week at every probed age",
    () => {
      const last = WEEK.horizonMs - 1;
      const probed = [...Arr.makeBy(7, (day) => day * 24 * HOUR), last];
      return Effect.map(
        exhaustive({
          axes: {
            scanMs: [
              last,
              167 * HOUR,
              84 * HOUR,
              24 * HOUR,
              6 * HOUR,
              WEEK.horizonMs,
            ],
          },
          prop: ({ scanMs }) => {
            const ages = new Set<number>();
            const seam = worker("diffs", WEEK, (age) => {
              ages.add(age);
              return age >= scanMs;
            });
            return Effect.map(run(seam, WEEK), (v) => {
              const isFull = scanMs === WEEK.horizonMs;
              assert.deepStrictEqual(
                codesOf(v),
                isFull ? [] : [DRIFT, LOST, FLIP]
              );
              assert.strictEqual(v.probes, probed.length);
              assert.deepStrictEqual(
                ages,
                new Set(
                  Arr.flatMap(probed, (age) => {
                    const peer = Math.max(age, last - age);
                    return [0, age, peer - age, peer];
                  })
                )
              );
            });
          },
        }),
        passes
      );
    },
    90_000
  );
});
