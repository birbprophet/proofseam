import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  type Breach,
  type Node,
  type Ran,
  type Records,
  schemaHelpers,
  sup,
  type World,
} from "./reconciliation-convergence-support.ts";
import {
  RECONCILIATION_CONVERGENCE_SCHEMA_VERSION,
  ReconciliationAckLost,
  type ReconciliationFault,
  ReconciliationFinding,
  type ReconciliationRecord,
  type ReconciliationSeam,
  ReconciliationState,
  type ReconciliationWitnessStep,
  ReconciliationWrite,
} from "./reconciliation-convergence-types.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  kit,
  Sha256Digest as H,
  WellFormedString as NE,
} from "./text.ts";

export * from "./reconciliation-convergence-types.ts";

const { St, A, L, between } = schemaHelpers;
const Pos = sup.Pos;
const MAX_PROBES = sup.MAX_PROBES;
const MAX_CACHE_NODES = sup.MAX_CACHE_NODES;

export const ReconciliationScenario = St({
  schemaVersion: L(RECONCILIATION_CONVERGENCE_SCHEMA_VERSION),
  seamId: NE,
  horizonMs: S.Int.check(S.isGreaterThanOrEqualTo(2)),
  probeStepMs: Pos,
  nowMs: sup.Nat,
  states: A(ReconciliationState).check(S.isMinLength(2), S.isMaxLength(4)),
  maxFlips: between(2, 4),
  maxFaults: between(1, 2),
  maxTicks: between(5, 8),
  maxOpsPerTick: between(1, 64),
  maxStates: between(1, 10_000_000),
}).check(
  S.makeFilter(
    (s) =>
      kit.uniqueBy(s.states, (x) => x.state) || "item states must be unique"
  ),
  S.makeFilter(
    (s) =>
      new Set(Arr.map(s.states, (x) => x.external)).size > 1 ||
      "item states must project to at least two external states"
  ),
  S.makeFilter(
    (s) =>
      s.nowMs >= s.horizonMs - 1 || "nowMs must cover the full active horizon"
  ),
  S.makeFilter(
    (s) =>
      s.horizonMs / s.probeStepMs <= MAX_PROBES ||
      `at most ${String(MAX_PROBES)} probe ages`
  )
);
export type ReconciliationScenario = typeof ReconciliationScenario.Type;

export const decodeReconciliationScenario = decodeStrict(
  ReconciliationScenario
);
export const decodeReconciliationScenarioJson = (raw: string) =>
  Result.flatMap(parseStrictJson(raw), decodeReconciliationScenario);

export const ReconciliationVerdict = St({
  schemaVersion: L(RECONCILIATION_CONVERGENCE_SCHEMA_VERSION),
  seamId: NE,
  accepted: S.Boolean,
  probes: sup.Nat,
  states: sup.Nat,
  faultsInjected: sup.Nat,
  flipsReturned: sup.Nat,
  violations: A(ReconciliationFinding),
  verdictDigest: H,
}).check(
  S.makeFilter(
    (v) =>
      v.accepted === (v.violations.length === 0) ||
      "accepted iff zero violations"
  )
);
export type ReconciliationVerdict = typeof ReconciliationVerdict.Type;

const samePrefix = (
  a: ReadonlyArray<string>,
  b: ReadonlyArray<string>,
  n: number
) => sup.samePrefix(a, b, n);

const statesAt = (records: Records, key: string) => sup.statesAt(records, key);

const cacheKeyOf = (v: S.Json): string => {
  if (v === null) return "null";
  if (typeof v === "string") return sup.jsonString(v);
  if (typeof v === "number") return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v === "boolean") return v ? "true" : "false";
  return sup.cacheKeyComposite(v, cacheKeyOf);
};
const worldOf = (external: Records, cache: S.Json): World => ({
  external,
  cache,
  externalKey: sup.recordsJson(external),
  cacheKey: cacheKeyOf(cache),
});
const sameRan = (a: Ran, b: Ran) =>
  a.ops === b.ops &&
  a.faultDelivered === b.faultDelivered &&
  a.traceKey === b.traceKey &&
  a.world.externalKey === b.world.externalKey &&
  a.world.cacheKey === b.world.cacheKey;
const isModeledAckLost = (
  cause: Cause.Cause<unknown>,
  expected: ReconciliationAckLost | undefined
): boolean =>
  expected !== undefined &&
  cause.reasons.length > 0 &&
  Arr.every(
    cause.reasons,
    (reason) => Cause.isFailReason(reason) && reason.error === expected
  );

const applyWrite = (external: Records, write: ReconciliationWrite): Records => {
  const { key, state } = write;
  const out: Array<ReconciliationRecord> = [];
  for (let i = 0; i < external.length; i += 1) {
    const r = external[i];
    if (r !== undefined && (write._tag === "create" || r.key !== key))
      out.push(r);
  }
  if (state !== null) out.push({ key, state });
  return sup.sortRecords(out);
};

const setJsonField = (
  out: Record<string, S.Json>,
  key: string,
  value: S.Json
): void => {
  if (key === "__proto__") sup.defineProto(out, key, value);
  else out[key] = value;
};
const isPlainObject = (v: unknown): v is Readonly<Record<string, S.Json>> => {
  if (typeof v !== "object" || v === null) return false;
  const proto: unknown = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
};
const cloneJsonTree = (value: unknown): Result.Result<S.Json, string> => {
  const active = new Set<object>();
  let nodes = 0;
  const walk = (v: unknown): Result.Result<S.Json, string> => {
    if (typeof v !== "object" || v === null) return sup.clonePrimitive(v);
    if (active.has(v)) return Result.fail("cyclic cache");
    nodes += 1;
    if (nodes > MAX_CACHE_NODES)
      return Result.fail("cache node budget exceeded");
    if (Arr.isArray(v)) return sup.cloneArray(v, active, walk);
    if (!isPlainObject(v)) return Result.fail("non-plain object");
    return sup.cloneObject(v, active, walk, setJsonField);
  };
  return Result.flatMap(
    Result.try({ try: () => walk(value), catch: () => "unreadable cache" }),
    (cloned) => cloned
  );
};
const copyJsonTree = (v: S.Json): S.Json => sup.copyJsonTree(v, setJsonField);

const decodeWrite = decodeStrict(ReconciliationWrite);
const decodeCache = (value: S.Json) => cloneJsonTree(value);

const runTick = Effect.fnUntraced(function* <E, R>(input: {
  readonly seam: ReconciliationSeam<E, R>;
  readonly scenario: ReconciliationScenario;
  readonly items: Node["items"];
  readonly nowMs: number;
  readonly world: World;
  readonly fault: ReconciliationFault | null;
}): Effect.fn.Return<Result.Result<Ran, Breach>, never, R> {
  const { seam, scenario, items, nowMs, world, fault } = input;
  let { external, cache } = world;
  let ops = 0;
  let isDown = false;
  let deliveredFault: ReconciliationFault | undefined;
  let injectedAckLost: ReconciliationAckLost | undefined;
  let refused: Breach | undefined;
  const trace: Array<string> = [];
  const refuse = (expected: string, actual: string) => {
    refused ??= sup.breach("adapter-failure", "tick", expected, actual);
    isDown = true;
    return Effect.interrupt;
  };
  const port =
    <T>(
      name: string,
      decode: (value: T) => Result.Result<T, unknown>,
      describe: (value: T) => string,
      apply: (value: T) => void
    ) =>
    (value: T): Effect.Effect<void, ReconciliationAckLost> =>
      Effect.suspend(() => {
        if (isDown) return Effect.interrupt;
        ops += 1;
        if (ops > scenario.maxOpsPerTick)
          return refuse(
            `at most ${String(scenario.maxOpsPerTick)} operations`,
            "more operations"
          );
        const decoded = decode(value);
        if (Result.isFailure(decoded))
          return refuse(`a well-formed ${name}`, `a malformed ${name}`);
        trace.push(describe(decoded.success));
        const active = fault?.op === ops ? fault : null;
        const kind = active === null ? null : active.kind;
        if (kind !== "lost-request") apply(decoded.success);
        if (active === null) return Effect.void;
        deliveredFault = active;
        isDown = kind === "crash";
        if (!isDown) {
          injectedAckLost = ReconciliationAckLost.make({ op: ops });
          return Effect.fail(injectedAckLost);
        }
        return Effect.interrupt;
      });
  const exit = yield* Effect.exit(
    Effect.suspend(() =>
      seam.tick({
        cache: copyJsonTree(cache),
        ...sup.buildTickPayload(
          items,
          external,
          nowMs,
          port("write", decodeWrite, sup.describeWrite, (write) => {
            external = applyWrite(external, write);
          }),
          port(
            "cache",
            decodeCache,
            (saved) => `save:${cacheKeyOf(saved)}`,
            (saved) => {
              cache = saved;
            }
          )
        ),
      })
    )
  );
  isDown = true;
  if (refused !== undefined) return Result.fail(refused);
  const exitOk = Exit.isSuccess(exit)
    ? deliveredFault?.kind !== "crash"
    : deliveredFault !== undefined &&
      (deliveredFault.kind === "crash"
        ? Cause.hasInterruptsOnly(exit.cause)
        : isModeledAckLost(exit.cause, injectedAckLost));
  return exitOk
    ? Result.succeed({
        world: worldOf(external, cache),
        ops,
        trace,
        traceKey: Arr.join(trace, "\n"),
        faultDelivered: deliveredFault !== undefined,
      })
    : Result.fail(sup.formatTickFailed());
});

const truthOf = (truth: Pick<Node, "items" | "held" | "returned">) =>
  sup.truthOf(truth, cacheKeyOf);

const nodeKey = (n: Node) =>
  `${n.truthKey}\n${n.world.externalKey}\n${n.world.cacheKey}\n${canonicalJson([n.nowMs, n.flips, n.faults, n.ticks])}\n${n.calm === null ? "" : n.calm.externalKey}\n${n.calm === null ? "" : n.calm.cacheKey}`;

const judge = (input: {
  readonly desired: Records;
  readonly external: Records;
  readonly returned: ReadonlyArray<string>;
  readonly calm: Records | null;
}): ReadonlyArray<Breach> => {
  const { desired, external, returned, calm } = input;
  const breaches: Array<Breach> = [];
  for (const key of sup.collectKeys(desired, external)) {
    const expected = statesAt(desired, key);
    const actual = statesAt(external, key);
    if (expected === actual) continue;
    const unfaulted = returned.includes(key)
      ? "missed-flip"
      : "desired-divergence";
    breaches.push(
      sup.breach(
        calm !== null && statesAt(calm, key) === expected
          ? "lost-ack-divergence"
          : unfaulted,
        key,
        expected,
        actual
      )
    );
  }
  return breaches;
};

const flipsOf = (
  scenario: ReconciliationScenario,
  node: Node
): ReadonlyArray<Node> => {
  if (node.flips >= scenario.maxFlips) return [];
  return sup.forEachFlip(
    scenario.states,
    node,
    (key, next, seen, { held, items, returned }) => ({
      ...node,
      ...truthOf({
        items,
        held,
        returned: seen.includes(next) ? returned : node.returned,
      }),
      flips: node.flips + 1,
      parent: node,
      via: { _tag: "flip" as const, key, state: next },
    })
  );
};

const probeAges = ({
  horizonMs,
  probeStepMs,
}: ReconciliationScenario): ReadonlyArray<number> =>
  Arr.dedupe([
    ...Arr.makeBy(Math.ceil(horizonMs / probeStepMs), (i) => i * probeStepMs),
    horizonMs - 1,
  ]);

const buildVerdict = (
  body: Omit<
    ReconciliationVerdict,
    "schemaVersion" | "accepted" | "verdictDigest"
  >
): ReconciliationVerdict => {
  const verdict = {
    schemaVersion: RECONCILIATION_CONVERGENCE_SCHEMA_VERSION,
    accepted: body.violations.length === 0,
    ...body,
  };
  return {
    ...verdict,
    verdictDigest: digestOf("reconciliation-convergence-verdict/1", [
      S.encodeSync(S.fromJsonString(S.Unknown))(verdict),
    ]),
  };
};

export interface RunReconciliationConvergenceInput<E, R> {
  readonly seam: ReconciliationSeam<E, R>;
  readonly scenario: ReconciliationScenario;
}

export const runReconciliationConvergence = Effect.fnUntraced(function* <
  E = never,
  R = never,
>(
  input: RunReconciliationConvergenceInput<E, R>
): Effect.fn.Return<ReconciliationVerdict, never, R> {
  const { seam } = input;
  const { counts, findings, nowhere, verdict } = sup.makeRunState(buildVerdict);
  const fail = (
    found: Breach,
    at: Pick<ReconciliationFinding, "probeAgeMs" | "initialState" | "witness">
  ) => {
    const known = findings.get(found.code);
    if (known === undefined || at.witness.length < known.witness.length)
      findings.set(found.code, { ...found, ...at });
  };
  const decoded = decodeReconciliationScenario(input.scenario);
  const empty = decodeCache(seam.empty);
  if (Result.isFailure(decoded) || Result.isFailure(empty)) {
    fail(sup.formatInvalidInput(Result.isFailure(decoded)), nowhere);
    return verdict(
      Result.isFailure(decoded) ? "invalid" : decoded.success.seamId
    );
  }
  const scenario = decoded.success;
  const emptyKey = cacheKeyOf(empty.success);
  const desiredCache = new Map<
    string,
    { readonly desired: Records; readonly desiredKey: string }
  >();

  const explore = Effect.fnUntraced(function* (
    probeAgeMs: number,
    initialState: string
  ): Effect.fn.Return<void, never, R> {
    const known = new Map<string, Result.Result<Ran, Breach>>();
    const attemptKey = (
      itemsKey: string,
      nowMs: number,
      world: World,
      fault: ReconciliationFault | null
    ) =>
      Arr.join(
        [
          itemsKey,
          String(nowMs),
          world.externalKey,
          world.cacheKey,
          fault === null ? "" : `${fault.op} ${fault.kind}`,
        ],
        "\n"
      );
    const attemptMiss = Effect.fnUntraced(function* (
      key: string,
      { items, nowMs }: Node,
      world: World,
      fault: ReconciliationFault | null,
      cleanTrace: ReadonlyArray<string> | null = null
    ): Effect.fn.Return<Result.Result<Ran, Breach>, never, R> {
      const args = { seam, scenario, items, nowMs, world, fault };
      const first = yield* runTick(args);
      const again = yield* runTick(args);
      const isStable =
        Result.isSuccess(first) && Result.isSuccess(again)
          ? sameRan(first.success, again.success)
          : Result.isSuccess(first) === Result.isSuccess(again);
      const isDelivered =
        fault === null ||
        !Result.isSuccess(first) ||
        (first.success.faultDelivered &&
          cleanTrace !== null &&
          samePrefix(first.success.trace, cleanTrace, fault.op));
      const ran =
        isStable && isDelivered
          ? first
          : Result.fail(sup.formatNondeterministic());
      known.set(key, ran);
      return ran;
    });

    const { push, queue } = sup.makeQueue(nodeKey);
    const peerAge = Math.max(probeAgeMs, scenario.horizonMs - 1 - probeAgeMs);
    const initWorld = worldOf([], empty.success);
    push(
      sup.makeInitialNode(
        probeAgeMs,
        peerAge,
        scenario.nowMs,
        initialState,
        initWorld,
        truthOf
      )
    );

    const expand = Effect.fnUntraced(function* (
      node: Node
    ): Effect.fn.Return<void, never, R> {
      const report = (found: Breach, via: ReconciliationWitnessStep) => {
        fail(found, {
          probeAgeMs,
          initialState,
          witness: [...sup.pathTo(node), via],
        });
      };
      const { desired, desiredKey: targetKey } = sup.cachedDesiredOf(
        desiredCache,
        scenario.states,
        node.items,
        node.itemsKey
      );
      const { cacheKey } = node.world;
      const sources = [
        { cache: "saved" as const, world: node.world },
        ...(cacheKey === emptyKey
          ? []
          : [sup.emptySource(node.world, empty.success, emptyKey)]),
      ];
      const clean = yield* sup.runSources({
        sources,
        node,
        desired,
        desiredKey: targetKey,
        emptyCache: empty.success,
        emptyKey,
        known,
        attemptKey,
        attemptMiss,
        checkSound: (externalKey, desiredKey) => {
          const isSound = externalKey === desiredKey;
          return isSound;
        },
        judge,
        report,
      });
      const [warm, cold] = clean;
      if (warm !== undefined && cold !== undefined) {
        const [expected, actual] = [
          cold.ran.world.externalKey,
          warm.ran.world.externalKey,
        ];
        if (expected !== actual)
          report(
            sup.breach("cold-start-divergence", "external", expected, actual),
            { _tag: "tick", cache: "saved", fault: null }
          );
      }
      if (clean.length < sources.length || !Arr.every(clean, (c) => c.isSound))
        return;
      if (node.returned.length > 0) counts.flipsReturned += 1;
      const ticks = node.ticks + 1;
      if (ticks < scenario.maxTicks)
        yield* Effect.forEach(
          clean,
          ({ world, cache, ran }) => {
            const advance = (
              next: World,
              fault: ReconciliationFault | null
            ) => {
              push({
                ...node,
                world: next,
                faults: node.faults + (fault === null ? 0 : 1),
                ticks,
                calm: fault === null ? null : ran.world,
                parent: node,
                via: { _tag: "tick", cache, fault },
              });
            };
            advance(ran.world, null);
            const faults =
              node.faults >= scenario.maxFaults ? [] : sup.faultsOf(ran.ops);
            const misses = sup.collectFaultMisses(
              faults,
              node,
              world,
              known,
              attemptKey,
              (w, f) => {
                counts.faultsInjected += 1;
                advance(w, f);
              }
            );
            const run = (item: {
              readonly fault: ReconciliationFault;
              readonly fKey: string;
            }) =>
              sup.runMiss(item, known, (k, f) =>
                attemptMiss(k, node, world, f, ran.trace)
              );
            if (misses.length === 0) return Effect.void;
            return Effect.forEach(
              misses,
              (item) =>
                Effect.map(run(item), (broken) => {
                  const { fault } = item;
                  if (Result.isSuccess(broken)) {
                    counts.faultsInjected += 1;
                    advance(broken.success.world, fault);
                  } else report(broken.failure, { _tag: "tick", cache, fault });
                }),
              { concurrency: 1, discard: true }
            );
          },
          { concurrency: 1, discard: true }
        );
      for (const next of flipsOf(scenario, node)) push(next);
      if (node.nowMs < scenario.nowMs)
        push(sup.makeWaitNode(node, scenario.nowMs));
    });

    let at = 0;
    yield* Effect.whileLoop({
      while: () => at < queue.length && counts.states < scenario.maxStates,
      body: () => {
        const node = queue[at];
        at += 1;
        counts.states += 1;
        return node === undefined ? Effect.void : expand(node);
      },
      step: () => undefined,
    });
    if (at < queue.length)
      fail(sup.formatBudgetExceeded(scenario.maxStates), nowhere);
  });

  const ages = probeAges(scenario);
  counts.probes = ages.length;
  yield* Effect.forEach(
    Arr.cartesian(ages, scenario.states),
    ([age, { state }]) => explore(age, state),
    { concurrency: 1, discard: true }
  );
  return verdict(scenario.seamId);
});
