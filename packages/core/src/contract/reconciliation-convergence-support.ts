import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  type ReconciliationAckLost,
  ReconciliationFault,
  type ReconciliationFinding,
  type ReconciliationItem,
  type ReconciliationRecord,
  type ReconciliationState,
  type ReconciliationTickInput,
  type ReconciliationViolationCode,
  type ReconciliationWitnessStep,
  type ReconciliationWrite,
} from "./reconciliation-convergence-types.ts";
import { kit } from "./text.ts";

const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));
const MAX_PROBES = 10_000;
const MAX_CACHE_NODES = 10_000;

export type Records = ReadonlyArray<ReconciliationRecord>;
export type Breach = Pick<
  ReconciliationFinding,
  "code" | "target" | "expected" | "actual"
>;

export interface World {
  readonly external: Records;
  readonly cache: S.Json;
  readonly externalKey: string;
  readonly cacheKey: string;
}

export interface Node {
  readonly items: ReadonlyArray<ReconciliationItem>;
  readonly itemsKey: string;
  readonly truthKey: string;
  readonly held: ReadonlyArray<ReadonlyArray<string>>;
  readonly returned: ReadonlyArray<string>;
  readonly world: World;
  readonly nowMs: number;
  readonly flips: number;
  readonly faults: number;
  readonly ticks: number;
  readonly calm: World | null;
  readonly parent: Node | null;
  readonly via: ReconciliationWitnessStep | null;
}

export interface Ran {
  readonly world: World;
  readonly ops: number;
  readonly trace: ReadonlyArray<string>;
  readonly traceKey: string;
  readonly faultDelivered: boolean;
}

interface Clean {
  readonly world: World;
  readonly cache: "saved" | "empty";
  readonly ran: Ran;
  readonly isSound: boolean;
}

export const schemaHelpers = {
  St: S.Struct,
  A: S.Array,
  L: S.Literal,
  between: (low: number, high: number) =>
    S.Int.check(S.isGreaterThanOrEqualTo(low), S.isLessThanOrEqualTo(high)),
};

const isJsonArray = (v: S.Json): v is S.JsonArray => Arr.isArray(v);
const encodeJsonString = S.encodeSync(S.fromJsonString(S.String));
const SAFE_JSON_STRING = /^[ !#-[\]-\u{10ffff}]*$/u;

const jsonString = (value: string): string =>
  value.isWellFormed() && SAFE_JSON_STRING.test(value)
    ? `"${value}"`
    : encodeJsonString(value);

const recordKey = (r: ReconciliationRecord) =>
  `[${jsonString(r.key)},${jsonString(r.state)}]`;

const recordsJson = (records: Records): string => {
  let out = "[";
  for (let i = 0; i < records.length; i += 1) {
    if (i > 0) out += ",";
    const r = records[i];
    if (r !== undefined) out += recordKey(r);
  }
  return `${out}]`;
};

const sortRecords = (
  records: ReadonlyArray<ReconciliationRecord>
): Records => {
  if (records.length <= 1) return records;
  const keyed = Arr.map(records, (r) => ({ r, k: recordKey(r) }));
  keyed.sort((a, b) => {
    if (a.k < b.k) return -1;
    if (a.k > b.k) return 1;
    return 0;
  });
  return Arr.map(keyed, (x) => x.r);
};

const pathTo = (node: Node): ReadonlyArray<ReconciliationWitnessStep> => {
  const steps: Array<ReconciliationWitnessStep> = [];
  for (let at: Node | null = node; at !== null; at = at.parent)
    if (at.via !== null) steps.push(at.via);
  return Arr.reverse(steps);
};

const FAULTS_CACHE = new Map<number, ReadonlyArray<ReconciliationFault>>();

const faultsOf = (ops: number): ReadonlyArray<ReconciliationFault> => {
  if (ops === 0) return [];
  const cached = FAULTS_CACHE.get(ops);
  if (cached !== undefined) return cached;
  const out: Array<ReconciliationFault> = [];
  for (let op = 1; op <= ops; op += 1) {
    for (const kind of ReconciliationFault.fields.kind.literals)
      out.push({ op, kind });
  }
  FAULTS_CACHE.set(ops, out);
  return out;
};

export const sup = {
  breach: (
    code: ReconciliationViolationCode,
    target: string,
    expected: string,
    actual: string
  ): Breach => ({ code, target, expected, actual }),
  samePrefix: (
    actual: ReadonlyArray<string>,
    expected: ReadonlyArray<string>,
    length: number
  ): boolean =>
    actual.length >= length &&
    expected.length >= length &&
    Arr.every(Arr.take(expected, length), (op, i) => actual[i] === op),
  statesAt: (records: Records, key: string): string => {
    let out = "[";
    let first = true;
    for (let i = 0; i < records.length; i += 1) {
      const r = records[i];
      if (r !== undefined && r.key === key) {
        if (!first) out += ",";
        first = false;
        out += jsonString(r.state);
      }
    }
    return `${out}]`;
  },
  defineProto: (
    out: Record<string, S.Json>,
    key: string,
    value: S.Json
  ): void => {
    Object.defineProperty(out, key, {
      value,
      writable: true,
      enumerable: true,
      configurable: true,
    });
  },
  copyJsonTree: (
    v: S.Json,
    setJsonField: (
      out: Record<string, S.Json>,
      key: string,
      value: S.Json
    ) => void
  ): S.Json => {
    const copy = (node: S.Json): S.Json => {
      if (node === null || typeof node !== "object") return node;
      if (isJsonArray(node)) {
        const out: Array<S.Json> = [];
        for (let i = 0; i < node.length; i += 1) {
          const item = node[i];
          if (item !== undefined) out.push(copy(item));
        }
        return out;
      }
      const out: Record<string, S.Json> = {};
      for (const [k, item] of Rec.toEntries(node))
        setJsonField(out, k, copy(item));
      return out;
    };
    return copy(v);
  },
  clonePrimitive: (v: unknown): Result.Result<S.Json, string> => {
    if (v === null || typeof v === "boolean" || typeof v === "string")
      return Result.succeed(v);
    if (typeof v === "number")
      return Number.isFinite(v)
        ? Result.succeed(v)
        : Result.fail("non-finite number");
    return Result.fail("non-json value");
  },
  cloneArray: (
    v: ReadonlyArray<unknown>,
    active: Set<object>,
    walk: (item: unknown) => Result.Result<S.Json, string>
  ): Result.Result<S.Json, string> => {
    active.add(v);
    const out: Array<S.Json> = [];
    for (let i = 0; i < v.length; i += 1) {
      const item = walk(v[i]);
      if (Result.isFailure(item)) {
        active.delete(v);
        return item;
      }
      out.push(item.success);
    }
    active.delete(v);
    return Result.succeed(out);
  },
  cloneObject: (
    v: Readonly<Record<string, unknown>>,
    active: Set<object>,
    walk: (item: unknown) => Result.Result<S.Json, string>,
    setJsonField: (
      out: Record<string, S.Json>,
      key: string,
      value: S.Json
    ) => void
  ): Result.Result<S.Json, string> => {
    active.add(v);
    const out: Record<string, S.Json> = {};
    for (const k in v) {
      if (!Rec.has(v, k)) continue;
      const child = walk(v[k]);
      if (Result.isFailure(child)) {
        active.delete(v);
        return child;
      }
      setJsonField(out, k, child.success);
    }
    active.delete(v);
    return Result.succeed(out);
  },
  truthOf: (
    truth: Pick<Node, "items" | "held" | "returned">,
    cacheKeyOf: (v: S.Json) => string
  ): Pick<Node, "items" | "held" | "returned" | "itemsKey" | "truthKey"> => {
    const itemsKey = `[${Arr.join(
      Arr.map(truth.items, (i) => jsonString(i.state)),
      ","
    )}]`;
    return {
      ...truth,
      itemsKey,
      truthKey: cacheKeyOf([itemsKey, truth.held, truth.returned]),
    };
  },
  desiredOf: (
    states: ReadonlyArray<ReconciliationState>,
    items: ReadonlyArray<ReconciliationItem>
  ): Records => {
    const out: Array<ReconciliationRecord> = [];
    for (let i = 0; i < items.length; i += 1) {
      const item = items[i];
      if (item === undefined) continue;
      for (let j = 0; j < states.length; j += 1) {
        const s = states[j];
        if (s !== undefined && s.state === item.state) {
          if (s.external !== null)
            out.push({ key: item.key, state: s.external });
          break;
        }
      }
    }
    return out;
  },
  collectKeys: (desired: Records, external: Records): ReadonlySet<string> => {
    const keys = new Set<string>();
    for (let i = 0; i < desired.length; i += 1) {
      const r = desired[i];
      if (r !== undefined) keys.add(r.key);
    }
    for (let i = 0; i < external.length; i += 1) {
      const r = external[i];
      if (r !== undefined) keys.add(r.key);
    }
    return keys;
  },
  cachedDesiredOf: (
    desiredCache: Map<
      string,
      { readonly desired: Records; readonly desiredKey: string }
    >,
    states: ReadonlyArray<ReconciliationState>,
    items: ReadonlyArray<ReconciliationItem>,
    itemsKey: string
  ) => {
    let cached = desiredCache.get(itemsKey);
    if (cached === undefined) {
      const d = sortRecords(sup.desiredOf(states, items));
      cached = { desired: d, desiredKey: recordsJson(d) };
      desiredCache.set(itemsKey, cached);
    }
    return cached;
  },
  collectFaultMisses: (
    faults: ReadonlyArray<ReconciliationFault>,
    node: Node,
    world: World,
    known: ReadonlyMap<string, Result.Result<Ran, Breach>>,
    attemptKey: (
      itemsKey: string,
      nowMs: number,
      world: World,
      fault: ReconciliationFault | null
    ) => string,
    onHit: (world: World, fault: ReconciliationFault) => void
  ) => {
    const misses: Array<{
      readonly fault: ReconciliationFault;
      readonly fKey: string;
    }> = [];
    for (const fault of faults) {
      const fKey = attemptKey(node.itemsKey, node.nowMs, world, fault);
      const hit = known.get(fKey);
      if (hit === undefined || Result.isFailure(hit))
        misses.push({ fault, fKey });
      else onHit(hit.success.world, fault);
    }
    return misses;
  },
  cacheKeyComposite: (
    v: S.JsonArray | { readonly [key: string]: S.Json },
    cacheKeyOf: (item: S.Json) => string
  ): string => {
    if (isJsonArray(v)) {
      let out = "[";
      for (let i = 0; i < v.length; i += 1) {
        if (i > 0) out += ",";
        const item = v[i];
        out += item === undefined ? "null" : cacheKeyOf(item);
      }
      return `${out}]`;
    }
    let out = "{";
    let first = true;
    for (const [k, item] of Rec.toEntries(v)) {
      if (!first) out += ",";
      first = false;
      out += `${jsonString(k)}:${cacheKeyOf(item)}`;
    }
    return `${out}}`;
  },
  buildTickPayload: (
    items: Node["items"],
    external: Records,
    nowMs: number,
    writePort: (
      write: ReconciliationWrite
    ) => Effect.Effect<void, ReconciliationAckLost>,
    savePort: (cache: S.Json) => Effect.Effect<void, ReconciliationAckLost>
  ): Omit<ReconciliationTickInput, "cache"> => ({
    truth: Arr.map(items, (entry) => ({
      key: entry.key,
      atMs: entry.atMs,
      state: entry.state,
    })),
    external: Arr.map(external, (record) => ({
      key: record.key,
      state: record.state,
    })),
    nowMs,
    write: writePort,
    save: savePort,
  }),
  describeWrite: (write: ReconciliationWrite): string =>
    `write:${write._tag}:${jsonString(write.key)}:${write.state === null ? "null" : jsonString(write.state)}`,
  nextFlipParts: (
    node: Node,
    at: number,
    current: ReconciliationItem,
    seen: ReadonlyArray<string>,
    next: string
  ) => {
    const items = node.items.slice();
    items[at] = { ...current, state: next };
    const held = node.held.slice();
    held[at] = seen.includes(next) ? seen : [...seen, next];
    let returned = node.returned;
    if (seen.includes(next) && !node.returned.includes(current.key))
      returned = [...node.returned, current.key];
    return { items, held, returned };
  },
  resolveCalmExternal: Effect.fnUntraced(function* <R>(
    node: Node,
    cache: "saved" | "empty",
    emptyCache: S.Json,
    emptyKey: string,
    known: ReadonlyMap<string, Result.Result<Ran, Breach>>,
    attemptKey: (
      itemsKey: string,
      nowMs: number,
      world: World,
      fault: ReconciliationFault | null
    ) => string,
    attemptMiss: (
      key: string,
      node: Node,
      world: World,
      fault: ReconciliationFault | null
    ) => Effect.Effect<Result.Result<Ran, Breach>, never, R>
  ): Effect.fn.Return<Records | null, never, R> {
    if (node.calm === null) return null;
    const calmWorld =
      cache === "saved"
        ? node.calm
        : { ...node.calm, cache: emptyCache, cacheKey: emptyKey };
    const tKey = attemptKey(node.itemsKey, node.nowMs, calmWorld, null);
    const twin =
      known.get(tKey) ?? (yield* attemptMiss(tKey, node, calmWorld, null));
    return Result.isSuccess(twin) ? twin.success.world.external : null;
  }),
  formatInvalidInput: (decodedFailed: boolean): Breach => ({
    code: "invalid-input",
    target: decodedFailed ? "scenario" : "empty",
    expected: "well-formed input",
    actual: "malformed input",
  }),
  formatBudgetExceeded: (maxStates: number): Breach => ({
    code: "state-budget-exceeded",
    target: "scenario",
    expected: `at most ${String(maxStates)} states`,
    actual: "exploration incomplete",
  }),
  formatNondeterministic: (): Breach => ({
    code: "nondeterministic-adapter",
    target: "tick",
    expected: "equal effects from equal inputs",
    actual: "different effects",
  }),
  formatTickFailed: (): Breach => ({
    code: "adapter-failure",
    target: "tick",
    expected: "a completed tick",
    actual: "a failed tick",
  }),
  makeInitialNode: (
    probeAgeMs: number,
    peerAgeMs: number,
    nowMs: number,
    initialState: string,
    world: World,
    truthOf: (
      truth: Pick<Node, "items" | "held" | "returned">
    ) => Pick<Node, "items" | "held" | "returned" | "itemsKey" | "truthKey">
  ): Node => ({
    ...truthOf({
      items: [
        { key: "probe", atMs: nowMs - probeAgeMs, state: initialState },
        { key: "peer", atMs: nowMs - peerAgeMs, state: initialState },
      ],
      held: [[initialState], [initialState]],
      returned: [],
    }),
    world,
    nowMs: nowMs - probeAgeMs,
    flips: 0,
    faults: 0,
    ticks: 0,
    calm: null,
    parent: null,
    via: null,
  }),
  makeWaitNode: (node: Node, nowMs: number): Node => ({
    ...node,
    nowMs,
    parent: node,
    via: { _tag: "wait", nowMs },
  }),
  makeQueue: (nodeKey: (n: Node) => string) => {
    const queue: Array<Node> = [];
    const visited = new Set<string>();
    const push = (node: Node) => {
      const key = nodeKey(node);
      if (visited.has(key)) return;
      visited.add(key);
      queue.push(node);
    };
    return { queue, push };
  },
  makeRunState: <V>(
    buildVerdict: (body: {
      readonly seamId: string;
      readonly probes: number;
      readonly states: number;
      readonly faultsInjected: number;
      readonly flipsReturned: number;
      readonly violations: ReadonlyArray<ReconciliationFinding>;
    }) => V
  ) => {
    const findings = new Map<
      ReconciliationViolationCode,
      ReconciliationFinding
    >();
    const nowhere = { probeAgeMs: null, initialState: null, witness: [] };
    const counts = {
      probes: 0,
      states: 0,
      faultsInjected: 0,
      flipsReturned: 0,
    };
    const verdict = (seamId: string) =>
      buildVerdict({
        seamId,
        ...counts,
        violations: kit.sortBy([...findings.values()], (f) => f.code),
      });
    return { findings, nowhere, counts, verdict };
  },
  runSources: Effect.fnUntraced(function* <R>(input: {
    readonly sources: ReadonlyArray<{
      readonly cache: "saved" | "empty";
      readonly world: World;
    }>;
    readonly node: Node;
    readonly desired: Records;
    readonly desiredKey: string;
    readonly emptyCache: S.Json;
    readonly emptyKey: string;
    readonly known: ReadonlyMap<string, Result.Result<Ran, Breach>>;
    readonly attemptKey: (
      itemsKey: string,
      nowMs: number,
      world: World,
      fault: ReconciliationFault | null
    ) => string;
    readonly attemptMiss: (
      key: string,
      node: Node,
      world: World,
      fault: ReconciliationFault | null
    ) => Effect.Effect<Result.Result<Ran, Breach>, never, R>;
    readonly checkSound: (externalKey: string, desiredKey: string) => boolean;
    readonly judge: (j: {
      readonly desired: Records;
      readonly external: Records;
      readonly returned: ReadonlyArray<string>;
      readonly calm: Records | null;
    }) => ReadonlyArray<Breach>;
    readonly report: (found: Breach, via: ReconciliationWitnessStep) => void;
  }): Effect.fn.Return<ReadonlyArray<Clean>, never, R> {
    const results = yield* Effect.forEach(
      input.sources,
      Effect.fnUntraced(function* ({
        cache,
        world,
      }): Effect.fn.Return<ReadonlyArray<Clean>, never, R> {
        const via = { _tag: "tick" as const, cache, fault: null };
        const aKey = input.attemptKey(
          input.node.itemsKey,
          input.node.nowMs,
          world,
          null
        );
        const ran =
          input.known.get(aKey) ??
          (yield* input.attemptMiss(aKey, input.node, world, null));
        if (Result.isFailure(ran)) {
          input.report(ran.failure, via);
          return [];
        }
        const { external, externalKey } = ran.success.world;
        const isSound = input.checkSound(externalKey, input.desiredKey);
        if (!isSound) {
          const calm = yield* sup.resolveCalmExternal(
            input.node,
            cache,
            input.emptyCache,
            input.emptyKey,
            input.known,
            input.attemptKey,
            input.attemptMiss
          );
          for (const found of input.judge({
            desired: input.desired,
            external,
            returned: input.node.returned,
            calm,
          }))
            input.report(found, via);
        }
        return [{ world, cache, ran: ran.success, isSound }];
      }),
      { concurrency: 1 }
    );
    return Arr.flatten(results);
  }),
  forEachFlip: (
    states: ReadonlyArray<ReconciliationState>,
    node: Node,
    onFlip: (
      key: string,
      next: string,
      seen: ReadonlyArray<string>,
      parts: {
        readonly items: ReadonlyArray<ReconciliationItem>;
        readonly held: ReadonlyArray<ReadonlyArray<string>>;
        readonly returned: ReadonlyArray<string>;
      }
    ) => Node
  ): ReadonlyArray<Node> => {
    const out: Array<Node> = [];
    for (let at = 0; at < node.items.length; at += 1) {
      const current = node.items[at];
      if (current === undefined) continue;
      const { key, state } = current;
      const seen = node.held[at] ?? [];
      for (let s = 0; s < states.length; s += 1) {
        const nextState = states[s];
        if (nextState === undefined || nextState.state === state) continue;
        const next = nextState.state;
        const parts = sup.nextFlipParts(node, at, current, seen, next);
        out.push(onFlip(key, next, seen, parts));
      }
    }
    return out;
  },
  emptySource: (world: World, cache: S.Json, cacheKey: string) => ({
    cache: "empty" as const,
    world: { ...world, cache, cacheKey },
  }),
  runMiss: <R>(
    item: { readonly fault: ReconciliationFault; readonly fKey: string },
    known: ReadonlyMap<string, Result.Result<Ran, Breach>>,
    attemptMiss: (
      key: string,
      fault: ReconciliationFault
    ) => Effect.Effect<Result.Result<Ran, Breach>, never, R>
  ): Effect.Effect<Result.Result<Ran, Breach>, never, R> => {
    const hit = known.get(item.fKey);
    return hit !== undefined
      ? Effect.succeed(hit)
      : attemptMiss(item.fKey, item.fault);
  },
  faultsOf,
  jsonString,
  pathTo,
  recordsJson,
  sortRecords,
  Nat,
  Pos,
  MAX_PROBES,
  MAX_CACHE_NODES,
};
