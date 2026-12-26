import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  kit,
  Sha256Digest as H,
  WellFormedString as NE,
} from "./text.ts";

export const RECONCILIATION_CONVERGENCE_SCHEMA_VERSION =
  "reconciliation-convergence/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit } = S;
const between = (low: number, high: number) =>
  S.Int.check(S.isGreaterThanOrEqualTo(low), S.isLessThanOrEqualTo(high));
const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));
const MAX_PROBES = 10_000;
const MAX_CACHE_NODES = 10_000;

export const ReconciliationState = St({
  state: NE,
  external: S.NullOr(NE),
});
export type ReconciliationState = typeof ReconciliationState.Type;

export const ReconciliationScenario = St({
  schemaVersion: L(RECONCILIATION_CONVERGENCE_SCHEMA_VERSION),
  seamId: NE,
  horizonMs: S.Int.check(S.isGreaterThanOrEqualTo(2)),
  probeStepMs: Pos,
  nowMs: Nat,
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

export const ReconciliationItem = St({ key: NE, atMs: Nat, state: NE });
export type ReconciliationItem = typeof ReconciliationItem.Type;

export const ReconciliationRecord = St({ key: NE, state: NE });
export type ReconciliationRecord = typeof ReconciliationRecord.Type;

export const ReconciliationWrite = S.TaggedUnion({
  create: { key: NE, state: NE },
  set: { key: NE, state: S.NullOr(NE) },
});
export type ReconciliationWrite = typeof ReconciliationWrite.Type;

export class ReconciliationAckLost extends S.TaggedError<
  ReconciliationAckLost,
  { readonly brand: unique symbol }
>()("ReconciliationAckLost", { op: Pos }) {}

export interface ReconciliationTickInput {
  readonly cache: S.Json;
  readonly truth: ReadonlyArray<ReconciliationItem>;
  readonly external: ReadonlyArray<ReconciliationRecord>;
  readonly nowMs: number;
  readonly write: (
    write: ReconciliationWrite
  ) => Effect.Effect<void, ReconciliationAckLost>;
  readonly save: (cache: S.Json) => Effect.Effect<void, ReconciliationAckLost>;
}

export interface ReconciliationSeam<E = never, R = never> {
  readonly empty: S.Json;
  readonly tick: (input: ReconciliationTickInput) => Effect.Effect<void, E, R>;
}

export const ReconciliationFault = St({
  op: Pos,
  kind: Lit(["lost-ack", "lost-request", "crash"]),
});
export type ReconciliationFault = typeof ReconciliationFault.Type;

export const ReconciliationWitnessStep = S.TaggedUnion({
  flip: { key: NE, state: NE },
  wait: { nowMs: Nat },
  tick: {
    cache: Lit(["saved", "empty"]),
    fault: S.NullOr(ReconciliationFault),
  },
});
export type ReconciliationWitnessStep = typeof ReconciliationWitnessStep.Type;

export const ReconciliationViolationCode = Lit([
  "invalid-input",
  "adapter-failure",
  "nondeterministic-adapter",
  "desired-divergence",
  "cold-start-divergence",
  "lost-ack-divergence",
  "missed-flip",
  "state-budget-exceeded",
]);
export type ReconciliationViolationCode =
  typeof ReconciliationViolationCode.Type;

export const ReconciliationFinding = St({
  code: ReconciliationViolationCode,
  target: NE,
  expected: NE,
  actual: NE,
  probeAgeMs: S.NullOr(Nat),
  initialState: S.NullOr(NE),
  witness: A(ReconciliationWitnessStep),
});
export type ReconciliationFinding = typeof ReconciliationFinding.Type;

export const ReconciliationVerdict = St({
  schemaVersion: L(RECONCILIATION_CONVERGENCE_SCHEMA_VERSION),
  seamId: NE,
  accepted: S.Boolean,
  probes: Nat,
  states: Nat,
  faultsInjected: Nat,
  flipsReturned: Nat,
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

type Records = ReadonlyArray<ReconciliationRecord>;
type Breach = Pick<
  ReconciliationFinding,
  "code" | "target" | "expected" | "actual"
>;
const breach = (
  code: ReconciliationViolationCode,
  target: string,
  expected: string,
  actual: string
): Breach => ({ code, target, expected, actual });

interface World {
  readonly external: Records;
  readonly cache: S.Json;
  readonly externalKey: string;
  readonly cacheKey: string;
}

interface Node {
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

interface Ran {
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

const isJsonArray = (v: S.Json): v is S.JsonArray => Arr.isArray(v);
const encodeJsonString = S.encodeSync(S.fromJsonString(S.String));
const SAFE_JSON_STRING = /^[ !#-[\]-\u{10ffff}]*$/u;
const jsonString = (value: string): string =>
  value.isWellFormed() && SAFE_JSON_STRING.test(value)
    ? `"${value}"`
    : encodeJsonString(value);
const cacheKeyOf = (v: S.Json): string => {
  if (v === null) return "null";
  if (typeof v === "string") return jsonString(v);
  if (typeof v === "number") return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v === "boolean") return v ? "true" : "false";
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
};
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
const worldOf = (external: Records, cache: S.Json): World => ({
  external,
  cache,
  externalKey: recordsJson(external),
  cacheKey: cacheKeyOf(cache),
});
const sameRan = (a: Ran, b: Ran) =>
  a.ops === b.ops &&
  a.faultDelivered === b.faultDelivered &&
  a.traceKey === b.traceKey &&
  a.world.externalKey === b.world.externalKey &&
  a.world.cacheKey === b.world.cacheKey;
const samePrefix = (
  actual: ReadonlyArray<string>,
  expected: ReadonlyArray<string>,
  length: number
): boolean =>
  actual.length >= length &&
  expected.length >= length &&
  Arr.every(Arr.take(expected, length), (op, i) => actual[i] === op);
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
const statesAt = (records: Records, key: string): string => {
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
};

const sortRecords = (records: ReadonlyArray<ReconciliationRecord>): Records => {
  if (records.length <= 1) return records;
  const keyed = Arr.map(records, (r) => ({ r, k: recordKey(r) }));
  keyed.sort((a, b) => {
    if (a.k < b.k) return -1;
    if (a.k > b.k) return 1;
    return 0;
  });
  return Arr.map(keyed, (x) => x.r);
};

const applyWrite = (external: Records, write: ReconciliationWrite): Records => {
  const { key, state } = write;
  const out: Array<ReconciliationRecord> = [];
  for (let i = 0; i < external.length; i += 1) {
    const r = external[i];
    if (r !== undefined && (write._tag === "create" || r.key !== key))
      out.push(r);
  }
  if (state !== null) out.push({ key, state });
  return sortRecords(out);
};

const setJsonField = (
  out: Record<string, S.Json>,
  key: string,
  value: S.Json
): void => {
  if (key === "__proto__")
    Object.defineProperty(out, key, {
      value,
      writable: true,
      enumerable: true,
      configurable: true,
    });
  else out[key] = value;
};
const isPlainObject = (v: unknown): v is Readonly<Record<string, unknown>> => {
  if (typeof v !== "object" || v === null) return false;
  const proto: unknown = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
};
const cloneJsonTree = (value: unknown): Result.Result<S.Json, string> => {
  if (value === null || typeof value === "boolean" || typeof value === "string")
    return Result.succeed(value);
  if (typeof value === "number")
    return Number.isFinite(value)
      ? Result.succeed(value)
      : Result.fail("non-finite number");
  const active = new Set<object>();
  let nodes = 0;
  const walk = (v: unknown): Result.Result<S.Json, string> => {
    if (v === null || typeof v === "boolean" || typeof v === "string")
      return Result.succeed(v);
    if (typeof v === "number")
      return Number.isFinite(v)
        ? Result.succeed(v)
        : Result.fail("non-finite number");
    if (typeof v !== "object") return Result.fail("non-json value");
    if (active.has(v)) return Result.fail("cyclic cache");
    nodes += 1;
    if (nodes > MAX_CACHE_NODES)
      return Result.fail("cache node budget exceeded");
    if (Arr.isArray(v)) {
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
    }
    if (!isPlainObject(v)) return Result.fail("non-plain object");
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
  };
  return Result.flatMap(
    Result.try({ try: () => walk(value), catch: () => "unreadable cache" }),
    (cloned) => cloned
  );
};
const copyJsonTree = (v: S.Json): S.Json => {
  if (v === null || typeof v !== "object") return v;
  if (isJsonArray(v)) {
    const out: Array<S.Json> = [];
    for (let i = 0; i < v.length; i += 1) {
      const item = v[i];
      if (item !== undefined) out.push(copyJsonTree(item));
    }
    return out;
  }
  const out: Record<string, S.Json> = {};
  for (const [k, item] of Rec.toEntries(v))
    setJsonField(out, k, copyJsonTree(item));
  return out;
};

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
    refused ??= breach("adapter-failure", "tick", expected, actual);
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
        write: port(
          "write",
          decodeWrite,
          (write) =>
            `write:${write._tag}:${jsonString(write.key)}:${write.state === null ? "null" : jsonString(write.state)}`,
          (write) => {
            external = applyWrite(external, write);
          }
        ),
        save: port(
          "cache",
          decodeCache,
          (saved) => `save:${cacheKeyOf(saved)}`,
          (saved) => {
            cache = saved;
          }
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
    : Result.fail(
        breach("adapter-failure", "tick", "a completed tick", "a failed tick")
      );
});

const pathTo = (node: Node): ReadonlyArray<ReconciliationWitnessStep> => {
  const steps: Array<ReconciliationWitnessStep> = [];
  for (let at: Node | null = node; at !== null; at = at.parent)
    if (at.via !== null) steps.push(at.via);
  return Arr.reverse(steps);
};

const truthOf = (
  truth: Pick<Node, "items" | "held" | "returned">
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
};

const nodeKey = (n: Node) =>
  `${n.truthKey}\n${n.world.externalKey}\n${n.world.cacheKey}\n${canonicalJson([n.nowMs, n.flips, n.faults, n.ticks])}\n${n.calm === null ? "" : n.calm.externalKey}\n${n.calm === null ? "" : n.calm.cacheKey}`;

const desiredOf = (
  scenario: ReconciliationScenario,
  items: Node["items"]
): Records => {
  const out: Array<ReconciliationRecord> = [];
  for (let i = 0; i < items.length; i += 1) {
    const item = items[i];
    if (item === undefined) continue;
    for (let j = 0; j < scenario.states.length; j += 1) {
      const s = scenario.states[j];
      if (s !== undefined && s.state === item.state) {
        if (s.external !== null) out.push({ key: item.key, state: s.external });
        break;
      }
    }
  }
  return out;
};

const judge = (input: {
  readonly desired: Records;
  readonly external: Records;
  readonly returned: ReadonlyArray<string>;
  readonly calm: Records | null;
}): ReadonlyArray<Breach> => {
  const { desired, external, returned, calm } = input;
  const keys = new Set<string>();
  for (let i = 0; i < desired.length; i += 1) {
    const r = desired[i];
    if (r !== undefined) keys.add(r.key);
  }
  for (let i = 0; i < external.length; i += 1) {
    const r = external[i];
    if (r !== undefined) keys.add(r.key);
  }
  const breaches: Array<Breach> = [];
  for (const key of keys) {
    const expected = statesAt(desired, key);
    const actual = statesAt(external, key);
    if (expected === actual) continue;
    const unfaulted = returned.includes(key)
      ? "missed-flip"
      : "desired-divergence";
    breaches.push(
      breach(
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

const flipsOf = (
  scenario: ReconciliationScenario,
  node: Node
): ReadonlyArray<Node> => {
  if (node.flips >= scenario.maxFlips) return [];
  const out: Array<Node> = [];
  for (let at = 0; at < node.items.length; at += 1) {
    const current = node.items[at];
    if (current === undefined) continue;
    const { key, state } = current;
    const seen = node.held[at] ?? [];
    for (let s = 0; s < scenario.states.length; s += 1) {
      const nextState = scenario.states[s];
      if (nextState === undefined || nextState.state === state) continue;
      const next = nextState.state;
      const items = node.items.slice();
      items[at] = { ...current, state: next };
      const held = node.held.slice();
      held[at] = seen.includes(next) ? seen : [...seen, next];
      let returned = node.returned;
      if (seen.includes(next) && !node.returned.includes(key))
        returned = [...node.returned, key];
      out.push({
        ...node,
        ...truthOf({
          items,
          held,
          returned: seen.includes(next) ? returned : node.returned,
        }),
        flips: node.flips + 1,
        parent: node,
        via: { _tag: "flip" as const, key, state: next },
      });
    }
  }
  return out;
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
  const findings = new Map<
    ReconciliationViolationCode,
    ReconciliationFinding
  >();
  const fail = (
    found: Breach,
    at: Pick<ReconciliationFinding, "probeAgeMs" | "initialState" | "witness">
  ) => {
    const known = findings.get(found.code);
    if (known === undefined || at.witness.length < known.witness.length)
      findings.set(found.code, { ...found, ...at });
  };
  const nowhere = { probeAgeMs: null, initialState: null, witness: [] };
  const counts = { probes: 0, states: 0, faultsInjected: 0, flipsReturned: 0 };
  const verdict = (seamId: string) =>
    buildVerdict({
      seamId,
      ...counts,
      violations: kit.sortBy([...findings.values()], (f) => f.code),
    });
  const decoded = decodeReconciliationScenario(input.scenario);
  const empty = decodeCache(seam.empty);
  if (Result.isFailure(decoded) || Result.isFailure(empty)) {
    fail(
      breach(
        "invalid-input",
        Result.isFailure(decoded) ? "scenario" : "empty",
        "well-formed input",
        "malformed input"
      ),
      nowhere
    );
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
      const first = yield* runTick({
        seam,
        scenario,
        items,
        nowMs,
        world,
        fault,
      });
      const again = yield* runTick({
        seam,
        scenario,
        items,
        nowMs,
        world,
        fault,
      });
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
          : Result.fail(
              breach(
                "nondeterministic-adapter",
                "tick",
                "equal effects from equal inputs",
                "different effects"
              )
            );
      known.set(key, ran);
      return ran;
    });

    const queue: Array<Node> = [];
    const visited = new Set<string>();
    const push = (node: Node) => {
      const key = nodeKey(node);
      if (visited.has(key)) return;
      visited.add(key);
      queue.push(node);
    };
    const item = (key: string, ageMs: number): ReconciliationItem => ({
      key,
      atMs: scenario.nowMs - ageMs,
      state: initialState,
    });
    push({
      ...truthOf({
        items: [
          item("probe", probeAgeMs),
          item(
            "peer",
            Math.max(probeAgeMs, scenario.horizonMs - 1 - probeAgeMs)
          ),
        ],
        held: [[initialState], [initialState]],
        returned: [],
      }),
      world: worldOf([], empty.success),
      nowMs: scenario.nowMs - probeAgeMs,
      flips: 0,
      faults: 0,
      ticks: 0,
      calm: null,
      parent: null,
      via: null,
    });

    const expand = Effect.fnUntraced(function* (
      node: Node
    ): Effect.fn.Return<void, never, R> {
      const report = (found: Breach, via: ReconciliationWitnessStep) => {
        fail(found, {
          probeAgeMs,
          initialState,
          witness: [...pathTo(node), via],
        });
      };
      let cachedDesired = desiredCache.get(node.itemsKey);
      if (cachedDesired === undefined) {
        const d = sortRecords(desiredOf(scenario, node.items));
        cachedDesired = { desired: d, desiredKey: recordsJson(d) };
        desiredCache.set(node.itemsKey, cachedDesired);
      }
      const { desired, desiredKey } = cachedDesired;
      const { cacheKey } = node.world;
      const sources = [
        { cache: "saved" as const, world: node.world },
        ...(cacheKey === emptyKey
          ? []
          : [
              {
                cache: "empty" as const,
                world: {
                  ...node.world,
                  cache: empty.success,
                  cacheKey: emptyKey,
                },
              },
            ]),
      ];
      const results = yield* Effect.forEach(
        sources,
        Effect.fnUntraced(function* ({
          cache,
          world,
        }): Effect.fn.Return<ReadonlyArray<Clean>, never, R> {
          const via = { _tag: "tick" as const, cache, fault: null };
          const aKey = attemptKey(node.itemsKey, node.nowMs, world, null);
          const ran =
            known.get(aKey) ?? (yield* attemptMiss(aKey, node, world, null));
          if (Result.isFailure(ran)) {
            report(ran.failure, via);
            return [];
          }
          const { external, externalKey } = ran.success.world;
          const isSound = externalKey === desiredKey;
          if (!isSound) {
            let twin: Result.Result<Ran, Breach> | null = null;
            if (node.calm !== null) {
              const calmWorld =
                cache === "saved"
                  ? node.calm
                  : {
                      ...node.calm,
                      cache: empty.success,
                      cacheKey: emptyKey,
                    };
              const tKey = attemptKey(
                node.itemsKey,
                node.nowMs,
                calmWorld,
                null
              );
              twin =
                known.get(tKey) ??
                (yield* attemptMiss(tKey, node, calmWorld, null));
            }
            const calm =
              twin !== null && Result.isSuccess(twin)
                ? twin.success.world.external
                : null;
            for (const found of judge({
              desired,
              external,
              returned: node.returned,
              calm,
            }))
              report(found, via);
          }
          return [{ world, cache, ran: ran.success, isSound }];
        }),
        { concurrency: 1 }
      );
      const clean = Arr.flatten(results);
      const [warm, cold] = clean;
      if (warm !== undefined && cold !== undefined) {
        const [expected, actual] = [
          cold.ran.world.externalKey,
          warm.ran.world.externalKey,
        ];
        if (expected !== actual)
          report(
            breach("cold-start-divergence", "external", expected, actual),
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
              node.faults >= scenario.maxFaults ? [] : faultsOf(ran.ops);
            const misses: Array<{
              readonly fault: ReconciliationFault;
              readonly fKey: string;
            }> = [];
            for (const fault of faults) {
              const fKey = attemptKey(node.itemsKey, node.nowMs, world, fault);
              const hit = known.get(fKey);
              if (hit === undefined || Result.isFailure(hit))
                misses.push({ fault, fKey });
              else {
                counts.faultsInjected += 1;
                advance(hit.success.world, fault);
              }
            }
            const runMiss = (item: {
              readonly fault: ReconciliationFault;
              readonly fKey: string;
            }) => {
              const hit = known.get(item.fKey);
              return hit !== undefined
                ? Effect.succeed(hit)
                : attemptMiss(item.fKey, node, world, item.fault, ran.trace);
            };
            if (misses.length === 0) return Effect.void;
            return Effect.forEach(
              misses,
              (item) =>
                Effect.map(runMiss(item), (broken) => {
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
        push({
          ...node,
          nowMs: scenario.nowMs,
          parent: node,
          via: { _tag: "wait", nowMs: scenario.nowMs },
        });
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
      fail(
        breach(
          "state-budget-exceeded",
          "scenario",
          `at most ${String(scenario.maxStates)} states`,
          "exploration incomplete"
        ),
        nowhere
      );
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
