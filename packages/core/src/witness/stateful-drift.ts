import * as Arb from "effect/Arbitrary";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Equal from "effect/Equal";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as AST from "effect/SchemaAST";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";

interface Migration<A, B> {
  readonly seamId: string;
  readonly v1: S.Codec<A, S.Json>;
  readonly v2: S.Codec<B, S.Json>;
  readonly migrate?: (state: A) => B;
  readonly invariant: (state: B) => boolean;
  readonly preserves?: (before: A, after: B) => boolean;
}

const envelope = (input: C.WitnessEnvelopeInput) =>
  R.getOrElse(C.makeWitnessEnvelope(input), (error) => {
    throw error;
  });

export const inspectMigration =
  <A, B>(spec: Migration<A, B>) =>
  (input: S.Json) => {
    const { seamId, v1, v2, migrate } = spec;
    const before = S.decodeResult(v1)(structuredClone(input));
    const failure = (property: string, observed: S.Json) =>
      envelope({ kind: "counterexample", seamId, property, input, observed });
    if (R.isFailure(before))
      return S.is(S.toEncoded(v2))(input) &&
        R.isSuccess(S.decodeResult(v2)(input))
        ? failure("widened-domain", "v2 only")
        : undefined;
    const raw = R.try(() =>
      migrate === undefined ? input : migrate(before.success)
    );
    if (R.isFailure(raw))
      return failure("migration-threw", String(raw.failure));
    const after = S.decodeUnknownResult(
      migrate === undefined ? v2 : S.toType(v2)
    )(raw.success);
    if (R.isFailure(after)) return failure("invalid-v2", after.failure.message);
    const encoded = S.encodeResult(v2)(after.success);
    if (R.isFailure(encoded))
      return failure("invalid-encoding", encoded.failure.message);
    const decoded = S.decodeResult(v2)(encoded.success);
    if (R.isFailure(decoded))
      return failure("invalid-roundtrip", decoded.failure.message);
    if (!spec.invariant(decoded.success))
      return failure("invariant", encoded.success);
    const preserved =
      spec.preserves?.(before.success, decoded.success) ??
      (Equal.equals(before.success, decoded.success) &&
        C.canonicalJson(input) === C.canonicalJson(encoded.success));
    return preserved ? undefined : failure("meaning-changed", encoded.success);
  };

const isComparator = (value: unknown): value is typeof Order.Number =>
  typeof value === "function" && value.length === 2;

const isAscendingNumberOrder = (value: unknown): value is typeof Order.Number =>
  isComparator(value) &&
  value(0, 1) < 0 &&
  value(1, 0) > 0 &&
  value(1, 1) === 0;

const normalizeNumericConstraint = (value: unknown) => {
  if (typeof value !== "object" || value === null) return undefined;
  const order = "order" in value ? value.order : undefined;
  const hasBound =
    ("minimum" in value && typeof value.minimum === "number") ||
    ("maximum" in value && typeof value.maximum === "number");
  if (!hasBound || order === Order.Number || !isAscendingNumberOrder(order))
    return undefined;
  return { ...value, order: Order.Number };
};

const normalizeNumericCheck = (
  check: AST.Check<unknown>
): AST.Check<unknown> => {
  if (check._tag === "FilterGroup") {
    const checks = AST.mapOrSame(check.checks, normalizeNumericCheck);
    return checks === check.checks || !A.isReadonlyArrayNonEmpty(checks)
      ? check
      : new AST.FilterGroup(checks, check.annotations);
  }
  const constraint =
    check.annotations !== undefined &&
    "arbitraryConstraint" in check.annotations
      ? normalizeNumericConstraint(check.annotations.arbitraryConstraint)
      : undefined;
  if (constraint === undefined) return check;
  return new AST.Filter(
    check.run,
    { ...check.annotations, arbitraryConstraint: constraint },
    check.aborted
  );
};

const normalizeAstForArbitrary = (
  ast: AST.AST,
  seen = new WeakMap<AST.AST, AST.AST>()
): AST.AST => {
  const cached = seen.get(ast);
  if (cached !== undefined) return cached;
  if (AST.isNumber(ast)) {
    if (ast.checks === undefined) return ast;
    const checks = AST.mapOrSame(ast.checks, normalizeNumericCheck);
    return checks === ast.checks || !A.isReadonlyArrayNonEmpty(checks)
      ? ast
      : new AST.Number(ast.annotations, checks, ast.encoding, ast.context);
  }
  if (AST.isObjects(ast)) {
    const properties = AST.mapOrSame(ast.propertySignatures, (prop) => {
      const type = normalizeAstForArbitrary(prop.type, seen);
      return type === prop.type
        ? prop
        : new AST.PropertySignature(prop.name, type);
    });
    const indexes = AST.mapOrSame(ast.indexSignatures, (index) => {
      const type = normalizeAstForArbitrary(index.type, seen);
      return type === index.type
        ? index
        : new AST.IndexSignature(index.parameter, type);
    });
    return properties === ast.propertySignatures &&
      indexes === ast.indexSignatures
      ? ast
      : new AST.Objects(
          properties,
          indexes,
          ast.annotations,
          ast.checks,
          ast.encoding,
          ast.context,
          ast.encodingChecks
        );
  }
  if (AST.isArrays(ast)) {
    const elements = AST.mapOrSame(ast.elements, (item) =>
      normalizeAstForArbitrary(item, seen)
    );
    const rest = AST.mapOrSame(ast.rest, (item) =>
      normalizeAstForArbitrary(item, seen)
    );
    return elements === ast.elements && rest === ast.rest
      ? ast
      : new AST.Arrays(
          ast.isMutable,
          elements,
          rest,
          ast.annotations,
          ast.checks,
          ast.encoding,
          ast.context,
          ast.encodingChecks
        );
  }
  if (AST.isUnion(ast)) {
    const types = AST.mapOrSame(ast.types, (member) =>
      normalizeAstForArbitrary(member, seen)
    );
    return types === ast.types
      ? ast
      : new AST.Union(
          types,
          ast.options,
          ast.annotations,
          ast.checks,
          ast.encoding,
          ast.context,
          ast.encodingChecks
        );
  }
  if (AST.isSuspend(ast)) {
    let target = ast.thunk();
    const suspended = new AST.Suspend(
      () => target,
      ast.annotations,
      undefined,
      ast.encoding,
      ast.context
    );
    seen.set(ast, suspended);
    const normalized = normalizeAstForArbitrary(target, seen);
    if (normalized === target) {
      seen.set(ast, ast);
      return ast;
    }
    target = normalized;
    return suspended;
  }
  return ast;
};

const arbitraryFor = (schema: S.Codec<unknown, S.Json>) => {
  const typeAst = AST.toType(schema.ast);
  const normalized = normalizeAstForArbitrary(typeAst);
  return Arb.schema(normalized === typeAst ? schema : S.make(normalized));
};

export class StatefulDriftError extends S.TaggedError<
  StatefulDriftError,
  { readonly brand: unique symbol }
>()("StatefulDriftError", {
  code: S.Literals(["inspection-failed", "inconclusive"]),
  message: S.String,
}) {}

class WitnessHit extends S.TaggedError<
  WitnessHit,
  { readonly brand: unique symbol }
>()("WitnessHit", {
  witness: C.WitnessEnvelope,
}) {}

const driftError = (code: StatefulDriftError["code"], message: string) =>
  StatefulDriftError.make({ code, message });

export const checkMigration = E.fn("checkMigration")(function* <A, B>(
  spec: Migration<A, B>
) {
  const inspect = inspectMigration(spec);
  const explore = E.fnUntraced(function* (schema: S.Codec<unknown, S.Json>) {
    const result = yield* Arb.checkEffect<
      unknown,
      StatefulDriftError | WitnessHit
    >(
      arbitraryFor(schema),
      (value) => {
        const input = S.encodeSync(schema)(value);
        const inspected = R.try(() => inspect(input));
        if (R.isFailure(inspected))
          return E.fail(
            driftError(
              "inspection-failed",
              `infra at ${C.canonicalJson(input)}: ${String(inspected.failure)}`
            )
          );
        const hit = inspected.success;
        return hit === undefined
          ? true
          : E.fail(WitnessHit.make({ witness: hit }));
      },
      { seed: 243, runs: 256, maxShrinks: 512 }
    );
    if (result._tag === "Falsified" && result.failure._tag === "PropertyError")
      return result.failure.error._tag === "StatefulDriftError"
        ? yield* result.failure.error
        : result.failure.error.witness;
    if (result._tag !== "Passed")
      return yield* driftError(
        "inconclusive",
        Arb.formatCheckFailure(result) ?? "inconclusive exploration"
      );
    return undefined;
  });
  const hit = yield* explore(spec.v1);
  if (hit || spec.preserves) return hit;
  return yield* explore(spec.v2);
});

const Integer = S.Int.check(
  S.isBetween({ minimum: -1_000_000_000, maximum: 1_000_000_000 })
);
export const Interval = S.Struct({ min: Integer, max: Integer }).check(
  S.makeFilter((r) => r.min <= r.max || "empty interval")
);
const Machine = S.Struct({
  invariant: Interval,
  transitions: S.Array(
    S.Struct({ from: Integer, event: S.Json, to: Integer })
  ).check(S.isMaxLength(128)),
});
export const Aggregate = S.Struct({
  kind: S.Literal("aggregate"),
  seamId: C.WellFormedString,
  initial: Integer,
  depth: S.Int.check(S.isBetween({ minimum: 0, maximum: 32 })),
  base: Machine,
  head: Machine,
});

export const traceDrift = ({
  seamId,
  initial,
  depth,
  base,
  head,
}: typeof Aggregate.Type) => {
  const valid = (n: number, r: typeof Interval.Type) =>
    Num.between(n, { minimum: r.min, maximum: r.max });
  const reachable = (machine: typeof Machine.Type) => {
    const seen = new Map<number, ReadonlyArray<S.Json>>([[initial, []]]);
    for (const [state, path] of seen) {
      if (path.length >= depth) continue;
      for (const edge of machine.transitions)
        if (edge.from === state && !seen.has(edge.to))
          seen.set(edge.to, [...path, edge.event]);
    }
    return seen;
  };
  const old = reachable(base);
  for (const [state, path] of reachable(head)) {
    if (valid(state, head.invariant) && valid(state, base.invariant)) continue;
    const violation = old.has(state)
      ? "invalid-state"
      : "newly-reachable-invalid-state";
    const property = valid(state, head.invariant)
      ? "weakened-invariant"
      : violation;
    const [first, ...rest] = path;
    return first === undefined
      ? envelope({ kind: "counterexample", seamId, property, input: initial })
      : envelope({
          kind: "trace",
          seamId,
          property,
          initialState: initial,
          events: [first, ...rest],
        });
  }
  const a = base.invariant,
    b = head.invariant;
  let input: number | undefined;
  for (const r of [a, b]) {
    for (const n of [0, r.min - 1, r.min, r.max, r.max + 1]) {
      if (
        valid(n, a) !== valid(n, b) &&
        (input === undefined || Math.abs(n) < Math.abs(input))
      )
        input = n;
    }
  }
  return input === undefined
    ? undefined
    : envelope({
        kind: "counterexample",
        seamId,
        property: "invariant-domain",
        input,
        expected: valid(input, a),
        observed: valid(input, b),
      });
};

const isJsonArray = (v: S.Json): v is S.JsonArray => A.isArray(v);

export const canonicalJsonSignedZero = (v: S.Json): string => {
  if (isJsonArray(v))
    return `[${A.join(
      A.map(v, (item) => canonicalJsonSignedZero(item)),
      ","
    )}]`;
  if (typeof v === "number") {
    if (Object.is(v, -0)) return "-0";
    return Number.isFinite(v) ? String(v) : "!non-json";
  }
  if (v === null || typeof v !== "object") return C.canonicalJson(v);
  const keys = A.sort(Rec.keys<string, S.Json | undefined>(v), Order.String);
  return `{${A.join(
    A.map(keys, (k) => {
      const item = v[k];
      return `${C.canonicalJson(k)}:${item === undefined ? "!non-json" : canonicalJsonSignedZero(item)}`;
    }),
    ","
  )}}`;
};

const FORBIDDEN_PROTO_KEYS = new Set(["__proto__", "constructor", "prototype"]);
const MAX_EXPR_DEPTH = 8;
const MAX_JSON_DEPTH = 64;

export const isSafePropertyKey = (key: string): boolean =>
  key.length > 0 &&
  key.isWellFormed() &&
  !FORBIDDEN_PROTO_KEYS.has(key) &&
  !(key in {});

const isPlainJsonObject = (
  value: unknown
): value is Readonly<Record<string, S.Json>> =>
  typeof value === "object" && value !== null && !A.isArray(value);

const asJsonRecord = (
  value: unknown
): Readonly<Record<string, S.Json>> | undefined =>
  isPlainJsonObject(value) ? value : undefined;

const checkProtoKey = (value: unknown, depth: number): boolean => {
  if (depth > MAX_JSON_DEPTH) return true;
  if (A.isArray(value))
    return A.some(value, (item) => checkProtoKey(item, depth + 1));
  const rec = asJsonRecord(value);
  if (rec === undefined) return false;
  for (const key of Object.getOwnPropertyNames(rec)) {
    if (FORBIDDEN_PROTO_KEYS.has(key)) return true;
    if (checkProtoKey(rec[key], depth + 1)) return true;
  }
  return false;
};

export const hasForbiddenProtoKey = (value: unknown): boolean =>
  checkProtoKey(value, 0);

export const SafeDotPath = C.WellFormedString.check(
  S.makeFilter((raw) => {
    const segments = Str.split(".")(raw);
    return (
      (segments.length > 0 &&
        segments.length <= 16 &&
        A.every(segments, isSafePropertyKey)) ||
      "unsafe or malformed dot path"
    );
  })
);
export type SafeDotPath = typeof SafeDotPath.Type;

const resolveDotPath = (
  root: S.Json,
  dotPath: string
):
  | { readonly found: true; readonly value: S.Json }
  | { readonly found: false; readonly reason: string } => {
  let cur: S.Json = root;
  for (const seg of Str.split(".")(dotPath)) {
    const rec = asJsonRecord(cur);
    if (rec === undefined)
      return { found: false, reason: `non-object before ${seg}` };
    if (!Rec.has(rec, seg))
      return { found: false, reason: `missing key ${seg}` };
    const next = rec[seg];
    if (next === undefined)
      return { found: false, reason: `missing key ${seg}` };
    cur = next;
  }
  return { found: true, value: cur };
};

export const KeyedIsolationStep = S.Struct({
  event: S.Json,
  targetKey: S.optionalKey(S.Json),
  state: S.Json,
});
export type KeyedIsolationStep = typeof KeyedIsolationStep.Type;

export const KeyedIsolation = S.Struct({
  kind: S.Literal("keyed-isolation"),
  seamId: C.WellFormedString,
  keyMapPath: S.optionalKey(SafeDotPath),
  targetKeyPath: S.optionalKey(SafeDotPath),
  initialState: S.Json,
  steps: S.NonEmptyArray(KeyedIsolationStep).check(S.isMaxLength(256)),
});
export type KeyedIsolation = typeof KeyedIsolation.Type;

const extractKeyMap = (
  state: S.Json,
  keyMapPath: string | undefined
):
  | {
      readonly ok: true;
      readonly map: Readonly<Record<string, S.Json>>;
      readonly keys: ReadonlyArray<string>;
    }
  | {
      readonly ok: false;
      readonly property: "missing-key-map" | "malformed-key-map";
      readonly reason: string;
    } => {
  if (hasForbiddenProtoKey(state))
    return {
      ok: false,
      property: "malformed-key-map",
      reason: "prototype-polluting key in state",
    };
  const resolved =
    keyMapPath === undefined
      ? { found: true as const, value: state }
      : resolveDotPath(state, keyMapPath);
  if (!resolved.found)
    return { ok: false, property: "missing-key-map", reason: resolved.reason };
  const map = asJsonRecord(resolved.value);
  if (map === undefined)
    return {
      ok: false,
      property: "malformed-key-map",
      reason: "key map must be a JSON object",
    };
  const keys = A.sort(Rec.keys(map), Order.String);
  for (const key of keys) {
    if (!isSafePropertyKey(key))
      return {
        ok: false,
        property: "malformed-key-map",
        reason: `unsafe key ${key}`,
      };
  }
  return { ok: true, map, keys };
};

const resolveTargetKey = (
  step: KeyedIsolationStep,
  targetKeyPath: string | undefined
):
  | { readonly ok: true; readonly key: string }
  | { readonly ok: false; readonly reason: string } => {
  if (hasForbiddenProtoKey(step.event))
    return { ok: false, reason: "prototype-polluting key in event" };
  if (step.targetKey !== undefined && hasForbiddenProtoKey(step.targetKey))
    return { ok: false, reason: "prototype-polluting key in targetKey" };
  if (targetKeyPath !== undefined) {
    const evRes = resolveDotPath(step.event, targetKeyPath);
    if (!evRes.found)
      return {
        ok: false,
        reason: `missing event target key at ${targetKeyPath}`,
      };
    if (typeof evRes.value !== "string" || !isSafePropertyKey(evRes.value))
      return {
        ok: false,
        reason: `invalid event target key at ${targetKeyPath}`,
      };
    if (step.targetKey !== undefined) {
      if (
        typeof step.targetKey !== "string" ||
        !isSafePropertyKey(step.targetKey)
      )
        return { ok: false, reason: "invalid step targetKey" };
      if (step.targetKey !== evRes.value)
        return {
          ok: false,
          reason: `conflicting targetKey ${step.targetKey} vs ${evRes.value}`,
        };
    }
    return { ok: true, key: evRes.value };
  }
  const evObj = asJsonRecord(step.event);
  const hasEventTarget = evObj !== undefined && Rec.has(evObj, "targetKey");
  const evVal = hasEventTarget ? evObj["targetKey"] : undefined;
  if (step.targetKey !== undefined) {
    if (
      typeof step.targetKey !== "string" ||
      !isSafePropertyKey(step.targetKey)
    )
      return { ok: false, reason: "invalid step targetKey" };
    if (
      hasEventTarget &&
      (typeof evVal !== "string" ||
        !isSafePropertyKey(evVal) ||
        evVal !== step.targetKey)
    )
      return {
        ok: false,
        reason: "conflicting targetKey between step and event",
      };
    return { ok: true, key: step.targetKey };
  }
  if (!hasEventTarget)
    return { ok: false, reason: "missing targetKey on step and event" };
  if (typeof evVal !== "string" || !isSafePropertyKey(evVal))
    return { ok: false, reason: "invalid event targetKey" };
  return { ok: true, key: evVal };
};

const nonEmptyTrace = (
  seamId: string,
  property: string,
  initialState: S.Json,
  prefix: ReadonlyArray<S.Json>,
  tail: S.Json
): C.WitnessEnvelope => {
  const [first, ...rest] = [...prefix, tail];
  return envelope({
    kind: "trace",
    seamId,
    property,
    initialState,
    events: [first ?? tail, ...rest],
  });
};

export const checkKeyedIsolation = (
  spec: KeyedIsolation
): C.WitnessEnvelope | undefined => {
  const initRes = extractKeyMap(spec.initialState, spec.keyMapPath);
  if (!initRes.ok)
    return envelope({
      kind: "counterexample",
      seamId: spec.seamId,
      property: initRes.property,
      input: spec.initialState,
      observed: initRes.reason,
    });
  if (initRes.keys.length < 2)
    return envelope({
      kind: "counterexample",
      seamId: spec.seamId,
      property: "malformed-key-map",
      input: spec.initialState,
      observed:
        initRes.keys.length === 0
          ? "empty key map"
          : "key map must contain at least 2 keys",
    });
  const prepared: Array<{
    readonly key: string;
    readonly event: S.Json;
    readonly map: Readonly<Record<string, S.Json>>;
    readonly keys: ReadonlyArray<string>;
  }> = [];
  let validPrevMap = initRes.map;
  const validPrefix: Array<S.Json> = [];
  for (let i = 0; i < spec.steps.length; i += 1) {
    const step = spec.steps[i];
    if (step === undefined) break;
    const tk = resolveTargetKey(step, spec.targetKeyPath);
    if (!tk.ok)
      return nonEmptyTrace(
        spec.seamId,
        "ambiguous-target-key",
        spec.initialState,
        validPrefix,
        {
          step: i,
          event: step.event,
          ...(step.targetKey === undefined
            ? {}
            : { targetKey: step.targetKey }),
          reason: tk.reason,
        }
      );
    const extracted = extractKeyMap(step.state, spec.keyMapPath);
    if (!extracted.ok)
      return nonEmptyTrace(
        spec.seamId,
        extracted.property,
        spec.initialState,
        validPrefix,
        {
          step: i,
          targetKey: tk.key,
          event: step.event,
          reason: extracted.reason,
        }
      );
    if (extracted.keys.length < 2)
      return nonEmptyTrace(
        spec.seamId,
        "malformed-key-map",
        spec.initialState,
        validPrefix,
        {
          step: i,
          targetKey: tk.key,
          event: step.event,
          reason:
            extracted.keys.length === 0
              ? "empty key map"
              : "key map must contain at least 2 keys",
        }
      );
    if (!Rec.has(validPrevMap, tk.key) && !Rec.has(extracted.map, tk.key))
      return nonEmptyTrace(
        spec.seamId,
        "unknown-target-key",
        spec.initialState,
        validPrefix,
        {
          step: i,
          targetKey: tk.key,
          event: step.event,
          reason: `targetKey ${tk.key} does not exist in prior or post state map`,
        }
      );
    prepared.push({
      key: tk.key,
      event: step.event,
      map: extracted.map,
      keys: extracted.keys,
    });
    validPrefix.push({ step: i, targetKey: tk.key, event: step.event });
    validPrevMap = extracted.map;
  }
  let prevMap = initRes.map;
  let prevKeys = initRes.keys;
  const prefix: Array<S.Json> = [];
  for (let i = 0; i < prepared.length; i += 1) {
    const nextRes = prepared[i];
    if (nextRes === undefined) break;
    const allKeys = A.sort(
      A.dedupe([...prevKeys, ...nextRes.keys]),
      Order.String
    );
    const mutations: Array<S.Json> = [];
    for (const key of allKeys) {
      if (key === nextRes.key) continue;
      const had = Rec.has(prevMap, key);
      const has = Rec.has(nextRes.map, key);
      const beforeVal = had ? prevMap[key] : undefined;
      const afterVal = has ? nextRes.map[key] : undefined;
      if (had !== has) {
        mutations.push({
          key,
          change: had ? "deleted" : "added",
          ...(beforeVal === undefined ? {} : { before: beforeVal }),
          ...(afterVal === undefined ? {} : { after: afterVal }),
        });
      } else if (
        (beforeVal === undefined) !== (afterVal === undefined) ||
        (beforeVal !== undefined &&
          afterVal !== undefined &&
          canonicalJsonSignedZero(beforeVal) !==
            canonicalJsonSignedZero(afterVal))
      ) {
        mutations.push({
          key,
          change: "modified",
          ...(beforeVal === undefined ? {} : { before: beforeVal }),
          ...(afterVal === undefined ? {} : { after: afterVal }),
        });
      }
    }
    if (mutations.length > 0)
      return nonEmptyTrace(
        spec.seamId,
        "keyed-isolation-violation",
        spec.initialState,
        prefix,
        {
          step: i,
          targetKey: nextRes.key,
          event: nextRes.event,
          mutatedSiblings: mutations,
        }
      );
    prefix.push({ step: i, targetKey: nextRes.key, event: nextRes.event });
    prevMap = nextRes.map;
    prevKeys = nextRes.keys;
  }
  return undefined;
};

export type StatePredicate =
  | { readonly op: "eq"; readonly path: string; readonly value: S.Json }
  | { readonly op: "ne"; readonly path: string; readonly value: S.Json }
  | { readonly op: "gt"; readonly path: string; readonly value: number }
  | { readonly op: "gte"; readonly path: string; readonly value: number }
  | { readonly op: "lt"; readonly path: string; readonly value: number }
  | { readonly op: "lte"; readonly path: string; readonly value: number }
  | { readonly op: "exists"; readonly path: string }
  | {
      readonly op: "and";
      readonly clauses: readonly [StatePredicate, ...Array<StatePredicate>];
    }
  | {
      readonly op: "or";
      readonly clauses: readonly [StatePredicate, ...Array<StatePredicate>];
    }
  | { readonly op: "not"; readonly clause: StatePredicate };

const predicateDepth = (pred: StatePredicate): number => {
  if (pred.op === "not") return 1 + predicateDepth(pred.clause);
  if (pred.op === "and" || pred.op === "or")
    return 1 + A.max(A.map(pred.clauses, predicateDepth), Num.Order);
  return 1;
};

const StatePredicateRec: S.Codec<StatePredicate> = S.suspend(
  () => StatePredicate
);

export const StatePredicate: S.Codec<StatePredicate> = S.Union([
  S.Struct({ op: S.Literal("eq"), path: SafeDotPath, value: S.Json }),
  S.Struct({ op: S.Literal("ne"), path: SafeDotPath, value: S.Json }),
  S.Struct({ op: S.Literal("gt"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("gte"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("lt"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("lte"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("exists"), path: SafeDotPath }),
  S.Struct({
    op: S.Literal("and"),
    clauses: S.NonEmptyArray(StatePredicateRec).check(S.isMaxLength(16)),
  }),
  S.Struct({
    op: S.Literal("or"),
    clauses: S.NonEmptyArray(StatePredicateRec).check(S.isMaxLength(16)),
  }),
  S.Struct({ op: S.Literal("not"), clause: StatePredicateRec }),
]).check(
  S.makeFilter(
    (p) =>
      (predicateDepth(p) <= MAX_EXPR_DEPTH && !hasForbiddenProtoKey(p)) ||
      "invalid or over-nested predicate"
  )
);

export type EventMatcher =
  | { readonly op: "eq"; readonly value: S.Json }
  | { readonly op: "field"; readonly path: string; readonly value: S.Json }
  | {
      readonly op: "and";
      readonly clauses: readonly [EventMatcher, ...Array<EventMatcher>];
    }
  | {
      readonly op: "or";
      readonly clauses: readonly [EventMatcher, ...Array<EventMatcher>];
    };

const matcherDepth = (matcher: EventMatcher): number =>
  matcher.op === "and" || matcher.op === "or"
    ? 1 + A.max(A.map(matcher.clauses, matcherDepth), Num.Order)
    : 1;

const EventMatcherRec: S.Codec<EventMatcher> = S.suspend(() => EventMatcher);

export const EventMatcher: S.Codec<EventMatcher> = S.Union([
  S.Struct({ op: S.Literal("eq"), value: S.Json }),
  S.Struct({ op: S.Literal("field"), path: SafeDotPath, value: S.Json }),
  S.Struct({
    op: S.Literal("and"),
    clauses: S.NonEmptyArray(EventMatcherRec).check(S.isMaxLength(16)),
  }),
  S.Struct({
    op: S.Literal("or"),
    clauses: S.NonEmptyArray(EventMatcherRec).check(S.isMaxLength(16)),
  }),
]).check(
  S.makeFilter(
    (m) =>
      (matcherDepth(m) <= MAX_EXPR_DEPTH && !hasForbiddenProtoKey(m)) ||
      "invalid or over-nested event matcher"
  )
);

export const StateProjection = S.Union([
  S.Struct({ kind: S.Literal("root") }),
  S.Struct({ kind: S.Literal("path"), path: SafeDotPath }),
  S.Struct({
    kind: S.Literal("paths"),
    paths: S.NonEmptyArray(SafeDotPath).check(S.isMaxLength(32)),
  }),
]);
export type StateProjection = typeof StateProjection.Type;

export const LatchedPropertyStep = S.Struct({
  event: S.Json,
  state: S.Json,
});
export type LatchedPropertyStep = typeof LatchedPropertyStep.Type;

export const LatchedProperty = S.Struct({
  kind: S.Literal("latched-property"),
  seamId: C.WellFormedString,
  predicate: StatePredicate,
  projection: StateProjection,
  resetEvent: S.optionalKey(EventMatcher),
  initialState: S.Json,
  steps: S.NonEmptyArray(LatchedPropertyStep).check(S.isMaxLength(256)),
});
export type LatchedProperty = typeof LatchedProperty.Type;

type PredEval =
  | { readonly ok: true; readonly holds: boolean }
  | { readonly ok: false; readonly reason: string };

const evalStatePredicate = (state: S.Json, pred: StatePredicate): PredEval => {
  switch (pred.op) {
    case "eq": {
      const res = resolveDotPath(state, pred.path);
      return {
        ok: true,
        holds:
          res.found &&
          canonicalJsonSignedZero(res.value) ===
            canonicalJsonSignedZero(pred.value),
      };
    }
    case "ne": {
      const res = resolveDotPath(state, pred.path);
      return {
        ok: true,
        holds:
          res.found &&
          canonicalJsonSignedZero(res.value) !==
            canonicalJsonSignedZero(pred.value),
      };
    }
    case "exists": {
      const res = resolveDotPath(state, pred.path);
      return { ok: true, holds: res.found && res.value !== null };
    }
    case "gt":
    case "gte":
    case "lt":
    case "lte": {
      const res = resolveDotPath(state, pred.path);
      if (!res.found || res.value === null) return { ok: true, holds: false };
      if (typeof res.value !== "number" || !Number.isFinite(res.value))
        return { ok: false, reason: `non-numeric value at ${pred.path}` };
      if (pred.op === "gt") return { ok: true, holds: res.value > pred.value };
      if (pred.op === "gte")
        return { ok: true, holds: res.value >= pred.value };
      if (pred.op === "lt") return { ok: true, holds: res.value < pred.value };
      return { ok: true, holds: res.value <= pred.value };
    }
    case "not": {
      const inner = evalStatePredicate(state, pred.clause);
      return inner.ok ? { ok: true, holds: !inner.holds } : inner;
    }
    case "and":
    case "or": {
      let acc = pred.op === "and";
      for (const clause of pred.clauses) {
        const res = evalStatePredicate(state, clause);
        if (!res.ok) return res;
        acc = pred.op === "and" ? acc && res.holds : acc || res.holds;
      }
      return { ok: true, holds: acc };
    }
  }
};

const evalStateProjection = (
  state: S.Json,
  proj: StateProjection
):
  | {
      readonly ok: true;
      readonly value: S.Json;
      readonly canonical: string;
    }
  | { readonly ok: false; readonly reason: string } => {
  if (proj.kind === "root")
    return {
      ok: true,
      value: state,
      canonical: canonicalJsonSignedZero(state),
    };
  if (proj.kind === "path") {
    const res = resolveDotPath(state, proj.path);
    if (!res.found)
      return {
        ok: false,
        reason: `missing projection ${proj.path}: ${res.reason}`,
      };
    return {
      ok: true,
      value: res.value,
      canonical: canonicalJsonSignedZero(res.value),
    };
  }
  const sorted = A.sort(A.dedupe(proj.paths), Order.String);
  const out: Record<string, S.Json> = {};
  for (const p of sorted) {
    const res = resolveDotPath(state, p);
    if (!res.found)
      return { ok: false, reason: `missing projection ${p}: ${res.reason}` };
    out[p] = res.value;
  }
  return { ok: true, value: out, canonical: canonicalJsonSignedZero(out) };
};

const matchesEvent = (event: S.Json, matcher: EventMatcher): boolean => {
  switch (matcher.op) {
    case "eq":
      return (
        canonicalJsonSignedZero(event) ===
        canonicalJsonSignedZero(matcher.value)
      );
    case "field": {
      const res = resolveDotPath(event, matcher.path);
      return (
        res.found &&
        canonicalJsonSignedZero(res.value) ===
          canonicalJsonSignedZero(matcher.value)
      );
    }
    case "and":
      return A.every(matcher.clauses, (c) => matchesEvent(event, c));
    case "or":
      return A.some(matcher.clauses, (c) => matchesEvent(event, c));
  }
};

export const checkLatchedProperty = (
  spec: LatchedProperty
): C.WitnessEnvelope | undefined => {
  if (hasForbiddenProtoKey(spec.initialState))
    return envelope({
      kind: "counterexample",
      seamId: spec.seamId,
      property: "malformed-state",
      input: spec.initialState,
      observed: "prototype-polluting key in initialState",
    });
  if (!isPlainJsonObject(spec.initialState))
    return envelope({
      kind: "counterexample",
      seamId: spec.seamId,
      property: "malformed-state",
      input: spec.initialState,
      observed: "initialState must be a JSON object",
    });
  const initPred = evalStatePredicate(spec.initialState, spec.predicate);
  if (!initPred.ok)
    return envelope({
      kind: "counterexample",
      seamId: spec.seamId,
      property: "malformed-predicate",
      input: spec.initialState,
      observed: initPred.reason,
    });
  let latched:
    | {
        readonly value: S.Json;
        readonly canonical: string;
        readonly latchedAtStep: number;
      }
    | undefined;
  if (initPred.holds) {
    const initProj = evalStateProjection(spec.initialState, spec.projection);
    if (!initProj.ok)
      return envelope({
        kind: "counterexample",
        seamId: spec.seamId,
        property: "missing-projection",
        input: spec.initialState,
        observed: initProj.reason,
      });
    latched = {
      value: initProj.value,
      canonical: initProj.canonical,
      latchedAtStep: -1,
    };
  }
  const prepared: Array<
    | { readonly event: S.Json; readonly holds: false }
    | {
        readonly event: S.Json;
        readonly holds: true;
        readonly proj: {
          readonly value: S.Json;
          readonly canonical: string;
        };
      }
  > = [];
  const validPrefix: Array<S.Json> = [];
  for (let i = 0; i < spec.steps.length; i += 1) {
    const step = spec.steps[i];
    if (step === undefined) break;
    if (hasForbiddenProtoKey(step.event) || hasForbiddenProtoKey(step.state))
      return nonEmptyTrace(
        spec.seamId,
        "malformed-state",
        spec.initialState,
        validPrefix,
        {
          step: i,
          event: step.event,
          reason: "prototype-polluting key in step",
        }
      );
    if (!isPlainJsonObject(step.state))
      return nonEmptyTrace(
        spec.seamId,
        "malformed-state",
        spec.initialState,
        validPrefix,
        {
          step: i,
          event: step.event,
          reason: "step state must be a JSON object",
        }
      );
    const evaluatedPred = evalStatePredicate(step.state, spec.predicate);
    if (!evaluatedPred.ok)
      return nonEmptyTrace(
        spec.seamId,
        "malformed-predicate",
        spec.initialState,
        validPrefix,
        {
          step: i,
          event: step.event,
          reason: evaluatedPred.reason,
        }
      );
    if (evaluatedPred.holds) {
      const evaluatedProj = evalStateProjection(step.state, spec.projection);
      if (!evaluatedProj.ok)
        return nonEmptyTrace(
          spec.seamId,
          "missing-projection",
          spec.initialState,
          validPrefix,
          {
            step: i,
            event: step.event,
            reason: evaluatedProj.reason,
          }
        );
      prepared.push({
        event: step.event,
        holds: true,
        proj: {
          value: evaluatedProj.value,
          canonical: evaluatedProj.canonical,
        },
      });
    } else {
      prepared.push({ event: step.event, holds: false });
    }
    validPrefix.push({ step: i, event: step.event });
  }
  let verifiedPostLatchSteps = 0;
  const prefix: Array<S.Json> = [];
  for (let i = 0; i < prepared.length; i += 1) {
    const step = prepared[i];
    if (step === undefined) break;
    const isReset =
      spec.resetEvent !== undefined &&
      matchesEvent(step.event, spec.resetEvent);
    const predRes = step;
    if (isReset) {
      if (predRes.holds) {
        const projRes = predRes.proj;
        latched = {
          value: projRes.value,
          canonical: projRes.canonical,
          latchedAtStep: i,
        };
      } else {
        latched = undefined;
      }
    } else if (latched !== undefined) {
      if (!predRes.holds)
        return nonEmptyTrace(
          spec.seamId,
          "unlatched-without-reset",
          spec.initialState,
          prefix,
          {
            step: i,
            event: step.event,
            latchedAtStep: latched.latchedAtStep,
            expectedLatched: true,
            observedLatched: false,
          }
        );
      const projRes = predRes.proj;
      if (projRes.canonical !== latched.canonical)
        return nonEmptyTrace(
          spec.seamId,
          "latched-projection-drift",
          spec.initialState,
          prefix,
          {
            step: i,
            event: step.event,
            latchedAtStep: latched.latchedAtStep,
            expected: latched.value,
            observed: projRes.value,
          }
        );
      verifiedPostLatchSteps += 1;
    } else if (predRes.holds) {
      const projRes = predRes.proj;
      latched = {
        value: projRes.value,
        canonical: projRes.canonical,
        latchedAtStep: i,
      };
    }
    prefix.push({ step: i, event: step.event });
  }
  if (verifiedPostLatchSteps === 0)
    return nonEmptyTrace(
      spec.seamId,
      "vacuous-latch-check",
      spec.initialState,
      prefix,
      {
        reason:
          latched === undefined
            ? "latch predicate never held during the trace"
            : "zero post-latch non-reset transitions verified the latched projection",
        verifiedPostLatchSteps,
      }
    );
  return undefined;
};
