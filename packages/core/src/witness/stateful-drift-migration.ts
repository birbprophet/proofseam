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

import * as C from "../contract/index.ts";

interface Migration<A, B> {
  readonly seamId: string;
  readonly v1: S.Codec<A, S.Json>;
  readonly v2: S.Codec<B, S.Json>;
  readonly migrate?: (state: A) => B;
  readonly invariant: (state: B) => boolean;
  readonly preserves?: (before: A, after: B) => boolean;
}

export const envelope = (input: C.WitnessEnvelopeInput) =>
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

export const driftTraceOps = {
  nonEmptyTrace: (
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
  },
};
