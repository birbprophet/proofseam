import * as A from "effect/Array";
import * as R from "effect/Result";
import * as T from "effect/Schema";
import * as Issue from "effect/SchemaIssue";
import * as S from "effect/String";

import { encodeTraceJson } from "../contract/index.ts";
import { readDeclaredFile, refusal, type Section } from "./declared-file.ts";
import { withinNorm } from "./trace-distance.ts";

const wireFloat = (x: unknown): x is number =>
  typeof x === "number" &&
  Number.isFinite(x) &&
  !Object.is(x, -0) &&
  (!Number.isInteger(x) || Number.isSafeInteger(x));
const name = T.String.check(T.isPattern(/^[a-zA-Z][a-zA-Z0-9_]*$/u));
const positive = T.Int.check(T.isBetween({ minimum: 1, maximum: 2147483647 }));
const argv = T.NonEmptyArray(T.String.check(T.isPattern(/^[^\0]*$/u))).check(
  T.makeFilter((args) => S.trim(args[0]) !== "" || "missing executable")
);
const field = T.Struct({
  name,
  type: T.Literals(["u64", "i64", "float", "quaternion", "boolean", "string"]),
  comparator: T.optionalKey(T.Literals(["exact", "abs", "rel", "angle"])),
  epsilon: T.optionalKey(T.Finite),
});
const value = T.Union([
  T.String,
  T.Finite,
  T.Boolean,
  T.Tuple([T.Finite, T.Finite, T.Finite, T.Finite]),
]);
const binding = { name, field: name, value };
const declaration = T.Struct({
  name,
  reference: argv,
  candidate: argv,
  rows: T.Union([positive, T.Struct({ min: positive, max: positive })]),
  timeout_ms: positive,
  max_bytes: positive,
  fields: T.NonEmptyArray(field),
  must_hit: T.NonEmptyArray(
    T.Struct({
      ...binding,
      op: T.optionalKey(T.Literals(["eq", "gte", "lte"])),
    })
  ),
  faults: T.optionalKey(
    T.NonEmptyArray(
      T.Struct({ ...binding, tick: T.Int.check(T.isGreaterThanOrEqualTo(0)) })
    )
  ),
});
export type Declaration = typeof declaration.Type;
export type Field = typeof field.Type;

export const validValue = ({
  f,
  v,
}: {
  readonly f: Field;
  readonly v: unknown;
}): boolean => {
  switch (f.type) {
    case "u64":
    case "i64": {
      if (
        typeof v !== "string" ||
        v.length > 20 ||
        !/^(?:0|-?[1-9][0-9]*)$/u.test(v)
      )
        return false;
      const n = BigInt(v);
      return f.type === "u64"
        ? BigInt.asUintN(64, n) === n
        : BigInt.asIntN(64, n) === n;
    }
    case "quaternion":
      return (
        A.isArray(v) && v.length === 4 && A.every(v, wireFloat) && withinNorm(v)
      );
    case "float":
      return wireFloat(v);
    case "boolean":
    case "string":
      return typeof v === f.type;
  }
};
const comparatorOk = (f: Field) => {
  const mode = f.comparator ?? "exact";
  if (mode === "exact") return f.epsilon === undefined;
  if (f.epsilon === undefined || f.epsilon < 0 || Object.is(f.epsilon, -0))
    return false;
  if (mode === "angle") return f.type === "quaternion" && f.epsilon < Math.PI;
  return f.type === "float" && (mode === "abs" || f.epsilon < 1);
};
const problem = (d: Declaration) => {
  if (typeof d.rows !== "number" && d.rows.min > d.rows.max)
    return "rows: min exceeds max";
  const max = typeof d.rows === "number" ? d.rows : d.rows.max;
  const targets = new Map<string, Set<string>>();
  for (const hit of d.must_hit) {
    if (hit.op !== undefined && hit.op !== "eq") {
      if (
        !A.some(
          d.fields,
          (f) =>
            f.name === hit.field &&
            (f.type === "float" || f.type === "u64" || f.type === "i64")
        )
      )
        return `must_hit: ${hit.op} requires a numeric field for ${hit.name}`;
      continue;
    }
    const values = targets.get(hit.field) ?? new Set<string>();
    values.add(encodeTraceJson(hit.value));
    if (values.size > max)
      return `must_hit: too many distinct targets for ${hit.field}`;
    targets.set(hit.field, values);
  }
  for (const key of ["fields", "must_hit", "faults"] as const) {
    const names = new Set<string>();
    for (const item of d[key] ?? []) {
      if (names.has(item.name)) return `${key}: duplicate ${item.name}`;
      names.add(item.name);
      if ("type" in item) {
        if (
          !comparatorOk(item) ||
          /^(?:constructor|prototype)$/u.test(item.name)
        )
          return `fields: invalid name, type or ${item.comparator ?? "exact"} tolerance for ${item.name}. Exact takes no epsilon, abs requires finite epsilon >= 0, rel requires [0, 1), angle requires [0, pi)`;
      } else {
        const f = A.findFirst(d.fields, (x) => x.name === item.field);
        if (f._tag === "None" || !validValue({ f: f.value, v: item.value }))
          return `${key}: unbound field or invalid value for ${item.name}`;
        if ("tick" in item && typeof item.tick === "number" && item.tick >= max)
          return `faults: unreachable tick for ${item.name}`;
      }
    }
  }
  for (const f of d.fields)
    if (
      f.comparator === "abs" &&
      !A.some(d.faults ?? [], (fault) => fault.field === f.name)
    )
      return `faults: abs field ${f.name} requires a reached and detected fault outside its tolerance`;
  return undefined;
};

const readSection = ({ entries, positions }: Section) =>
  R.gen(function* () {
    if (
      !A.isArray(entries) ||
      entries.length !== positions.length ||
      entries.length === 0
    )
      return yield* R.fail(
        refusal({
          code: "section",
          position: { line: 1, column: 1 },
          reason: "expected [[trace-diff]] declarations",
        })
      );
    const out: Array<Declaration> = [];
    for (const [i, entry] of entries.entries()) {
      const invalid = (key: unknown, reason: string) => {
        const field = typeof key === "string" ? key : "";
        const position = positions[i]?.get(field) ??
          positions[i]?.get("") ?? { line: 1, column: 1 };
        return refusal({
          code: "schema",
          field,
          position,
          reason: `trace-diff[${String(i)}]: ${reason}`,
        });
      };
      const d = yield* R.mapError(
        T.decodeUnknownResult(declaration)(entry, {
          onExcessProperty: "error",
        }),
        (e) =>
          invalid(
            Issue.makeFormatterStandardSchemaV1()(e.issue).issues[0]?.path?.[0],
            e.message
          )
      );
      if (A.some(out, (x) => x.name === d.name))
        return yield* R.fail(invalid("name", `duplicate ${d.name}`));
      const issue = problem(d);
      if (issue !== undefined)
        return yield* R.fail(invalid(S.split(issue, ":")[0], issue));
      out.push(d);
    }
    return out;
  });
const sections = new Map([["trace-diff", readSection]]);
export const readTraceDeclarations = (source: string) =>
  R.gen(function* () {
    const file = yield* readDeclaredFile({ source, sections });
    const traces = file.get("trace-diff");
    if (!traces)
      return yield* R.fail(
        refusal({
          code: "section",
          position: { line: 1, column: 1 },
          reason: "missing [[trace-diff]]",
        })
      );
    return traces;
  });
