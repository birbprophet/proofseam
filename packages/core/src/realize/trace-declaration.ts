import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as T from "effect/Schema";
import * as Issue from "effect/SchemaIssue";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import { encodeTraceJson } from "../contract/index.ts";
import { errMsg } from "./proc.ts";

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
  must_hit: T.NonEmptyArray(T.Struct(binding)),
  faults: T.optionalKey(
    T.NonEmptyArray(
      T.Struct({ ...binding, tick: T.Int.check(T.isGreaterThanOrEqualTo(0)) })
    )
  ),
});
export type Declaration = typeof declaration.Type;
export type Field = typeof field.Type;
export const normTolerance = 1e-6;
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
        A.isArray(v) &&
        v.length === 4 &&
        A.every(v, wireFloat) &&
        Math.abs(Math.hypot(...v) - 1) <= normTolerance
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
  return f.type === "float" && f.epsilon < 1;
};
const problem = (d: Declaration) => {
  if (typeof d.rows !== "number" && d.rows.min > d.rows.max)
    return "rows: min exceeds max";
  const max = typeof d.rows === "number" ? d.rows : d.rows.max;
  const targets = new Map<string, Set<string>>();
  for (const hit of d.must_hit) {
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
          return `fields: invalid name or tolerance for ${item.name}`;
      } else {
        const f = A.findFirst(d.fields, (x) => x.name === item.field);
        if (f._tag === "None" || !validValue({ f: f.value, v: item.value }))
          return `${key}: unbound field or invalid value for ${item.name}`;
        if ("tick" in item && typeof item.tick === "number" && item.tick >= max)
          return `faults: unreachable tick for ${item.name}`;
      }
    }
  }
  return undefined;
};

export const readTraceDeclarations = (source: string) =>
  R.gen(function* () {
    const parsed = yield* R.try({
      try: () =>
        Toml.parse(source, {
          unsafeKeyBehaviour: "throw",
          integersAsBigInt: "asNeeded",
          maxDepth: 16,
        }),
      catch: (e) => `proofseam.toml: ${errMsg(e)}`,
    });
    const lines = S.split(source, "\n");
    const headers: Array<number> = [];
    const positions = new Map<string, number>();
    for (const [i, line] of lines.entries()) {
      const s = S.trim(line);
      if (S.startsWith("#")(s) || s === "") continue;
      if (/^\[\[trace-diff\]\]\s*(?:#.*)?$/u.test(s)) headers.push(i + 1);
      else if (
        headers.length === 0 ||
        S.includes('"""')(s) ||
        S.includes("'''")(s) ||
        S.startsWith("[[")(s)
      )
        return yield* R.fail(
          `proofseam.toml:${String(i + 1)}: expected [[trace-diff]] or a declaration assignment`
        );
      const key = /^([a-zA-Z0-9_-]+)\s*=/u.exec(s)?.[1];
      if (key !== undefined)
        positions.set(`${String(headers.length - 1)}.${key}`, i + 1);
    }
    const raw = parsed["trace-diff"];
    if (
      Rec.keys(parsed).length !== 1 ||
      !A.isArray(raw) ||
      headers.length === 0 ||
      headers.length !== raw.length
    )
      return yield* R.fail(
        "proofseam.toml:1: expected [[trace-diff]] declarations"
      );
    const out: Array<Declaration> = [];
    for (const [i, entry] of raw.entries()) {
      const at = (key: unknown) => {
        const line =
          typeof key === "string"
            ? positions.get(`${String(i)}.${key}`)
            : undefined;
        return `proofseam.toml:${String(line ?? headers[i])}: trace-diff[${String(i)}]`;
      };
      const d = yield* R.mapError(
        T.decodeUnknownResult(declaration)(entry, {
          onExcessProperty: "error",
        }),
        (e) =>
          `${at(Issue.makeFormatterStandardSchemaV1()(e.issue).issues[0]?.path?.[0])}: ${e.message}`
      );
      if (A.some(out, (x) => x.name === d.name))
        return yield* R.fail(`${at("name")}: duplicate ${d.name}`);
      const issue = problem(d);
      if (issue !== undefined)
        return yield* R.fail(`${at(S.split(issue, ":")[0])}: ${issue}`);
      out.push(d);
    }
    return out;
  });
