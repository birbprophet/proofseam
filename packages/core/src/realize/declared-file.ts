import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import { parseStrictJson } from "../contract/index.ts";
import { errMsg } from "./proc.ts";

export interface DeclarationError {
  readonly code:
    | "syntax"
    | "section"
    | "setting"
    | "number"
    | "schema"
    | "producer"
    | "output"
    | "framing"
    | "row"
    | "coverage"
    | "fault";
  readonly reason: string;
  readonly message: string;
  readonly side?: "reference" | "candidate";
  readonly field?: string;
  readonly position?: { readonly line: number; readonly column: number };
}
export const refusal = (
  e: Omit<DeclarationError, "message">
): DeclarationError => {
  const at =
    e.position === undefined
      ? ""
      : `${e.side ?? "proofseam.toml"}:${String(e.position.line)}:${String(e.position.column)}: `;
  return { ...e, message: at + e.reason };
};

type Position = NonNullable<DeclarationError["position"]>;
export interface Section {
  readonly entries: unknown;
  readonly positions: ReadonlyArray<ReadonlyMap<string, Position>>;
}
const settings = new Set([
  "version",
  "mode",
  "witness",
  "realize",
  "verifier",
  "gates",
  "contractLocks",
  "traceChecks",
]);
const integral = new Set([
  "rows",
  "min",
  "max",
  "tick",
  "timeout_ms",
  "max_bytes",
]);
const tokens =
  /#.*|"""|'''|"(?:[^"\\]|\\.)*"|'[^']*'|[[\]{},=.]|[^\s#[\]{}=,"']+/gu;
const keyOf = (token: string) => {
  if (!/^["']/u.test(token)) return token;
  const parsed = R.try(() => Toml.parse(`key=${token}`));
  return R.isSuccess(parsed) && typeof parsed.success["key"] === "string"
    ? parsed.success["key"]
    : token;
};
const checkNumber = (token: string, integer: boolean) => {
  const literal = S.replace(/^\+/u, "")(S.replaceAll("_", "")(token));
  if (integer && !/^-?\d+$/u.test(literal)) return "expected an integer token";
  const decoded = parseStrictJson(literal);
  if (R.isFailure(decoded) || typeof decoded.success !== "number")
    return "expected a finite, round-tripping decimal number";
  const actual = R.try(() => Toml.parse(`n=${token}`)["n"]);
  return R.isSuccess(actual) && Object.is(actual.success, decoded.success)
    ? undefined
    : "inexact TOML number";
};

export const readDeclaredFile = <T>({
  source,
  sections,
}: {
  readonly source: string;
  readonly sections: ReadonlyMap<
    string,
    (section: Section) => R.Result<T, DeclarationError>
  >;
}) =>
  R.gen(function* () {
    const locations = new Map<string, Array<Map<string, Position>>>();
    let positions = new Map<string, Position>();
    let field = "";
    let depth = 0;
    for (const [i, line] of S.split(source, /\r?\n/u).entries()) {
      const parts = A.fromIterable(S.matchAll(line, tokens));
      const header = depth === 0 && parts[0]?.[0] === "[";
      for (const [j, match] of parts.entries()) {
        const token = match[0];
        const position = { line: i + 1, column: (match.index ?? 0) + 1 };
        if (S.startsWith("#")(token)) break;
        if (token === '"""' || token === "'''")
          return yield* R.fail(
            refusal({
              code: "syntax",
              position,
              reason: "expected a single-line string",
            })
          );
        if (header) {
          if (j === (parts[1]?.[0] === "[" ? 2 : 1)) {
            const key = keyOf(token);
            const root = S.split(key, ".")[0];
            if (root !== key && settings.has(root))
              return yield* R.fail(
                refusal({
                  code: "setting",
                  field: root,
                  position,
                  reason: `${root} belongs in proofseam.json`,
                })
              );
            if (!sections.has(key))
              return yield* R.fail(
                refusal({
                  code: settings.has(key) ? "setting" : "section",
                  position,
                  field: key,
                  reason: settings.has(key)
                    ? `${key} belongs in proofseam.json`
                    : `unknown section ${key}`,
                })
              );
            positions = new Map([["", position]]);
            const list = locations.get(key) ?? [];
            list.push(positions);
            locations.set(key, list);
          }
          continue;
        }
        if (token === "[" || token === "{") depth += 1;
        if (token === "]" || token === "}") depth -= 1;
        if (parts[j + 1]?.[0] === "=") {
          field = keyOf(token);
          const root = S.split(field, ".")[0];
          if (depth === 0 && settings.has(root)) field = root;
          const leaf = S.split(field, ".").at(-1) ?? field;
          if (integral.has(leaf)) field = leaf;
          if (depth === 0) {
            if (settings.has(field))
              return yield* R.fail(
                refusal({
                  code: "setting",
                  field,
                  position,
                  reason: `${field} belongs in proofseam.json`,
                })
              );
            positions.set(field, position);
          }
        } else if (/^[+\-\d]|^(?:nan|inf)$/u.test(token)) {
          const reason = checkNumber(token, integral.has(field));
          if (reason !== undefined)
            return yield* R.fail(
              refusal({
                code: "number",
                position,
                field,
                reason: `${field}: ${reason}, got ${token}`,
              })
            );
        }
      }
    }
    const parsed = yield* R.try({
      try: () =>
        Toml.parse(source, {
          unsafeKeyBehaviour: "throw",
          integersAsBigInt: "asNeeded",
          maxDepth: 16,
        }),
      catch: (e) =>
        refusal({
          code: "syntax",
          reason: errMsg(e),
          ...(e instanceof Toml.TomlError
            ? { position: { line: e.line, column: e.column } }
            : {}),
        }),
    });
    const out = new Map<string, T>();
    for (const key of Rec.keys(parsed)) {
      const read = sections.get(key);
      if (!read)
        return yield* R.fail(
          refusal({
            code: "section",
            field: key,
            position: positions.get(key) ?? { line: 1, column: 1 },
            reason: `unknown section ${key}`,
          })
        );
      out.set(
        key,
        yield* read({
          entries: parsed[key],
          positions: locations.get(key) ?? [],
        })
      );
    }
    return out;
  });
