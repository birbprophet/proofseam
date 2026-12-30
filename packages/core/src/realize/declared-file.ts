import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import { parseStrictJson } from "../contract/index.ts";
import { errMsg, isRec } from "./proc.ts";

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
  readonly numbers: ReadonlyArray<NumberToken>;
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
interface NumberToken {
  readonly path: ReadonlyArray<string | number>;
  readonly position: Position;
  readonly literal: string;
}
const parse = (source: string) =>
  Toml.parse(source, {
    unsafeKeyBehaviour: "throw",
    integersAsBigInt: "asNeeded",
    maxDepth: 16,
  });
const scan = (source: string) =>
  R.gen(function* () {
    const raw: Array<Omit<NumberToken, "path">> = [];
    const locations = new Map<string, Array<Map<string, Position>>>();
    const roots = new Map<string, Position>();
    let current = new Map<string, Position>();
    let depth = 0;
    const marked: Array<string> = [];
    for (const [i, line] of S.split(source, /\r?\n/u).entries()) {
      const start = /\S/u.exec(line)?.index ?? -1;
      if (start < 0 || line[start] === "#") {
        marked.push("");
        continue;
      }
      const position = { line: i + 1, column: start + 1 };
      const header = depth === 0 && line[start] === "[";
      let from = 0;
      let text = "";
      for (let j = start; j < line.length;) {
        const c = line[j];
        if (c === "#") break;
        if (c === '"' || c === "'") {
          if (line[j + 1] === c && line[j + 2] === c)
            return yield* R.fail(
              refusal({
                code: "syntax",
                position,
                reason: "expected a single-line string",
              })
            );
          j += 1;
          while (j < line.length && line[j] !== c)
            j += c === '"' && line[j] === "\\" ? 2 : 1;
          j += 1;
          continue;
        }
        if (header) {
          j += 1;
          continue;
        }
        if (c === "=" && depth === 0) {
          const key = Rec.keys(parse(S.slice(0, j)(line) + "=0"))[0] ?? "";
          if (settings.has(key))
            return yield* R.fail(
              refusal({
                code: "setting",
                field: key,
                position,
                reason: `${key} belongs in proofseam.json`,
              })
            );
          if (!roots.has(key)) roots.set(key, position);
          current.set(key, position);
        }
        if (c === "[" || c === "{") depth += 1;
        if (c === "]" || c === "}") depth -= 1;
        if (c === "=" || c === "[" || c === "," || j === start) {
          let k = c === "=" || c === "[" || c === "," ? j + 1 : j;
          while (line[k] === " " || line[k] === "\t") k += 1;
          if (/^[+\-\d]|^(?:nan|inf)\b/u.test(S.slice(k)(line))) {
            let end = k + 1;
            while (end < line.length && !/[\s,\]}#=]/u.test(line[end] ?? ""))
              end += 1;
            const literal = S.replace(
              /^\+/u,
              ""
            )(S.replaceAll("_", "")(S.slice(k, end)(line)));
            text += S.slice(from, k)(line) + String(raw.length);
            raw.push({ literal, position: { line: i + 1, column: k + 1 } });
            from = end;
            j = end;
            continue;
          }
        }
        j += 1;
      }
      if (header) {
        const table = parse(line);
        const key = Rec.keys(table)[0] ?? "";
        if (!roots.has(key)) roots.set(key, position);
        const list = locations.get(key) ?? [];
        if (A.isArray(table[key])) {
          current = new Map([["", position]]);
          list.push(current);
          locations.set(key, list);
        } else current = list.at(-1) ?? new Map<string, Position>();
      }
      marked.push(text + S.slice(from)(line));
    }
    return { tree: parse(A.join(marked, "\n")), raw, locations, roots };
  });

const inspect = (source: string) =>
  R.gen(function* () {
    const parsed = parse(source);
    const { tree, raw, locations, roots } = yield* scan(source);
    const numbers = new Map<string, Array<NumberToken>>();
    const mismatch = refusal({
      code: "syntax",
      reason: "TOML token paths disagree with parsed data",
    });
    const seen = new Set<number>();
    const walk = (
      a: unknown,
      b: unknown,
      path: Array<string | number>
    ): DeclarationError | undefined => {
      if (A.isArray(a)) {
        if (!A.isArray(b) || a.length !== b.length) return mismatch;
        for (const [i, v] of a.entries()) {
          const issue = walk(v, b[i], [...path, i]);
          if (issue) return issue;
        }
      } else if (isRec(a) && !(a instanceof Date)) {
        if (!isRec(b) || Rec.keys(a).length !== Rec.keys(b).length)
          return mismatch;
        for (const key of Rec.keys(a)) {
          const issue = walk(a[key], b[key], [...path, key]);
          if (issue) return issue;
        }
      } else if (
        typeof a === "number" ||
        typeof a === "bigint" ||
        a instanceof Date
      ) {
        if (typeof b !== "number" || seen.has(b)) return mismatch;
        const token = raw[b];
        if (!token) return mismatch;
        seen.add(b);
        const value = parseStrictJson(token.literal);
        const field = String(path.at(-1));
        if (R.isFailure(value) || !Object.is(value.success, a))
          return refusal({
            code: "number",
            field,
            position: token.position,
            reason: `${field}: expected a finite, round-tripping decimal number, got ${token.literal}`,
          });
        const key = String(path[0]);
        const list = numbers.get(key) ?? [];
        list.push({ ...token, path });
        numbers.set(key, list);
      } else if (a !== b) return mismatch;
      return undefined;
    };
    const error = walk(parsed, tree, []);
    if (error || seen.size !== raw.length)
      return yield* R.fail(error ?? mismatch);
    return { parsed, numbers, locations, roots };
  });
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
    const inspected = yield* R.try({
      try: () => inspect(source),
      catch: (e) =>
        refusal({
          code: "syntax",
          reason: errMsg(e),
          ...(e instanceof Toml.TomlError
            ? { position: { line: e.line, column: e.column } }
            : {}),
        }),
    });
    const { parsed, numbers, locations, roots } = yield* inspected;
    const out = new Map<string, T>();
    for (const key of roots.keys()) {
      if (Rec.has(parsed, key) && !sections.has(key))
        return yield* R.fail(
          refusal({
            code: settings.has(key) ? "setting" : "section",
            field: key,
            position: roots.get(key) ?? { line: 1, column: 1 },
            reason: settings.has(key)
              ? `${key} belongs in proofseam.json`
              : `unknown section ${key}`,
          })
        );
    }
    for (const key of Rec.keys(parsed)) {
      const read = sections.get(key);
      if (!read)
        return yield* R.fail(
          refusal({
            code: "section",
            field: key,
            reason: `unknown section ${key}`,
          })
        );
      out.set(
        key,
        yield* read({
          entries: parsed[key],
          positions: locations.get(key) ?? [],
          numbers: numbers.get(key) ?? [],
        })
      );
    }
    return out;
  });
