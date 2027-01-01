import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import * as M from "../kcheck-optimize-gate/realize.ts";

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
export const SOURCES = M.readPureSources(ROOT);
export const CONTRACT = M.KCHECK_REALIZE_CONTRACT;
export const CLAIMED = [...CONTRACT.translated, ...CONTRACT.extractedOnly];
export const MODULES = [...M.PURE_MODULES, ...M.SUPPORT_MODULES] as const;
export const CRATE = "proofseam_kcheck_core";

export const FUNCTIONS = M.sourceFunctions(SOURCES);
export type SourceFn = (typeof FUNCTIONS)[number];
export const LEAN_NAMES = new Map(
  Arr.map(FUNCTIONS, (fn) => [
    fn.key,
    CONTRACT.leanNames[fn.key] ?? fn.leanName ?? "",
  ])
);

export const failing = (report: M.RealizeReport): ReadonlyArray<string> =>
  Arr.map(
    Arr.filter(report.checks, (c) => !c.ok),
    (c) => c.name
  );
const edit = (module: string, change: (source: string) => string) =>
  new Map([...SOURCES, [module, change(SOURCES.get(module) ?? "")] as const]);

export type Path = ReadonlyArray<string>;
export interface Located {
  readonly path: Path;
  readonly node: unknown;
}
type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };
type JsonRec = Readonly<Record<string, JsonVal>>;

export const isObject = (value: unknown): value is JsonRec =>
  typeof value === "object" && value !== null;
const nodesOf = (node: unknown, path: Path = []): ReadonlyArray<Located> => [
  { path, node },
  ...(isObject(node)
    ? Arr.flatMap(Rec.toEntries(node), ([key, child]) =>
        nodesOf(child, [...path, key])
      )
    : []),
];
const replaceAt = (value: unknown, path: Path, next: unknown): unknown => {
  const [key, ...rest] = path;
  if (key === undefined) return next;
  if (Arr.isArray(value))
    return Arr.map(value, (child: unknown, i) =>
      String(i) === key ? replaceAt(child, rest, next) : child
    );
  return Rec.fromEntries(
    Arr.map(
      Rec.toEntries(isObject(value) ? value : {}),
      ([name, child]) =>
        [name, name === key ? replaceAt(child, rest, next) : child] as const
    )
  );
};
const without = (value: JsonRec, key: string) =>
  Rec.fromEntries(Arr.filter(Rec.toEntries(value), ([name]) => name !== key));
export const NULLABLE = [
  "generated_from_span",
  "vtable",
  "drop_flag_for",
  "trait_clauses.0.span",
  "trait_clauses.1.span",
  "BuiltinOrAuto.types.0",
  "Array.2",
  "Slice.1",
  "kind.Ref.1",
] as const;
export const FREE_TEXT = ["name", "Str", "comments_before.0", "1.0"] as const;
const endsWithAny = (path: Path, tails: ReadonlyArray<string>): boolean =>
  Arr.some(tails, (tail) =>
    Str.endsWith(`.${tail}`)(`.${Arr.join(path, ".")}`)
  );
export const JUNK = { junk: true };
const corruptions = ({ node, path }: Located): ReadonlyArray<unknown> => {
  if (node === null) return [JUNK];
  if (typeof node === "string")
    return [JUNK, 17, ...(endsWithAny(path, FREE_TEXT) ? [] : ["Junk"])];
  if (typeof node === "number") return [JUNK, -1, 0.5, "0", 1_000_000];
  if (typeof node === "boolean") return [JUNK, "true", null];
  if (Arr.isArray(node)) return [JUNK, "junk", null, [...node, JUNK]];
  if (!isObject(node)) return [];
  return [
    JUNK,
    {},
    "junk",
    ...(endsWithAny(path, NULLABLE) ? [] : [null]),
    { ...node, junk: true },
    ...Arr.map(Rec.keys(node), (key) => without(node, key)),
    ...Arr.map(Rec.keys(node), (key) => ({ ...node, [key]: JUNK })),
  ];
};
export const isRef = (
  node: unknown
): node is { readonly Deduplicated: number } =>
  isObject(node) && "Deduplicated" in node;
export const corruptedAt = (body: unknown) => (located: Located) =>
  Arr.map(corruptions(located), (next) => ({
    path: located.path,
    next,
    body: replaceAt(body, located.path, next),
  }));

export const kcheckCoreOps = { edit, endsWithAny, nodesOf, replaceAt };
