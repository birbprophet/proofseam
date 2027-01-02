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

type Path = ReadonlyArray<string>;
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
const collectNodes = (node: unknown, path: Path, out: Array<Located>): void => {
  out.push({ path, node });
  if (!isObject(node)) return;
  for (const key of Rec.keys(node))
    collectNodes(node[key], [...path, key], out);
};
const nodesOf = (node: unknown, path: Path = []): ReadonlyArray<Located> => {
  const out: Array<Located> = [];
  collectNodes(node, path, out);
  return out;
};
const replaceAtIndex = (
  value: unknown,
  path: Path,
  depth: number,
  next: unknown
): unknown => {
  if (depth >= path.length) return next;
  const key = path[depth];
  if (key === undefined) return next;
  if (Arr.isArray(value)) {
    const index = Number(key);
    const copy: Array<unknown> = [...value];
    if (
      Number.isInteger(index) &&
      index >= 0 &&
      index < copy.length &&
      String(index) === key
    )
      copy[index] = replaceAtIndex(copy[index], path, depth + 1, next);
    return copy;
  }
  const source = isObject(value) ? value : {};
  if (!Rec.has(source, key)) return source;
  return {
    ...source,
    [key]: replaceAtIndex(source[key], path, depth + 1, next),
  };
};
const replaceAt = (value: unknown, path: Path, next: unknown): unknown =>
  replaceAtIndex(value, path, 0, next);
const without = (value: JsonRec, key: string): JsonRec => {
  const copy: Record<string, JsonVal> = {};
  for (const name of Rec.keys(value))
    if (name !== key) copy[name] = value[name];
  return copy;
};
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
const makeSuffixMatcher = (
  tails: ReadonlyArray<string>
): ((joined: string) => boolean) => {
  const suffixes = Arr.map(tails, (tail) => `.${tail}`);
  return (joined: string): boolean => {
    for (let i = 0; i < suffixes.length; i += 1) {
      const suffix = suffixes[i];
      if (suffix !== undefined && Str.endsWith(suffix)(joined)) return true;
    }
    return false;
  };
};
const isFreeText = makeSuffixMatcher(FREE_TEXT);
const isNullable = makeSuffixMatcher(NULLABLE);
export const JUNK = { junk: true };
export const corruptions = ({
  node,
  path,
  joined = `.${Arr.join(path, ".")}`,
}: Located & { readonly joined?: string }): ReadonlyArray<unknown> => {
  if (node === null) return [JUNK];
  if (typeof node === "string")
    return [JUNK, 17, ...(isFreeText(joined) ? [] : ["Junk"])];
  if (typeof node === "number") return [JUNK, -1, 0.5, "0", 1_000_000];
  if (typeof node === "boolean") return [JUNK, "true", null];
  if (Arr.isArray(node)) return [JUNK, "junk", null, [...node, JUNK]];
  if (!isObject(node)) return [];
  const keys = Rec.keys(node);
  return [
    JUNK,
    {},
    "junk",
    ...(isNullable(joined) ? [] : [null]),
    { ...node, junk: true },
    ...Arr.map(keys, (key) => without(node, key)),
    ...Arr.map(keys, (key) => ({ ...node, [key]: JUNK })),
  ];
};
export const isRef = (
  node: unknown
): node is { readonly Deduplicated: number } =>
  isObject(node) && "Deduplicated" in node;

export const kcheckCoreOps = { edit, makeSuffixMatcher, nodesOf, replaceAt };
