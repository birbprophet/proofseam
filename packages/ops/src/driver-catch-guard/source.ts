import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { scanLean } from "./scan.ts";

export const DRIVER_PATH = "packages/core/src/verifier/lean-driver.ts";
export const DRIVER_PATHS = [
  DRIVER_PATH,
  "packages/core/src/verifier/lean-driver/input-policy.ts",
  "packages/core/src/verifier/lean-driver/universality.ts",
  "packages/core/src/verifier/lean-driver/olean-entries.ts",
  "packages/core/src/verifier/lean-driver/premises.ts",
  "packages/core/src/verifier/lean-driver/driver-main.ts",
  "packages/core/src/verifier/lean-driver/olean-checks.ts",
  "packages/core/src/verifier/lean-driver/vacuity-checks.ts",
] as const;
const DRIVER_EXPORTS = ["DRV_SRC", "OLEAN_INSPECTOR"] as const;

const HOLE = "\u{E000}";

interface Fragment {
  readonly line: number;
  readonly text: string;
}

type AstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | symbol
  | RegExp
  | ((...args: ReadonlyArray<never>) => unknown)
  | ReadonlyArray<AstVal>
  | { readonly [key: string]: AstVal };
export type ComposedRecord = Readonly<Record<string, AstVal>>;

const isRecord = (value: unknown): value is ComposedRecord =>
  typeof value === "object" && value !== null;

const startLine = (node: ComposedRecord): number => {
  const loc = node["loc"];
  const start = isRecord(loc) ? loc["start"] : undefined;
  const line = isRecord(start) ? start["line"] : undefined;
  return typeof line === "number" ? line : 0;
};

const cookedText = (quasi: unknown): string | undefined => {
  const value = isRecord(quasi) ? quasi["value"] : undefined;
  const cooked = isRecord(value) ? value["cooked"] : undefined;
  return typeof cooked === "string" ? cooked : undefined;
};

const templateText = (node: ComposedRecord): string | undefined => {
  const quasis = node["quasis"];
  if (!Arr.isArray(quasis)) return undefined;
  const texts = Arr.map(quasis, cookedText);
  return Arr.every(texts, (text) => text !== undefined)
    ? Arr.join(texts, HOLE)
    : undefined;
};

const collectFragments = (
  root: unknown
): Result.Result<ReadonlyArray<Fragment>, string> => {
  const fragments: Array<Fragment> = [];
  const todo: Array<unknown> = [root];
  while (todo.length > 0) {
    const node = todo.pop();
    if (Arr.isArray(node)) for (const child of node) todo.push(child);
    else if (isRecord(node)) {
      const type = node["type"];
      if (type === "TemplateLiteral") {
        const text = templateText(node);
        if (text === undefined)
          return Result.fail(
            `line ${String(startLine(node))}: unreadable template`
          );
        fragments.push({ line: startLine(node), text });
      }
      for (const [key, child] of Rec.toEntries(node))
        if (key !== "loc") todo.push(child);
    }
  }
  return Result.succeed(fragments);
};

const CACHE_CAP = 32;
const parsedCache = new Map<
  string,
  Result.Result<ReadonlyArray<Fragment>, string>
>();
const scannedCache = new Map<string, ReturnType<typeof scanLean>>();

const cacheGetOr = <V>(
  cache: Map<string, V>,
  key: string,
  compute: () => V
): V => {
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  const value = compute();
  if (cache.size >= CACHE_CAP) {
    const oldest = cache.keys().next().value;
    if (oldest !== undefined) cache.delete(oldest);
  }
  cache.set(key, value);
  return value;
};

const parseFragments = (
  source: string
): Result.Result<ReadonlyArray<Fragment>, string> =>
  cacheGetOr(parsedCache, source, () =>
    Result.flatMap(
      Result.try({
        try: () =>
          parse(source, { sourceType: "module", plugins: ["typescript"] })
            .program,
        catch: (error) => `cannot parse the driver module: ${String(error)}`,
      }),
      collectFragments
    )
  );

const scanFragment = (
  label: string,
  { line, text }: Fragment
): ReadonlyArray<string> => {
  const scanned = cacheGetOr(scannedCache, text, () => scanLean(text));
  if (Result.isFailure(scanned))
    return [`${label} from line ${String(line)}: ${scanned.failure}`];
  return Arr.map(
    scanned.success,
    (finding) =>
      `${label}:${String(line + finding.line - 1)} ${finding.declaration}: ${finding.reason}`
  );
};

const isProgram = (text: unknown): boolean =>
  typeof text === "string" && Str.includes("\ndef main ")(text);

export const auditDriver = (input: {
  readonly source: string;
  readonly sources?: ReadonlyArray<{
    readonly path: string;
    readonly source: string;
  }>;
  readonly composed: ComposedRecord;
}): ReadonlyArray<string> => {
  const fragments = parseFragments(input.source);
  return [
    ...(Result.isFailure(fragments)
      ? [fragments.failure]
      : Arr.flatMap(fragments.success, (fragment) =>
          scanFragment(DRIVER_PATH, fragment)
        )),
    ...Arr.flatMap(input.sources ?? [], ({ path, source }) => {
      const extra = parseFragments(source);
      return Result.isFailure(extra)
        ? [extra.failure]
        : Arr.flatMap(extra.success, (fragment) =>
            scanFragment(path, fragment)
          );
    }),
    ...Arr.flatMap(DRIVER_EXPORTS, (name) =>
      isProgram(input.composed[name]) ? [] : [`${name} is not a Lean program`]
    ),
    ...Arr.flatMap(Rec.toEntries(input.composed), ([name, text]) =>
      typeof text === "string" ? scanFragment(name, { line: 1, text }) : []
    ),
  ];
};

export const guardVerdict = (
  problems: ReadonlyArray<string>
): { readonly exitCode: 0 | 1; readonly text: string } =>
  problems.length === 0
    ? {
        exitCode: 0,
        text: `driver catch guard: every handler in ${DRIVER_PATH} fails closed\n`,
      }
    : {
        exitCode: 1,
        text: `${DRIVER_PATH} can swallow a Lean exception:\n${Arr.join(problems, "\n")}\n`,
      };
