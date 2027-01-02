import * as fs from "node:fs";
import * as path from "node:path";

import { parse } from "@babel/parser";
import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as P from "effect/Predicate";
import * as R from "effect/Record";
import * as Str from "effect/String";

import {
  buildSelectOutput,
  closeFormalSuites,
  closeTriggers,
  type FormalSuite,
  helperFiles,
  readModules,
  selectPlan,
  type SourceTree,
} from "../select-shards.ts";
import { EMPTY_TRIGGERS, FIXTURE_TSCONFIG } from "./fixtures.fake.ts";

type ParsedModules = ReturnType<typeof readModules>;
type ParsedModule =
  ParsedModules extends ReadonlyMap<string, infer Value> ? Value : never;

const UTF8_DECODER = new TextDecoder("utf-8", { fatal: true });

const SUITE_ORDER = Order.combine(
  Order.mapInput(Order.flip(Order.Number), (s: FormalSuite) => s.breaks),
  Order.mapInput(Order.String, (s: FormalSuite) => s.path)
);

interface SuiteSlotCache {
  readonly triggers: ReadonlySet<string>;
  readonly ordered: ReadonlyArray<FormalSuite>;
}

const suiteSlotCache = new WeakMap<
  ReadonlyArray<FormalSuite>,
  SuiteSlotCache
>();

const slotCacheOf = (suites: ReadonlyArray<FormalSuite>): SuiteSlotCache => {
  const cached = suiteSlotCache.get(suites);
  if (cached !== undefined) return cached;
  const entry: SuiteSlotCache = {
    triggers: closeTriggers({ triggers: EMPTY_TRIGGERS, suites }),
    ordered: Arr.sort(suites, SUITE_ORDER),
  };
  suiteSlotCache.set(suites, entry);
  return entry;
};

const closeAll = (
  cases: ReadonlyArray<{
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly tree: SourceTree;
  }>
): ReadonlyArray<() => ReadonlyArray<FormalSuite>> => {
  const unique = new Map<string, string>();
  const entries: Array<readonly [file: string, source: string]> = [];
  const caseKeys = Arr.map(cases, ({ tree }) =>
    Arr.map(helperFiles(tree), ([file, source]) => {
      const dedupeKey = `${file}\0${source}`;
      let key = unique.get(dedupeKey);
      if (key === undefined) {
        key = `${entries.length}/${file}`;
        unique.set(dedupeKey, key);
        entries.push([key, source]);
      }
      return [file, key] as const;
    })
  );
  const modules = readModules(entries);
  return Arr.map(cases, ({ suites, tree }, index) => () => {
    const caseModules = new Map<string, ParsedModule>();
    for (const [file, key] of caseKeys[index] ?? []) {
      const parsed = modules.get(key);
      if (parsed !== undefined) caseModules.set(file, parsed);
    }
    return closeFormalSuites({
      suites,
      tree,
      modules: caseModules,
    });
  });
};

const presentIn = (
  suites: ReadonlyArray<FormalSuite> | undefined,
  tree: SourceTree
): ReadonlyArray<string> =>
  Arr.filter([...(suites?.[0]?.closure ?? [])], (file) => tree.files.has(file));

const treeOf = (
  sources: Readonly<Record<string, string>>,
  symlinks: ReadonlyArray<string> = []
): SourceTree => {
  const all = new Map([
    ["tsconfig.json", FIXTURE_TSCONFIG],
    ...R.toEntries(sources),
  ]);
  return {
    files: new Set(all.keys()),
    symlinks: new Set(symlinks),
    read: (file) => {
      const source = all.get(file);
      assert.isDefined(source, file);
      return source;
    },
  };
};

const repoTree = (repoRoot: string): SourceTree => {
  const files = new Set<string>(
    Arr.filter(fs.readdirSync(repoRoot), (name) => Str.includes(".")(name))
  );
  const visit = (dir: string): void => {
    for (const entry of fs.readdirSync(path.join(repoRoot, dir), {
      withFileTypes: true,
    })) {
      const file = `${dir}/${entry.name}`;
      if (entry.isFile()) files.add(file);
      else if (
        entry.isDirectory() &&
        !Arr.contains(["node_modules", "dist"], entry.name)
      )
        visit(file);
    }
  };
  for (const dir of [".github", "apps", "examples", "packages"]) visit(dir);
  const cache = new Map<string, string>();
  return {
    files,
    symlinks: new Set(),
    read: (file) => {
      const cached = cache.get(file);
      if (cached !== undefined) return cached;
      const text = UTF8_DECODER.decode(
        fs.readFileSync(path.join(repoRoot, file))
      );
      cache.set(file, text);
      return text;
    },
  };
};

const NESTED_IMPORT_HINT =
  /\bimport(?:\s|\/\*[\s\S]*?\*\/|\/\/[^\r\n]*)*\(|\b(?:declare|module|namespace)\b/u;

const META_KEYS = new Set([
  "type",
  "loc",
  "start",
  "end",
  "extra",
  "tokens",
  "comments",
]);

const LEAF_TYPES = new Set([
  "StringLiteral",
  "NumericLiteral",
  "BooleanLiteral",
  "NullLiteral",
  "RegExpLiteral",
  "TemplateElement",
  "DirectiveLiteral",
  "TSStringKeyword",
  "TSNumberKeyword",
  "TSBooleanKeyword",
  "TSVoidKeyword",
  "TSUnknownKeyword",
  "TSAnyKeyword",
  "TSUndefinedKeyword",
  "TSNullKeyword",
  "TSNeverKeyword",
]);

const babelSpecifiers = (file: string, source: string): Array<string> => {
  const found = new Set<string>();
  const program = parse(source, {
    sourceType: "module",
    createImportExpressions: true,
    attachComment: false,
    plugins: Str.endsWith("x")(file) ? ["typescript", "jsx"] : ["typescript"],
  }).program;
  if (!NESTED_IMPORT_HINT.test(source)) {
    for (const stmt of program.body)
      if (
        stmt.type === "ImportDeclaration" ||
        stmt.type === "ExportNamedDeclaration" ||
        stmt.type === "ExportAllDeclaration"
      ) {
        const src = stmt.source;
        if (src !== null && src !== undefined) found.add(src.value);
      }
    return [...found].sort();
  }
  const visit = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const child of node)
        if (child !== null && typeof child === "object") visit(child);
      return;
    }
    if (!P.isObject(node)) return;
    const type = P.hasProperty(node, "type") ? node.type : undefined;
    if (typeof type === "string") {
      if (LEAF_TYPES.has(type)) return;
      if (
        Str.startsWith("Import")(type) ||
        Str.startsWith("Export")(type) ||
        Str.startsWith("TSImportType")(type)
      ) {
        const reqKey = type === "TSImportType" ? "argument" : "source";
        const request = P.hasProperty(node, reqKey) ? node[reqKey] : undefined;
        if (
          P.hasProperty(request, "value") &&
          typeof request.value === "string"
        )
          found.add(request.value);
      }
    }
    for (const key in node) {
      if (
        Object.hasOwn(node, key) &&
        !META_KEYS.has(key) &&
        P.hasProperty(node, key)
      ) {
        const child = node[key];
        if (child !== null && typeof child === "object") visit(child);
      }
    }
  };
  visit(program);
  return [...found].sort();
};

const slotsOf = (
  file: string,
  suites: ReadonlyArray<FormalSuite>,
  spec?: string
): ReadonlyArray<string> => {
  const { triggers, ordered } = slotCacheOf(suites);
  const changed =
    spec === undefined
      ? [file]
      : ["specs.json", "packages/ops/src/workflow-lock.ts", file];
  const plan = selectPlan({
    files: changed,
    ...(spec === undefined
      ? {}
      : {
          context: {
            specsAffected: [spec],
            dependents: new Map<string, ReadonlySet<string>>(),
          },
        }),
    triggers,
  });
  assert.include(plan.ids, "formal", file);
  const out = buildSelectOutput({ ...plan, suites, changed });
  const entries = Arr.filter(out.matrix, (entry) => entry.formal);
  if (spec !== undefined) {
    assert.include(out.summary, "full (undeclared dependency)", file);
    for (const entry of entries) {
      assert.isFalse(entry.formal_scoped, file);
      assert.isUndefined(entry.formal_targets, file);
    }
  }
  const targets = Str.split(" ")(entries[0]?.formal_targets ?? file);
  const pool =
    entries[0]?.formal_scoped === true
      ? Arr.filter(ordered, ({ inputs }) =>
          Arr.some(targets, (target) => inputs.has(target))
        )
      : ordered;
  return Arr.flatMap(entries, (entry) => {
    assert.strictEqual(entry.formal_total, pool.length, file);
    return Arr.map(
      Str.split(" ")(entry.formal_slots ?? ""),
      (slot) => pool[Number(slot) - 1]?.path ?? slot
    );
  }).sort();
};

export const importTestOps = {
  babelSpecifiers,
  closeAll,
  presentIn,
  repoTree,
  slotsOf,
  treeOf,
};
