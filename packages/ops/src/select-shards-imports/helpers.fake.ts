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

const closeAll = (
  cases: ReadonlyArray<{
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly tree: SourceTree;
  }>
): ReadonlyArray<() => ReadonlyArray<FormalSuite>> => {
  const modules = readModules(
    Arr.flatMap(cases, ({ tree }, index) =>
      Arr.map(
        helperFiles(tree),
        ([file, source]) => [`${index}/${file}`, source] as const
      )
    )
  );
  return Arr.map(
    cases,
    ({ suites, tree }, index) =>
      () =>
        closeFormalSuites({
          suites,
          tree,
          modules: new Map(
            Arr.flatMap([...modules], ([key, parsed]) =>
              Str.startsWith(`${index}/`)(key)
                ? [[Str.slice(`${index}/`.length)(key), parsed] as const]
                : []
            )
          ),
        })
  );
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
  return {
    files,
    symlinks: new Set(),
    read: (file) =>
      new TextDecoder("utf-8", { fatal: true }).decode(
        fs.readFileSync(path.join(repoRoot, file))
      ),
  };
};

const babelSpecifiers = (file: string, source: string): Array<string> => {
  const found = new Set<string>();
  const visit = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const child of node) visit(child);
      return;
    }
    if (!P.isObject(node)) return;
    const type = P.hasProperty(node, "type") ? node.type : undefined;
    const key = type === "TSImportType" ? "argument" : "source";
    const request = P.hasProperty(node, key) ? node[key] : undefined;
    if (
      typeof type === "string" &&
      /^(?:Import|Export|TSImportType)/u.test(type) &&
      P.hasProperty(request, "value") &&
      typeof request.value === "string"
    )
      found.add(request.value);
    for (const [key, child] of R.toEntries(node)) {
      if (
        key === "loc" ||
        key === "start" ||
        key === "end" ||
        key === "extra" ||
        key === "tokens" ||
        key === "comments"
      )
        continue;
      visit(child);
    }
  };
  visit(
    parse(source, {
      sourceType: "module",
      createImportExpressions: true,
      plugins: Str.endsWith("x")(file) ? ["typescript", "jsx"] : ["typescript"],
    }).program
  );
  return [...found].sort();
};

const slotsOf = (
  file: string,
  suites: ReadonlyArray<FormalSuite>,
  spec?: string
): ReadonlyArray<string> => {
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
    triggers: closeTriggers({ triggers: EMPTY_TRIGGERS, suites }),
  });
  assert.include(plan.ids, "formal", file);
  const out = buildSelectOutput({ ...plan, suites, changed });
  const ordered = Arr.sort(
    suites,
    Order.combine(
      Order.mapInput(Order.flip(Order.Number), (s: FormalSuite) => s.breaks),
      Order.mapInput(Order.String, (s: FormalSuite) => s.path)
    )
  );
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
