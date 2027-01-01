import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import {
  buildSelectOutput,
  closeFormalSuites,
  closeTriggers,
  readModules,
  type RuntimeDependents,
  selectPlan,
} from "../select-shards.ts";
import {
  BASE_FILES,
  makeTree,
  selectShardsRuntimeOps,
} from "./fixtures.fake.ts";

const { makeSuite } = selectShardsRuntimeOps;

export const runReferenceModel = (seed: number) =>
  Effect.gen(function* () {
    const helpers = Arr.makeBy(
      6,
      (i) => `packages/ops/src/h-${String(i)}.fake.ts`
    );
    const variants = Arr.makeBy(7, (i) =>
      i === 0
        ? "export const x = 1;\n"
        : `import "./h-${String(i - 1)}.fake.ts";\n`
    );
    const parsed = readModules(
      Arr.map(
        variants,
        (source, i) => [`variant-${String(i)}.ts`, source] as const
      )
    );
    const verdict = yield* checkTape({
      seed,
      runs: 120,
      gen: (t) => {
        const suiteCount = t.int(2, 6);
        const assetCount = t.int(2, 6);
        const suitePaths = Arr.makeBy(
          suiteCount,
          (i) => `packages/ops/src/gen-${String(i)}.mbt.test.ts`
        );
        const assets = Arr.makeBy(
          assetCount,
          (i) => `rust/proofseam-kcheck/vectors/v-${String(i)}.ndjson`
        );
        const dirPrefix = "apps/web/src/";
        const dirFiles = [`${dirPrefix}a.css`, `${dirPrefix}b.ts`];
        const coversBySuite = Arr.map(suitePaths, () => {
          const count = t.int(0, 2);
          return Arr.makeBy(
            count,
            () => assets[t.int(0, assetCount - 1)] ?? ""
          );
        });
        const directEdges = Arr.makeBy(t.int(0, 4), () => ({
          file: assets[t.int(0, assetCount - 1)] ?? "",
          suite: suitePaths[t.int(0, suiteCount - 1)] ?? "",
        }));
        const ruleSuite = suitePaths[t.int(0, suiteCount - 1)] ?? "";
        const pool = [...suitePaths, ...assets, ...dirFiles];
        const changeCount = t.int(1, 3);
        const changed = Arr.dedupe(
          Arr.makeBy(
            changeCount,
            () => pool[t.int(0, pool.length - 1)] ?? pool[0] ?? ""
          )
        );
        const imports = Arr.map(suitePaths, () => t.int(0, 6));
        const transit = Arr.map(helpers, () => t.int(0, 6));
        const helperChange = helpers[t.int(0, 5)] ?? "";
        return {
          imports,
          transit,
          helperChange,
          suitePaths,
          coversBySuite,
          directEdges,
          ruleSuite,
          dirPrefix,
          changed,
        };
      },
      prop: ({
        imports,
        transit,
        helperChange,
        suitePaths,
        coversBySuite,
        directEdges,
        ruleSuite,
        dirPrefix,
        changed,
      }) =>
        Effect.sync(() => {
          const fileMap = new Map<string, string>(R.toEntries(BASE_FILES));
          const modules = new Map<
            string,
            {
              readonly error: string;
              readonly specifiers: ReadonlyArray<string>;
            }
          >();
          const edges = new Map<string, string>();
          const register = (path: string, index: number) => {
            const source = variants[index];
            const parsedModule = parsed.get(`variant-${String(index)}.ts`);
            assert.isDefined(source);
            assert.isDefined(parsedModule);
            fileMap.set(path, source);
            modules.set(path, parsedModule);
            const target = helpers[index - 1];
            if (target !== undefined) edges.set(path, target);
          };
          for (const [i, path] of suitePaths.entries())
            register(path, imports[i] ?? 0);
          for (const [i, path] of helpers.entries())
            register(path, transit[i] ?? 0);
          for (const e of directEdges) fileMap.set(e.file, "{}\n");
          for (const covers of coversBySuite)
            for (const c of covers) fileMap.set(c, "{}\n");
          fileMap.set(`${dirPrefix}a.css`, "");
          fileMap.set(`${dirPrefix}b.ts`, "export const b = 1;\n");
          const tree = makeTree(R.fromEntries(fileMap));
          const suites = Arr.map(suitePaths, (path, idx) =>
            makeSuite(path, coversBySuite[idx] ?? [])
          );
          const closed = closeFormalSuites({ suites, tree, modules });
          const baseTriggers = new Set(
            Arr.flatMap(closed, (s) => [...s.inputs])
          );
          const triggers = closeTriggers({
            triggers: baseTriggers,
            suites: closed,
          });
          const directMap = new Map<string, Set<string>>();
          for (const { file, suite } of directEdges) {
            const set = directMap.get(file) ?? new Set<string>();
            set.add(suite);
            directMap.set(file, set);
          }
          const ruleDeps = [
            {
              label: "gen-dir",
              match: (file: string) => Str.startsWith(dirPrefix)(file),
              suites: new Set([ruleSuite]),
            },
          ];
          const runtime: RuntimeDependents = {
            direct: directMap,
            rules: ruleDeps,
          };
          for (const changedFiles of [changed, [...changed, helperChange]]) {
            const imported = new Set<string>();
            for (const path of suitePaths) {
              const seen = new Set<string>();
              let current = edges.get(path);
              while (current !== undefined && !seen.has(current)) {
                seen.add(current);
                if (Arr.contains(changedFiles, current)) imported.add(path);
                current = edges.get(current);
              }
            }
            const basePlan = selectPlan({
              files: changedFiles,
              triggers,
              context: { tree },
            });
            const plan = selectPlan({
              files: changedFiles,
              triggers,
              context: { tree, suites: closed, runtimeDependents: runtime },
            });
            const expected = new Set(imported);
            for (const file of changedFiles) {
              if (Str.startsWith(dirPrefix)(file)) expected.add(ruleSuite);
              for (const edge of directEdges)
                if (edge.file === file) expected.add(edge.suite);
              for (const suite of suites)
                if (suite.inputs.has(file)) expected.add(suite.path);
            }
            if (expected.size > 0) {
              assert.include(plan.ids, "formal");
              const out = buildSelectOutput({
                ...plan,
                suites: closed,
                changed: changedFiles,
              });
              const formalEntries = Arr.filter(out.matrix, (m) => m.formal);
              assert.isAbove(formalEntries.length, 0);
              const targetArg = formalEntries[0]?.formal_targets;
              const scoped = formalEntries[0]?.formal_scoped === true;
              if (scoped) {
                const effectiveTargets =
                  targetArg !== undefined
                    ? Str.split(targetArg, " ")
                    : changedFiles;
                const runnerPool = Arr.filter(closed, (s) =>
                  Arr.some(effectiveTargets, (target) => s.inputs.has(target))
                );
                assert.strictEqual(
                  formalEntries[0]?.formal_total,
                  runnerPool.length
                );
                for (const path of expected)
                  assert.isTrue(
                    Arr.some(runnerPool, (s) => s.path === path),
                    path
                  );
              }
            }
            for (const id of basePlan.ids)
              assert.include(plan.ids, id, `lost shard id ${id}`);
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
