import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  closeFormalSuites,
  closeTriggers,
  type FormalSuite,
  helperFiles,
  loadFormalSuites,
  readModules,
  selectPlan,
  type SourceTree,
} from "../select-shards.ts";
import { EMPTY_TRIGGERS } from "./fixtures.fake.ts";
import { importTestOps } from "./helpers.fake.ts";

const { babelSpecifiers, repoTree, slotsOf } = importTestOps;

interface RepoClosure {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly tree: SourceTree;
  readonly modules: ReturnType<typeof readModules>;
  readonly closed: ReadonlyArray<FormalSuite>;
}

const repoClosures = new Map<string, RepoClosure>();

const loadRepoClosure = (repoRoot: string): RepoClosure => {
  const cached = repoClosures.get(repoRoot);
  if (cached !== undefined) return cached;
  const suites = loadFormalSuites(path.join(repoRoot, "specs.json"));
  const tree = repoTree(repoRoot);
  const modules = readModules(helperFiles(tree));
  const closed = closeFormalSuites({ suites, tree, modules });
  const entry: RepoClosure = { suites, tree, modules, closed };
  repoClosures.set(repoRoot, entry);
  return entry;
};

export const testRepoClosureAndHarnesses = (repoRoot: string) =>
  Effect.gen(function* () {
    const { suites, tree, modules, closed } = loadRepoClosure(repoRoot);
    assert.strictEqual(closed.length, suites.length);
    const allSorted = Arr.map(closed, (suite) => suite.path).sort();
    const undeclaredFiles = new Set<string>();
    const declaredByFile = new Map<string, Array<string>>();
    for (const suite of closed) {
      if (suite.closure !== undefined)
        for (const file of suite.closure)
          if (!suite.inputs.has(file)) undeclaredFiles.add(file);
      for (const file of suite.inputs) {
        const paths = declaredByFile.get(file);
        if (paths === undefined) declaredByFile.set(file, [suite.path]);
        else paths.push(suite.path);
      }
    }
    for (const paths of declaredByFile.values()) paths.sort();
    const reached = Arr.filter(
      [...closeTriggers({ triggers: EMPTY_TRIGGERS, suites: closed })],
      (file) => /\.[cm]?[jt]sx?$/u.test(file) && tree.files.has(file)
    );
    const verdict = yield* exhaustive({
      axes: { file: reached },
      prop: ({ file }) =>
        Effect.sync(() => {
          const parsed = modules.get(file);
          if (parsed !== undefined) {
            const source = tree.read(file);
            assert.strictEqual(parsed.error, "", file);
            assert.deepStrictEqual(
              [...parsed.specifiers].sort(),
              babelSpecifiers(file, source),
              file
            );
          }
          const plan = selectPlan({
            files: [file],
            triggers: new Set([file]),
          });
          if (!plan.fullFormal)
            assert.deepStrictEqual(
              slotsOf(file, closed),
              undeclaredFiles.has(file)
                ? allSorted
                : (declaredByFile.get(file) ?? []),
              file
            );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

    const isProduction = (file: string): boolean =>
      /^packages\/(?:cli|core)\/src\//u.test(file) &&
      !/\.(?:test|fake)\./u.test(file);
    for (const { path: suite, inputs, closure = inputs } of closed)
      assert.deepStrictEqual(
        Arr.filter([...closure], isProduction),
        Arr.filter([...inputs], isProduction),
        suite
      );
    for (const file of [
      "packages/core/src/verifier/sandbox.ts",
      "packages/core/src/verifier/index.ts",
    ]) {
      const declared = declaredByFile.get(file) ?? [];
      assert.isAbove(declared.length, 0, file);
      assert.isBelow(declared.length, suites.length / 4, file);
      assert.deepStrictEqual(slotsOf(file, closed), declared, file);
    }

    const harnesses = Arr.filter(reached, (file) =>
      /^packages\/[^/]+\/src\/.*-harness\.fake\.ts$/u.test(file)
    );
    assert.isAbove(harnesses.length, 3);
    for (const harness of harnesses) {
      const undeclared = closeFormalSuites({
        suites: Arr.map(suites, (suite) =>
          suite.inputs.has(harness)
            ? {
                ...suite,
                inputs: new Set(
                  Arr.filter([...suite.inputs], (file) => file !== harness)
                ),
              }
            : suite
        ),
        tree,
        modules,
      });
      const declared = declaredByFile.get(harness) ?? [];
      assert.isAbove(declared.length, 0, harness);
      assert.includeMembers(
        Arr.map(
          Arr.filter(
            undeclared,
            ({ closure }) => closure?.has(harness) === true
          ),
          (suite) => suite.path
        ),
        declared,
        harness
      );
      const { fullFormal } = selectPlan({
        files: [harness],
        triggers: EMPTY_TRIGGERS,
      });
      if (!fullFormal)
        assert.deepStrictEqual(
          slotsOf(harness, undeclared),
          allSorted,
          harness
        );
    }
  });

export const testMixedSpecsAndUndeclared = (repoRoot: string) =>
  Effect.gen(function* () {
    const { suites, closed } = loadRepoClosure(repoRoot);
    const all = Arr.map(suites, (suite) => suite.path).sort();
    const verdict = yield* exhaustive({
      axes: {
        file: [
          "packages/cli/src/index.ts",
          "rust/proofseam-kcheck/tests/arena_boundary.rs",
          "packages/core/src/verifier/lean-ts-conformance/part-01.jsonl",
          "lean/proofseam/sdf.lean",
          "rust/proofseam-core/examples/sdf_eval.rs",
          "packages/core/src/verifier/lean-driver.ts",
          "packages/core/src/contract/contract.mbt.test.ts",
        ],
      },
      prop: ({ file }) =>
        Effect.sync(() => {
          const slots = slotsOf(
            file,
            closed,
            "packages/ops/src/select-shards.mbt.test.ts"
          );
          assert.include(
            slots,
            "packages/cli/src/empty-check.mbt.test.ts",
            file
          );
          assert.deepStrictEqual(slots, all, file);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
