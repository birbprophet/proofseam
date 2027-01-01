import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import { loadSpecsManifest, selectFormalTargets } from "@milkenjoyer/formal";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  ALL_SHARDS,
  allLeanModules,
  buildReverseImports,
  buildSelectOutput,
  CORE_SHARD_COUNT,
  coreMbtFiles,
  diffSpecsJson,
  DOGFOOD_SHARD_COUNT,
  type FormalSuite,
  formalSuiteSeconds,
  leanReverseClosure,
  loadSpecsTriggers,
  MAX_CONCURRENT_JOBS,
  MAX_FORMAL_SHARDS,
  packCoreShards,
  packDogfoodShards,
  readProductionModules,
  SCOPED_FORMAL_SHARD_TARGET_SECONDS,
  type SelectPlan,
  selectPlan,
} from "../select-shards.ts";
import { selectShardOps } from "./assertions.fake.ts";
import { REPO_ROOT, SUITES } from "./fixtures.fake.ts";

const { assertFullFormalShards, outputOf } = selectShardOps;

export const buildRepoScopeContext = () =>
  Effect.gen(function* () {
    const walk = (dir: string): Array<string> =>
      Arr.flatMap(
        fs.readdirSync(path.join(REPO_ROOT, dir), { withFileTypes: true }),
        (entry) => {
          const rel = `${dir}/${entry.name}`;
          if (entry.isDirectory())
            return entry.name === "node_modules" || entry.name === "dist"
              ? []
              : walk(rel);
          return [rel];
        }
      );
    const files = new Set<string>([
      "tsconfig.json",
      "specs.json",
      "package.json",
      "packages/core/package.json",
      "packages/cli/package.json",
      "packages/ops/package.json",
      ...Arr.flatMap(
        [
          "packages/core/src",
          "packages/cli/src",
          "packages/ops/src",
          "lean/proofseam",
        ],
        walk
      ),
    ]);
    const tree = {
      files,
      symlinks: new Set<string>(),
      read: (file: string) =>
        fs.readFileSync(path.join(REPO_ROOT, file), "utf8"),
    };
    const pkgSources = Arr.map(
      Arr.filter(
        [...files],
        (file) =>
          /\.[cm]?[jt]sx?$/u.test(file) &&
          /^packages\/(?:core|cli|ops)\/src\//u.test(file) &&
          !Str.startsWith("packages/ops/src/fixtures/")(file)
      ),
      (file) => [file, tree.read(file)] as const
    );
    const dependents = buildReverseImports({
      tree,
      modules: readProductionModules(pkgSources),
    });
    const coreCandidates = coreMbtFiles(tree);
    const leanModules = allLeanModules(tree);
    const triggers = loadSpecsTriggers(path.join(REPO_ROOT, "specs.json"));
    const ctx = { tree, dependents, coreCandidates, leanModules };
    const manifest = yield* loadSpecsManifest(
      path.join(REPO_ROOT, "specs.json")
    );
    const specsRepo = {
      root: REPO_ROOT,
      tracked: [],
      file: manifest.file,
      manifestFiles: manifest.files,
      spockSpecs: [],
      decodeErrors: [],
    };
    const assertFormalMatrixCovers = (
      plan: SelectPlan,
      changedFiles: ReadonlyArray<string>,
      expectedSuites: ReadonlyArray<string>,
      label: string
    ) => {
      const out = buildSelectOutput({
        ...plan,
        suites: SUITES,
        changed: changedFiles,
        coreCandidates,
        leanModules,
      });
      const formalEntries = Arr.filter(out.matrix, (entry) => entry.formal);
      assert.isAbove(formalEntries.length, 0, label);
      const orderedAll = Arr.sort(
        SUITES,
        Order.combine(
          Order.mapInput(
            Order.flip(Order.Number),
            (s: FormalSuite) => s.breaks
          ),
          Order.mapInput(Order.String, (s: FormalSuite) => s.path)
        )
      );
      const first = formalEntries[0];
      assert.isDefined(first, label);
      if (first.formal_scoped === true) {
        const targetArg = first.formal_targets ?? "";
        assert.isTrue(Str.isNonEmpty(targetArg), label);
        const targetList = Str.split(" ")(targetArg);
        const runnerSelected = selectFormalTargets(specsRepo, {
          changed: targetList,
        });
        assert.isFalse(runnerSelected.all, label);
        assert.isFalse(runnerSelected.fallbackToAll, label);
        const pool = Arr.filter(orderedAll, (s) =>
          Arr.contains(runnerSelected.mbt, s.path)
        );
        const covered = Arr.flatMap(formalEntries, (entry) => {
          assert.strictEqual(entry.formal_scoped, true, label);
          assert.strictEqual(entry.formal_targets, targetArg, label);
          assert.strictEqual(entry.formal_total, pool.length, label);
          return Arr.map(
            Str.split(" ")(entry.formal_slots ?? ""),
            (slot) => pool[Number(slot) - 1]?.path ?? slot
          );
        });
        assert.strictEqual(covered.length, pool.length, label);
        const coveredSorted = Arr.sort(covered, Order.String);
        for (const suite of expectedSuites)
          assert.include(coveredSorted, suite, label);
      } else {
        const covered = Arr.flatMap(formalEntries, (entry) => {
          assert.strictEqual(entry.formal_scoped, false, label);
          assert.isUndefined(entry.formal_targets, label);
          assert.strictEqual(entry.formal_total, orderedAll.length, label);
          return Arr.map(
            Str.split(" ")(entry.formal_slots ?? ""),
            (slot) => orderedAll[Number(slot) - 1]?.path ?? slot
          );
        });
        assert.strictEqual(covered.length, orderedAll.length, label);
        assert.deepStrictEqual(
          Arr.sort(covered, Order.String),
          Arr.sort(
            Arr.map(orderedAll, (s) => s.path),
            Order.String
          ),
          label
        );
      }
    };
    return {
      files,
      tree,
      dependents,
      coreCandidates,
      leanModules,
      triggers,
      ctx,
      specsRepo,
      assertFormalMatrixCovers,
    };
  });

export type RepoScopeContext = Effect.Success<
  ReturnType<typeof buildRepoScopeContext>
>;

export const checkSpecsDiffAndPacking = ({
  tree,
  coreCandidates,
  leanModules,
  triggers,
}: RepoScopeContext) =>
  Effect.gen(function* () {
    const baseSpecs = JSON.stringify({
      critical: ["packages/core/src/index.ts"],
      specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
      mbt: {
        "packages/core/src/a.mbt.test.ts": {
          covers: ["packages/core/src/a.ts"],
          breaks: [
            { file: "packages/core/src/a.ts", find: "1", replace: "2" },
          ],
        },
        "packages/core/src/b.mbt.test.ts": {
          covers: ["packages/core/src/b.ts"],
          breaks: [
            { file: "packages/core/src/b.ts", find: "x", replace: "y" },
          ],
        },
      },
    });
    const addedBreak = JSON.stringify({
      critical: ["packages/core/src/index.ts"],
      specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
      mbt: {
        "packages/core/src/a.mbt.test.ts": {
          covers: ["packages/core/src/a.ts"],
          breaks: [
            {
              file: "packages/core/src/a.ts",
              find: "1",
              replace: "2",
              killedBy: "a",
            },
            { file: "packages/core/src/a.ts", find: "3", replace: "4" },
          ],
        },
        "packages/core/src/b.mbt.test.ts": {
          covers: ["packages/core/src/b.ts"],
          breaks: [
            { file: "packages/core/src/b.ts", find: "x", replace: "y" },
          ],
        },
      },
    });
    assert.deepStrictEqual(
      diffSpecsJson({ baseRaw: baseSpecs, headRaw: addedBreak }),
      {
        affectedSuites: ["packages/core/src/a.mbt.test.ts"],
      }
    );
    const addedSuite = JSON.stringify({
      critical: ["packages/core/src/index.ts"],
      specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
      mbt: {
        "packages/core/src/a.mbt.test.ts": {
          covers: ["packages/core/src/a.ts"],
          breaks: [
            { file: "packages/core/src/a.ts", find: "1", replace: "2" },
          ],
        },
        "packages/core/src/b.mbt.test.ts": {
          covers: ["packages/core/src/b.ts"],
          breaks: [
            { file: "packages/core/src/b.ts", find: "x", replace: "y" },
          ],
        },
        "packages/core/src/c.mbt.test.ts": {
          covers: ["packages/core/src/c.ts"],
        },
      },
    });
    assert.deepStrictEqual(
      diffSpecsJson({ baseRaw: baseSpecs, headRaw: addedSuite }),
      {
        affectedSuites: ["packages/core/src/c.mbt.test.ts"],
      }
    );
    const unsafeSpecs = [
      baseSpecs,
      "{",
      JSON.stringify({ critical: ["other.ts"], specs: {}, mbt: {} }),
      Str.replace(
        '{"file":"packages/core/src/b.ts","find":"x","replace":"y"}',
        ""
      )(addedBreak),
      JSON.stringify({
        critical: ["packages/core/src/index.ts"],
        specs: { "formal/a.spock": { covers: ["docs/b.md"] } },
        mbt: {
          "packages/core/src/a.mbt.test.ts": {
            covers: ["packages/core/src/a.ts"],
            breaks: [
              { file: "packages/core/src/a.ts", find: "1", replace: "2" },
            ],
          },
          "packages/core/src/b.mbt.test.ts": {
            covers: ["packages/core/src/b.ts"],
            breaks: [
              { file: "packages/core/src/b.ts", find: "x", replace: "y" },
            ],
          },
        },
      }),
      JSON.stringify({
        critical: ["packages/core/src/index.ts"],
        specs: { "formal/a.spock": { covers: ["docs/a.md"] } },
        mbt: {
          "packages/core/src/a.mbt.test.ts": {
            covers: ["packages/core/src/a.ts"],
            breaks: [
              { file: "packages/core/src/a.ts", find: "1", replace: "2" },
            ],
          },
        },
      }),
    ];
    const badSpecsVerdict = yield* exhaustive({
      axes: { bad: unsafeSpecs },
      prop: ({ bad }) =>
        Effect.sync(() => {
          assert.isUndefined(
            diffSpecsJson({ baseRaw: baseSpecs, headRaw: bad }),
            bad
          );
        }),
    });
    assert.strictEqual(
      badSpecsVerdict._tag,
      "Passed",
      JSON.stringify(badSpecsVerdict)
    );

    const fullCore = packCoreShards({
      files: coreCandidates,
      maxShards: CORE_SHARD_COUNT,
    });
    assert.strictEqual(fullCore.length, CORE_SHARD_COUNT);
    assert.deepStrictEqual(
      Arr.sort(
        Arr.flatMap(fullCore, (s) => [...s.files]),
        Order.String
      ),
      [...coreCandidates]
    );
    const coreTimes = Arr.map(fullCore, (s) => s.seconds);
    const maxTime = Arr.reduce(coreTimes, 0, (a, b) => (b > a ? b : a));
    const minTime = Arr.reduce(coreTimes, maxTime, (a, b) => (b < a ? b : a));
    assert.isAtMost(maxTime - minTime, 15);

    const fullDog = packDogfoodShards({
      modules: leanModules,
      maxShards: DOGFOOD_SHARD_COUNT,
    });
    assert.strictEqual(fullDog.length, DOGFOOD_SHARD_COUNT);
    assert.strictEqual(Arr.filter(fullDog, (s) => s.extras).length, 1);
    const extrasShard = Option.getOrUndefined(
      Arr.findFirst(fullDog, (s) => s.extras)
    );
    assert.isDefined(extrasShard);
    assert.isFalse(
      Arr.some(
        extrasShard.modules,
        (m) =>
          m === "proofseam.tsconformance" ||
          m === "proofseam.kcheck.conformance"
      )
    );
    const full = buildSelectOutput({
      ids: ALL_SHARDS,
      fullFormal: true,
      changed: [],
      suites: SUITES,
      coreCandidates,
      leanModules,
    });
    assertFullFormalShards(full, "full matrix");
    assert.strictEqual(Arr.filter(full.matrix, (job) => job.lean).length, 1);
    assert.strictEqual(
      Arr.filter(full.matrix, (job) => job.core_mbt).length,
      CORE_SHARD_COUNT
    );
    assert.strictEqual(
      Arr.filter(full.matrix, (job) => job.dogfood).length,
      DOGFOOD_SHARD_COUNT
    );
    assert.strictEqual(Arr.filter(full.matrix, (job) => job.formal).length, 25);
    assert.strictEqual(7 + full.matrix.length, 40);
    assert.strictEqual(MAX_FORMAL_SHARDS, 25);
    assert.strictEqual(MAX_CONCURRENT_JOBS, 40);
    const realizeFiles = ["packages/ops/src/kcheck-optimize-gate/realize.ts"];
    const realizeOut = outputOf(
      selectPlan({ files: realizeFiles, triggers }),
      realizeFiles
    );
    const realizeFormal = Arr.filter(realizeOut.matrix, (m) => m.formal);
    const realizeWork = Arr.reduce(
      Arr.filter(SUITES, (s) => s.inputs.has(realizeFiles[0] ?? "")),
      0,
      (sum, s) => sum + formalSuiteSeconds(s)
    );
    assert.strictEqual(
      realizeFormal.length,
      Math.min(
        MAX_FORMAL_SHARDS,
        Math.ceil(realizeWork / SCOPED_FORMAL_SHARD_TARGET_SECONDS)
      )
    );
    assert.isAtLeast(realizeFormal.length, 3);
    assert.isAtMost(realizeFormal.length, MAX_FORMAL_SHARDS);
    assert.isAtMost(7 + realizeOut.matrix.length, MAX_CONCURRENT_JOBS);
    assert.deepStrictEqual(
      Arr.sort(
        Arr.flatMap(fullDog, (s) => [...s.modules]),
        Order.String
      ),
      [...leanModules]
    );

    const dogfoodVerdict = yield* checkTape({
      seed: 0x222_d06f,
      runs: 64,
      gen: (t) => {
        const picked = Arr.filter(leanModules, () => t.int(0, 1) === 1);
        const withMints =
          t.int(0, 1) === 1
            ? [
                ...picked,
                "proofseam.tsconformance",
                "proofseam.kcheck.conformance",
              ]
            : picked;
        return withMints;
      },
      prop: (mods) =>
        Effect.sync(() => {
          const shards = packDogfoodShards({
            modules: mods,
            maxShards: DOGFOOD_SHARD_COUNT,
            includeExtras: true,
          });
          assert.strictEqual(Arr.filter(shards, (s) => s.extras).length, 1);
          const hasMint = (s: { readonly modules: ReadonlyArray<string> }) =>
            Arr.some(
              s.modules,
              (m) =>
                m === "proofseam.tsconformance" ||
                m === "proofseam.kcheck.conformance"
            );
          const mintPenalty = (s: {
            readonly modules: ReadonlyArray<string>;
          }): number => (hasMint(s) ? 30 : 0);
          const extrasBin = Option.getOrUndefined(
            Arr.findFirst(shards, (s) => s.extras)
          );
          assert.isDefined(extrasBin);
          const extrasBase = extrasBin.seconds - 30;
          for (const s of shards) {
            if (s === extrasBin) continue;
            assert.isAtMost(
              extrasBase + mintPenalty(extrasBin),
              s.seconds + mintPenalty(s)
            );
          }
        }),
    });
    assert.strictEqual(
      dogfoodVerdict._tag,
      "Passed",
      JSON.stringify(dogfoodVerdict)
    );

    assert.deepStrictEqual(
      leanReverseClosure({
        tree,
        changedLean: ["lean/proofseam/anchor.lean"],
      }),
      ["proofseam.anchor"]
    );
    assert.isUndefined(
      leanReverseClosure({
        tree,
        changedLean: ["lean/proofseam.lean"],
      })
    );
    assert.isUndefined(
      leanReverseClosure({
        tree,
        changedLean: ["lean/proofseam/nonexistent.lean"],
      })
    );
  });
