import * as path from "node:path";

import { assert } from "@effect/vitest";
import { selectFormalTargets } from "@milkenjoyer/formal";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import {
  ALL_SHARDS,
  buildSelectOutput,
  loadFormalSuites,
  selectPlan,
} from "../select-shards.ts";
import { replaySuite, REPO_ROOT, SUITES } from "./fixtures.fake.ts";
import type { RepoScopeContext } from "./scoping-specs-and-shards.fake.ts";

export const checkSpecsContractAndMixedTargets = ({
  dependents,
  coreCandidates,
  leanModules,
  triggers,
  ctx,
  specsRepo,
  assertFormalMatrixCovers,
}: RepoScopeContext) =>
  Effect.sync(() => {
    const specsPlan = selectPlan({
      files: ["specs.json"],
      triggers,
      context: {
        ...ctx,
        specsAffected: [
          "packages/core/src/contract/solana-tx-envelope.mbt.test.ts",
        ],
      },
    });
    assert.deepStrictEqual([...specsPlan.ids], ["formal"]);
    assert.isFalse(specsPlan.fullFormal);
    assert.deepStrictEqual(specsPlan.formalTargets, [
      "packages/core/src/contract/solana-tx-envelope.mbt.test.ts",
    ]);
    const specsOut = buildSelectOutput({
      ...specsPlan,
      suites: SUITES,
      changed: ["specs.json"],
      coreCandidates,
      leanModules,
    });
    assert.strictEqual(specsOut.matrix.length, 1);
    assert.strictEqual(specsOut.matrix[0]?.formal_scoped, true);
    assert.strictEqual(
      specsOut.matrix[0]?.formal_targets,
      "packages/core/src/contract/solana-tx-envelope.mbt.test.ts"
    );

    const contractIndexPlan = selectPlan({
      files: ["packages/core/src/contract/index.ts"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual([...contractIndexPlan.ids], [...ALL_SHARDS]);
    assert.isTrue(contractIndexPlan.fullFormal);

    const auditLeaf = selectPlan({
      files: ["packages/core/src/contract/solana-tx-envelope.ts"],
      triggers,
      context: ctx,
    });
    assert.isFalse(auditLeaf.fullFormal);
    assert.notInclude(auditLeaf.ids, "rust");
    assert.include(auditLeaf.ids, "lean");
    const narrowLeaf = selectPlan({
      files: ["packages/core/src/contract/solana-tx-envelope.mbt.test.ts"],
      triggers,
      context: ctx,
    });
    assert.isFalse(narrowLeaf.fullFormal);
    assert.notInclude(narrowLeaf.ids, "rust");
    assert.notInclude(narrowLeaf.ids, "lean");

    const auditPath = "packages/core/src/realize/strict-lean-audit.mbt.test.ts";
    const auditSuite = Option.getOrUndefined(
      Arr.findFirst(SUITES, (suite) => suite.path === auditPath)
    );
    assert.isDefined(auditSuite);
    assert.isTrue(auditSuite.inputs.has(auditPath));
    for (const target of auditSuite.inputs) {
      for (const source of [
        "packages/core/src/contract/input.ts",
        "packages/core/src/realize/input.ts",
      ]) {
        const middle = "packages/core/src/realize/helper.ts";
        const edges = new Map([
          [source, new Set([middle])],
          [middle, new Set([target])],
        ]);
        const plan = selectPlan({
          files: [source],
          triggers,
          context: { ...ctx, dependents: edges },
        });
        assert.include(plan.ids, "lean", target);
        assert.include(plan.ids, "packages", target);
        assert.isFalse(plan.fullFormal);
      }
    }
    const opsTestPlan = selectPlan({
      files: ["packages/ops/src/select-shards.mbt.test.ts"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual(opsTestPlan.coreFiles, []);
    assert.deepStrictEqual(opsTestPlan.dogfoodModules, []);

    const arenaPlan = selectPlan({
      files: [
        "packages/ops/src/arena-kcheck.ts",
        "packages/ops/src/arena-kcheck.mbt.test.ts",
      ],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual(
      [...arenaPlan.ids],
      ["formal", "packages", "core-mbt"]
    );
    assert.isFalse(arenaPlan.fullFormal);
    assert.deepStrictEqual(arenaPlan.coreFiles, []);
    assert.deepStrictEqual(arenaPlan.dogfoodModules, []);
    const arenaSourceOnlyPlan = selectPlan({
      files: ["packages/ops/src/arena-kcheck.ts"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual([...arenaSourceOnlyPlan.ids], ["packages"]);
    const arenaOut = buildSelectOutput({
      ...arenaSourceOnlyPlan,
      suites: SUITES,
      changed: ["packages/ops/src/arena-kcheck.ts"],
      coreCandidates,
      leanModules,
    });
    assert.deepStrictEqual([...arenaOut.matrix], []);
    assert.isFalse(arenaOut.has_shards);
    assert.isTrue(arenaOut.packages);
    assert.isFalse(arenaOut.rust);

    const kcheckBenchPlan = selectPlan({
      files: ["packages/ops/src/kcheck-bench.ts"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual([...kcheckBenchPlan.ids], ["formal", "packages"]);
    assert.isFalse(kcheckBenchPlan.fullFormal);
    assert.isUndefined(kcheckBenchPlan.coreFiles);
    assert.deepStrictEqual(kcheckBenchPlan.dogfoodModules, []);
    const bugReplayPlan = selectPlan({
      files: ["packages/ops/src/bug-replay.ts"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual([...bugReplayPlan.ids], ["formal", "packages"]);
    assert.isFalse(bugReplayPlan.fullFormal);
    assert.isUndefined(bugReplayPlan.coreFiles);
    assert.deepStrictEqual(bugReplayPlan.dogfoodModules, []);
    const bugReplayManifestPlan = selectPlan({
      files: ["packages/ops/src/bug-replay.manifest.json"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual(
      [...bugReplayManifestPlan.ids],
      ["formal", "packages"]
    );
    assert.isFalse(bugReplayManifestPlan.fullFormal);
    assert.isUndefined(bugReplayManifestPlan.coreFiles);
    assert.deepStrictEqual(bugReplayManifestPlan.dogfoodModules, []);

    const mixedLevelFiles = [
      "packages/ops/src/arena-kcheck.ts",
      "rust/proofseam-kcheck-core/src/level.rs",
      "specs.json",
    ];
    const deploySuite = "apps/web/src/deploy-preflight.mbt.test.ts";
    const mixedLevelPlan = selectPlan({
      files: mixedLevelFiles,
      triggers,
      context: {
        ...ctx,
        specsAffected: [deploySuite],
      },
    });
    assert.deepStrictEqual([...mixedLevelPlan.ids], [...ALL_SHARDS]);
    assert.isFalse(mixedLevelPlan.fullFormal);
    assert.deepStrictEqual(mixedLevelPlan.formalTargets, [
      deploySuite,
      replaySuite,
      "rust/proofseam-kcheck-core/src/level.rs",
    ]);
    const expectedLevelSuites = Arr.sort(
      Arr.map(
        Arr.filter(
          SUITES,
          (s) =>
            s.path === deploySuite ||
            s.path === replaySuite ||
            s.inputs.has("rust/proofseam-kcheck-core/src/level.rs")
        ),
        (s) => s.path
      ),
      Order.String
    );
    assert.strictEqual(expectedLevelSuites.length, 19);
    assertFormalMatrixCovers(
      mixedLevelPlan,
      mixedLevelFiles,
      expectedLevelSuites,
      "mixed arena-kcheck + level.rs + specs.json"
    );
    const mixedLevelDirectOut = buildSelectOutput({
      ...specsPlan,
      suites: SUITES,
      changed: mixedLevelFiles,
      coreCandidates,
      leanModules,
    });
    const mixedLevelDirectEntries = Arr.filter(
      mixedLevelDirectOut.matrix,
      (entry) => entry.formal
    );
    assert.isAbove(mixedLevelDirectEntries.length, 0);
    assert.strictEqual(
      mixedLevelDirectEntries[0]?.formal_targets,
      "packages/core/src/contract/solana-tx-envelope.mbt.test.ts rust/proofseam-kcheck-core/src/level.rs"
    );
    assertFormalMatrixCovers(
      specsPlan,
      mixedLevelFiles,
      Arr.sort(
        Arr.map(
          Arr.filter(
            SUITES,
            (s) =>
              s.path ===
                "packages/core/src/contract/solana-tx-envelope.mbt.test.ts" ||
              s.inputs.has("rust/proofseam-kcheck-core/src/level.rs")
          ),
          (s) => s.path
        ),
        Order.String
      ),
      "buildSelectOutput direct union with changed"
    );

    const mixedCoreTsFiles = [
      "specs.json",
      "packages/core/src/contract/solana-tx-envelope.ts",
    ];
    const mixedCoreTsPlan = selectPlan({
      files: mixedCoreTsFiles,
      triggers,
      context: {
        ...ctx,
        specsAffected: [deploySuite],
      },
    });
    assert.include(mixedCoreTsPlan.ids, "formal");
    assert.include(mixedCoreTsPlan.ids, "packages");
    assert.isFalse(mixedCoreTsPlan.fullFormal);
    assert.include(mixedCoreTsPlan.formalTargets ?? [], deploySuite);
    assert.include(
      mixedCoreTsPlan.formalTargets ?? [],
      "packages/core/src/contract/solana-tx-envelope.ts"
    );
    const reverseOnlyCoreTsSuite =
      "packages/core/src/verifier/lean-ts-conformance.mbt.test.ts";
    const directOnlyCoreTsSelected = selectFormalTargets(specsRepo, {
      changed: [
        deploySuite,
        "packages/core/src/contract/solana-tx-envelope.ts",
      ],
    });
    assert.isFalse(directOnlyCoreTsSelected.all);
    assert.isFalse(directOnlyCoreTsSelected.fallbackToAll);
    assert.notInclude(directOnlyCoreTsSelected.mbt, reverseOnlyCoreTsSuite);
    const expectedDirectCoreTsSuites = Arr.sort(
      Arr.map(
        Arr.filter(
          SUITES,
          (s) =>
            s.path === deploySuite ||
            s.inputs.has("packages/core/src/contract/solana-tx-envelope.ts")
        ),
        (s) => s.path
      ),
      Order.String
    );
    assert.deepStrictEqual(
      Arr.sort([...directOnlyCoreTsSelected.mbt], Order.String),
      expectedDirectCoreTsSuites
    );
    assert.isAbove(expectedDirectCoreTsSuites.length, 1);
    const coreTsReached = new Set<string>([
      "packages/core/src/contract/solana-tx-envelope.ts",
    ]);
    for (const current of coreTsReached) {
      const nextDeps = dependents.get(current);
      if (nextDeps === undefined) continue;
      for (const dep of nextDeps) coreTsReached.add(dep);
    }
    const expectedCoreTsTargets = Arr.sort(
      Arr.dedupe([
        deploySuite,
        "packages/core/src/contract/solana-tx-envelope.ts",
        ...Arr.filter(
          [...coreTsReached],
          (dep) =>
            dep !== "packages/core/src/contract/index.ts" &&
            dep !== "packages/core/src/index.ts" &&
            dep !== "packages/core/src/mem.ts" &&
            triggers.has(dep)
        ),
      ]),
      Order.String
    );
    const expectedCoreTsSelected = selectFormalTargets(specsRepo, {
      changed: expectedCoreTsTargets,
    });
    assert.isFalse(expectedCoreTsSelected.all);
    assert.isFalse(expectedCoreTsSelected.fallbackToAll);
    const expectedCoreTsSuites = Arr.sort(
      [...expectedCoreTsSelected.mbt],
      Order.String
    );
    assert.include(expectedCoreTsSuites, reverseOnlyCoreTsSuite);
    assert.isAbove(
      expectedCoreTsSuites.length,
      expectedDirectCoreTsSuites.length
    );
    assertFormalMatrixCovers(
      mixedCoreTsPlan,
      mixedCoreTsFiles,
      expectedCoreTsSuites,
      "mixed specs.json + core contract ts"
    );
    const mixedCoreTsOut = buildSelectOutput({
      ...mixedCoreTsPlan,
      suites: SUITES,
      changed: mixedCoreTsFiles,
      coreCandidates,
      leanModules,
    });
    const mixedCoreTsFormalEntries = Arr.filter(
      mixedCoreTsOut.matrix,
      (entry) => entry.formal
    );
    assert.isAbove(mixedCoreTsFormalEntries.length, 0);
    const mixedCoreTsTargetArg =
      mixedCoreTsFormalEntries[0]?.formal_targets ?? "";
    assert.isTrue(Str.isNonEmpty(mixedCoreTsTargetArg));
    const mixedCoreTsSelected = selectFormalTargets(specsRepo, {
      changed: Str.split(" ")(mixedCoreTsTargetArg),
    });
    assert.isFalse(mixedCoreTsSelected.all);
    assert.isFalse(mixedCoreTsSelected.fallbackToAll);
    assert.include(mixedCoreTsSelected.mbt, reverseOnlyCoreTsSuite);
    assert.deepStrictEqual(
      Arr.sort([...mixedCoreTsSelected.mbt], Order.String),
      expectedCoreTsSuites
    );
    assert.strictEqual(
      mixedCoreTsFormalEntries[0]?.formal_total,
      expectedCoreTsSuites.length
    );
    assert.strictEqual(
      Arr.flatMap(mixedCoreTsFormalEntries, (entry) =>
        Str.split(" ")(entry.formal_slots ?? "")
      ).length,
      expectedCoreTsSuites.length
    );

    const mixedClosureSuites = [
      {
        path: deploySuite,
        breaks: 1,
        inputs: new Set([deploySuite]),
        closure: new Set([
          deploySuite,
          "packages/core/src/contract/helper-only.ts",
        ]),
      },
      ...Arr.filter(
        loadFormalSuites(path.join(REPO_ROOT, "specs.json")),
        (s) => s.path !== deploySuite
      ),
    ];
    const mixedClosureFallbackOut = buildSelectOutput({
      ids: ["formal"],
      fullFormal: false,
      formalTargets: ["packages/core/src/contract/helper-only.ts"],
      suites: mixedClosureSuites,
      changed: ["specs.json", "packages/core/src/contract/helper-only.ts"],
      coreCandidates,
      leanModules,
    });
    const fallbackEntries = Arr.filter(
      mixedClosureFallbackOut.matrix,
      (entry) => entry.formal
    );
    assert.isAbove(fallbackEntries.length, 0);
    assert.strictEqual(fallbackEntries[0]?.formal_scoped, false);
    assert.isUndefined(fallbackEntries[0]?.formal_targets);
    assert.strictEqual(
      fallbackEntries[0]?.formal_total,
      mixedClosureSuites.length
    );
    assert.strictEqual(
      Arr.flatMap(fallbackEntries, (entry) =>
        Str.split(" ")(entry.formal_slots ?? "")
      ).length,
      mixedClosureSuites.length
    );
  });
