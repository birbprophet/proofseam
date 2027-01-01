import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { parseDogfoodArgs } from "../dogfood-self.ts";
import {
  ALL_SHARDS,
  buildSelectOutput,
  selectPlan,
  twinInputsOf,
} from "../select-shards.ts";
import { selectShardOps } from "./assertions.fake.ts";
import { replaySuite, SUITES } from "./fixtures.fake.ts";
import { checkSpecsContractAndMixedTargets } from "./scoping-mixed-targets.fake.ts";
import {
  buildRepoScopeContext,
  checkSpecsDiffAndPacking,
  type RepoScopeContext,
} from "./scoping-specs-and-shards.fake.ts";

const { assertScopedFormalShards } = selectShardOps;

const checkOpsScopingAndDogfoodArgs = ({
  files,
  dependents,
  coreCandidates,
  leanModules,
  triggers,
  ctx,
  assertFormalMatrixCovers,
}: RepoScopeContext) =>
  Effect.gen(function* () {
    for (const input of [
      "rust/proofseam-kcheck-core/src/nbe/value.rs",
      "rust/proofseam-kcheck-core/src/nbe/infer.rs",
      "rust/proofseam-kcheck-core/src/nbe/model/text.tape",
      "rust/.cargo/config.toml",
    ]) {
      const plan = selectPlan({ files: [input], triggers, context: ctx });
      assert.include(plan.coreFiles ?? [], replaySuite, input);
      assertFormalMatrixCovers(plan, [input], [replaySuite], input);
    }
    const kcheckCorePlan = selectPlan({
      files: ["rust/proofseam-kcheck-core/src/nbe/natural.rs"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual(
      [...kcheckCorePlan.ids],
      ["formal", "lean", "rust", "core-mbt"]
    );
    assert.deepStrictEqual(kcheckCorePlan.coreFiles, [
      replaySuite,
      "packages/ops/src/kcheck-realize.mbt.test.ts",
    ]);
    const expectedKcheckMods = Arr.sort(
      Arr.filter(leanModules, Str.startsWith("proofseam.kcheck.")),
      Order.String
    );
    assert.isAbove(expectedKcheckMods.length, 0);
    assert.deepStrictEqual(kcheckCorePlan.dogfoodModules, expectedKcheckMods);
    const kcheckCoreOut = buildSelectOutput({
      ...kcheckCorePlan,
      suites: SUITES,
      changed: ["rust/proofseam-kcheck-core/src/nbe/natural.rs"],
      coreCandidates,
      leanModules,
    });
    const kcheckDogfoodEntries = Arr.filter(
      kcheckCoreOut.matrix,
      (entry) => entry.dogfood
    );
    assert.isAbove(kcheckDogfoodEntries.length, 0);
    assert.isTrue(
      Arr.every(kcheckDogfoodEntries, (entry) => entry.dogfood_extras === false)
    );
    const emittedKcheckMods = Arr.flatMap(kcheckDogfoodEntries, (entry) =>
      entry.dogfood_modules === undefined || entry.dogfood_modules === ""
        ? []
        : Str.split(",")(entry.dogfood_modules)
    );
    assert.strictEqual(emittedKcheckMods.length, expectedKcheckMods.length);
    assert.deepStrictEqual(
      Arr.sort(emittedKcheckMods, Order.String),
      expectedKcheckMods
    );
    const kcheckCoreFallback = selectPlan({
      files: ["rust/proofseam-kcheck-core/src/nbe/natural.rs"],
      triggers,
      context: {
        ...ctx,
        coreCandidates: Arr.filter(
          coreCandidates,
          (file) => file !== "packages/ops/src/kcheck-realize.mbt.test.ts"
        ),
      },
    });
    assert.isUndefined(kcheckCoreFallback.coreFiles);

    const tcbPlusRustFiles = [
      "packages/ops/src/tcb-manifest-guard/tcb.manifest.json",
      "rust/proofseam-kcheck-core/src/nbe/natural.rs",
    ];
    const tcbPlusRustPlan = selectPlan({
      files: tcbPlusRustFiles,
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual([...tcbPlusRustPlan.ids], [...ALL_SHARDS]);
    assert.isFalse(tcbPlusRustPlan.fullFormal);
    assert.deepStrictEqual(tcbPlusRustPlan.coreFiles, [
      replaySuite,
      "packages/ops/src/kcheck-realize.mbt.test.ts",
    ]);
    assert.deepStrictEqual(tcbPlusRustPlan.dogfoodModules, expectedKcheckMods);
    const tcbPlusRustOut = buildSelectOutput({
      ...tcbPlusRustPlan,
      suites: SUITES,
      changed: tcbPlusRustFiles,
      coreCandidates,
      leanModules,
    });
    assertScopedFormalShards(
      tcbPlusRustOut,
      tcbPlusRustFiles,
      "tcb.manifest.json + rust/proofseam-kcheck-core/*"
    );

    const tcbCheckPlan = selectPlan({
      files: ["packages/ops/src/tcb-manifest-guard/check.ts"],
      triggers,
      context: ctx,
    });
    assert.deepStrictEqual([...tcbCheckPlan.ids], ["formal", "packages"]);
    assert.isFalse(tcbCheckPlan.fullFormal);
    assert.isUndefined(tcbCheckPlan.coreFiles);
    assert.deepStrictEqual(tcbCheckPlan.dogfoodModules, []);
    const syntheticDeps = new Map(dependents);
    syntheticDeps.set(
      "packages/ops/src/tcb-manifest-guard/check.ts",
      new Set([
        ...(dependents.get("packages/ops/src/tcb-manifest-guard/check.ts") ??
          []),
        "packages/ops/src/step-limit.mbt.test.ts",
      ])
    );
    const tcbImportedByCore = selectPlan({
      files: ["packages/ops/src/tcb-manifest-guard/check.ts"],
      triggers,
      context: { ...ctx, dependents: syntheticDeps },
    });
    assert.deepStrictEqual(
      [...tcbImportedByCore.ids],
      ["formal", "packages", "core-mbt"]
    );
    assert.isFalse(tcbImportedByCore.fullFormal);
    assert.deepStrictEqual(tcbImportedByCore.coreFiles, [
      "packages/ops/src/step-limit.mbt.test.ts",
    ]);
    assert.deepStrictEqual(tcbImportedByCore.dogfoodModules, []);

    const driverCatchCases = [
      [
        "packages/ops/src/driver-catch-guard.ts",
        ["packages/ops/src/driver-catch-guard.mbt.test.ts"],
      ],
      [
        "packages/ops/src/driver-catch-guard/source.ts",
        ["packages/ops/src/driver-catch-guard.mbt.test.ts"],
      ],
      [
        "packages/ops/src/driver-catch-guard/scan.ts",
        [
          "packages/ops/src/driver-catch-guard.mbt.test.ts",
          "packages/ops/src/driver-keywords.mbt.test.ts",
        ],
      ],
    ] as const;
    for (const [file, wantCore] of driverCatchCases) {
      const plan = selectPlan({ files: [file], triggers, context: ctx });
      assert.deepStrictEqual([...plan.ids], ["formal", "core-mbt"], file);
      assert.isFalse(plan.fullFormal, file);
      assert.deepStrictEqual(plan.coreFiles, [...wantCore], file);
      assert.deepStrictEqual(plan.dogfoodModules, [], file);
    }
    const driverCatchFallback = selectPlan({
      files: ["packages/ops/src/driver-catch-guard.ts"],
      triggers,
      context: {
        ...ctx,
        coreCandidates: Arr.filter(
          coreCandidates,
          (file) => file !== "packages/ops/src/driver-catch-guard.mbt.test.ts"
        ),
      },
    });
    assert.isUndefined(driverCatchFallback.coreFiles);

    const kcheckGateFiles = [
      ["packages/ops/src/kcheck-self-check.ts", false],
      ["packages/ops/src/kcheck-optimize-gate/boundaries.ts", true],
      ["packages/ops/src/kcheck-optimize-gate/llbc.ts", true],
      ["packages/ops/src/kcheck-optimize-gate/realize.ts", true],
    ] as const;
    for (const [file, hasFormal] of kcheckGateFiles) {
      const plan = selectPlan({ files: [file], triggers, context: ctx });
      assert.deepStrictEqual(
        [...plan.ids],
        hasFormal
          ? ["formal", "lean", "packages", "core-mbt"]
          : ["lean", "packages", "core-mbt"],
        file
      );
      assert.isFalse(plan.fullFormal, file);
      assert.deepStrictEqual(
        plan.coreFiles,
        ["packages/ops/src/kcheck-realize.mbt.test.ts"],
        file
      );
      assert.deepStrictEqual(plan.dogfoodModules, [], file);
    }
    const kcheckSelfCheckFallback = selectPlan({
      files: ["packages/ops/src/kcheck-self-check.ts"],
      triggers,
      context: {
        ...ctx,
        coreCandidates: Arr.filter(
          coreCandidates,
          (file) => file !== "packages/ops/src/kcheck-realize.mbt.test.ts"
        ),
      },
    });
    assert.isUndefined(kcheckSelfCheckFallback.coreFiles);

    for (const file of [
      "packages/ops/src/workflow-lock.ts",
      "packages/ops/src/workflow-observer.ts",
    ]) {
      const plan = selectPlan({ files: [file], triggers, context: ctx });
      assert.deepStrictEqual(
        [...plan.ids],
        ["formal", "packages", "core-mbt"],
        file
      );
      assert.isFalse(plan.fullFormal, file);
      assert.deepStrictEqual(plan.coreFiles, [], file);
      assert.deepStrictEqual(plan.dogfoodModules, [], file);
    }

    const opsFiles = Arr.filter(
      [...files],
      (file) =>
        Str.startsWith("packages/ops/src/")(file) &&
        file !== "packages/ops/src/select-shards.ts" &&
        !Str.startsWith("packages/ops/src/select-shards-lib/")(file)
    );
    assert.isAbove(opsFiles.length, 0);
    for (const opsFile of opsFiles) {
      const plan = selectPlan({ files: [opsFile], triggers, context: ctx });
      assert.isFalse(plan.fullFormal, opsFile);
    }

    assert.isTrue(
      Result.isSuccess(
        parseDogfoodArgs([
          "--modules",
          "proofseam.anchor,proofseam.merkle",
          "--skip-extras",
        ])
      )
    );
    assert.isTrue(Result.isSuccess(parseDogfoodArgs([])));
    const badArgsVerdict = yield* exhaustive({
      axes: {
        badArgs: [
          ["--bogus"],
          ["--update-statements"],
          ["--modules"],
          ["--modules", ""],
          ["--modules", "other.mod"],
          ["--modules", "proofseam.anchor,proofseam.anchor"],
          ["--modules", "proofseam.anchor", "--modules", "proofseam.merkle"],
        ],
      },
      prop: ({ badArgs }) =>
        Effect.sync(() => {
          assert.isTrue(
            Result.isFailure(parseDogfoodArgs(badArgs)),
            Arr.join(badArgs, " ")
          );
        }),
    });
    assert.strictEqual(
      badArgsVerdict._tag,
      "Passed",
      JSON.stringify(badArgsVerdict)
    );
  });

export const testScopingAndFailClosed = () =>
  Effect.gen(function* () {
    const scope = yield* buildRepoScopeContext();
    yield* checkSpecsDiffAndPacking(scope);
    yield* checkSpecsContractAndMixedTargets(scope);
    yield* checkOpsScopingAndDogfoodArgs(scope);
  }).pipe(Effect.provide(NodeServices.layer));

export const testSpockTwins = () =>
  Effect.gen(function* () {
    const model = "formal/check.spock";
    const target = "packages/core/src/contract/twin.test.ts";
    const covered = "packages/core/src/contract/source.ts";
    const helper = "packages/core/src/contract/helper.ts";
    const unrelated = "packages/core/src/contract/other.ts";
    const twinInputs = twinInputsOf({
      specs: {
        [model]: {
          covers: [covered],
          twinTestRef: { path: target, test: "named" },
        },
      },
    });
    const verdict = yield* exhaustive({
      axes: {
        file: [target, covered, helper, model, unrelated],
        manifest: [false, true],
      },
      prop: ({ file, manifest }) =>
        Effect.sync(() => {
          const plan = selectPlan({
            files: [manifest ? "specs.json" : file],
            triggers: twinInputs,
            context: {
              twinInputs,
              dependents: new Map([[helper, new Set([target])]]),
              specsAffected: [file],
            },
          });
          if (file === unrelated) assert.isFalse(plan.fullFormal);
          else assert.deepStrictEqual(plan.ids, ALL_SHARDS);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
