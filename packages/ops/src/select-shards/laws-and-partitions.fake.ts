import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  ALL_SHARDS,
  buildSelectOutput,
  CORE_SHARD_COUNT,
  type FormalSuite,
  packFormalShards,
  selectPlan,
  selectShards,
} from "../select-shards.ts";
import {
  assertFormalShards,
  FULL_FORMAL_FALLBACK_FILES,
  FULL_FORMAL_FILES,
  FULL_FORMAL_ONLY_FILES,
  PLAN_FAIL_PATHS,
  SAFE_EXTRA_FILES,
  SCOPED_FORMAL_FILES,
  selectShardOps,
} from "./assertions.fake.ts";
import {
  EMPTY_TRIGGERS,
  EXACT_ROUTES,
  FAIL_CLOSED_PATHS,
  SUITES,
} from "./fixtures.fake.ts";

const {
  assertFullFormalShards,
  assertHostedChecks,
  assertScopedFormalShards,
  outputOf,
  unionShards,
} = selectShardOps;

export const testShardLaws = () =>
  Effect.gen(function* () {
    const pool = Arr.map(EXACT_ROUTES, ([file]) => file);
    const defaultRoute = pool[0];
    const defaultFail = FAIL_CLOSED_PATHS[0];
    const verdict = yield* checkTape({
      seed: 0x51a_2d5e,
      runs: 64,
      gen: (t) => ({
        a: Arr.makeBy(t.int(1, 4), () => t.pick(pool) ?? defaultRoute),
        b: Arr.makeBy(t.int(1, 4), () => t.pick(pool) ?? defaultRoute),
        failFile: t.pick(FAIL_CLOSED_PATHS) ?? defaultFail,
        withFail: t.int(0, 3) === 0,
        withTrigger: t.int(0, 1) === 1,
      }),
      prop: ({ a, b, failFile, withFail, withTrigger }) =>
        Effect.sync(() => {
          const tr = withTrigger ? new Set([a[0]]) : EMPTY_TRIGGERS;
          const sa = selectShards({ files: a, triggers: tr });
          const sb = selectShards({ files: b, triggers: tr });
          const sab = selectShards({ files: [...a, ...b], triggers: tr });
          const sba = selectShards({ files: [...b, ...a], triggers: tr });
          const sdup = selectShards({
            files: [...a, ...a, ...b, ...b],
            triggers: tr,
          });
          assert.deepStrictEqual(sab, unionShards(sa, sb));
          assert.deepStrictEqual(sab, sba);
          assert.deepStrictEqual(sab, sdup);
          if (withFail) {
            assert.deepStrictEqual(
              selectShards({ files: [...a, failFile], triggers: tr }),
              [...ALL_SHARDS]
            );
          }
          const out = outputOf({ ids: sab, fullFormal: false }, [...a, ...b]);
          const set = new Set(sab);
          assertHostedChecks(out, sab, Arr.join(a, ","));
          assert.strictEqual(out.has_shards, out.matrix.length > 0);
          assert.strictEqual(out.packages, set.has("packages"));
          assert.strictEqual(out.rust, set.has("rust"));
          assert.strictEqual(
            Arr.some(out.matrix, (m) => m.formal),
            set.has("formal")
          );
          assert.strictEqual(
            Arr.some(out.matrix, (m) => m.lean || m.core_mbt),
            set.has("lean") || set.has("core-mbt")
          );
          assert.include(out.payload, `has_shards=${String(out.has_shards)}`);
          assert.include(out.payload, `packages=${String(out.packages)}`);
          assert.include(out.payload, `rust=${String(out.rust)}`);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testFormalSlotPartitions = () =>
  Effect.gen(function* () {
    const root = "packages/ops/src/a.mbt.test.ts";
    const other = "packages/ops/src/b.mbt.test.ts";
    const helper = "packages/ops/src/h.fake.ts";
    const suite = { path: root, inputs: new Set([root, helper]), breaks: 1 };
    const closed = { ...suite, closure: suite.inputs };
    const second = {
      path: other,
      inputs: new Set([other]),
      closure: new Set([other]),
      breaks: 2,
    };
    const normal = [closed, second];
    const fallbacks: ReadonlyArray<
      readonly [string, ReadonlyArray<FormalSuite>, ReadonlyArray<string>]
    > = [
      ["incomplete import closure", [suite, second], [root]],
      [
        "incomplete import closure",
        [closed, { ...second, closure: new Set<string>() }],
        [root],
      ],
      [
        "incomplete import closure",
        [{ ...suite, closure: new Set([root]) }, second],
        [root],
      ],
      ["unsafe target", normal, [root, "../other"]],
      ["no reached suites", normal, ["unknown"]],
      ["unmatched target unknown", normal, [root, "unknown"]],
      ["empty targets", normal, []],
      ["ambiguous suite paths", [closed, closed, second], [root]],
    ];
    for (const [label, suites, formalTargets] of fallbacks) {
      const out = buildSelectOutput({
        ids: ["formal"],
        fullFormal: false,
        suites,
        formalTargets,
        changed: formalTargets.length === 0 ? [root] : ["specs.json"],
      });
      assert.include(out.summary, label);
      assertFormalShards({ out, scoped: false, total: suites.length, label });
      for (const entry of out.matrix)
        assert.isUndefined(entry.formal_targets);
    }
    const scopedVerdict = yield* exhaustive({
      axes: {
        file: SCOPED_FORMAL_FILES,
      },
      prop: ({ file }) =>
        Effect.sync(() => {
          const triggers = new Set([file]);
          const plan = selectPlan({ files: [file], triggers });
          assert.include(plan.ids, "formal", file);
          assert.isFalse(plan.fullFormal, file);
          assert.deepStrictEqual(
            [...plan.ids],
            selectShards({ files: [file], triggers }),
            file
          );
          assertScopedFormalShards(outputOf(plan, [file]), [file], file);
        }),
    });
    assert.strictEqual(
      scopedVerdict._tag,
      "Passed",
      JSON.stringify(scopedVerdict)
    );

    const unionFiles = [
      "apps/web/src/deploy-checks.ts",
      "lean/proofseam.lean",
      "rust/other/helper.rs",
      "packages/cli/src/cli.ts",
    ];
    const unionPlan = selectPlan({
      files: unionFiles,
      triggers: new Set(["apps/web/src/deploy-checks.ts"]),
    });
    assert.deepStrictEqual([...unionPlan.ids], [...ALL_SHARDS]);
    assert.isFalse(unionPlan.fullFormal);
    const unionOut = outputOf(unionPlan, unionFiles);
    assertScopedFormalShards(unionOut, unionFiles, "union");
    assertHostedChecks(unionOut, unionPlan.ids, "union");

    const fullOnlyVerdict = yield* exhaustive({
      axes: {
        file: FULL_FORMAL_ONLY_FILES,
        trigger: [false, true] as const,
      },
      prop: ({ file, trigger }) =>
        Effect.sync(() => {
          const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
          const plan = selectPlan({ files: [file], triggers: tr });
          assert.deepStrictEqual([...plan.ids], ["formal"], file);
          assert.isTrue(plan.fullFormal, file);
          const out = outputOf(plan);
          assertFullFormalShards(out, file);
          assertHostedChecks(out, plan.ids, file);
        }),
    });
    assert.strictEqual(
      fullOnlyVerdict._tag,
      "Passed",
      JSON.stringify(fullOnlyVerdict)
    );

    const fallbackVerdict = yield* exhaustive({
      axes: {
        file: FULL_FORMAL_FALLBACK_FILES,
        trigger: [false, true] as const,
      },
      prop: ({ file, trigger }) =>
        Effect.sync(() => {
          const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
          const plan = selectPlan({ files: [file], triggers: tr });
          assert.deepStrictEqual([...plan.ids], [...ALL_SHARDS], file);
          assert.isTrue(plan.fullFormal, file);
          const out = outputOf(plan);
          assertFullFormalShards(out, file);
          assertHostedChecks(out, plan.ids, file);
        }),
    });
    assert.strictEqual(
      fallbackVerdict._tag,
      "Passed",
      JSON.stringify(fallbackVerdict)
    );

    const failVerdict = yield* exhaustive({
      axes: {
        bad: PLAN_FAIL_PATHS,
      },
      prop: ({ bad }) =>
        Effect.sync(() => {
          const plan = selectPlan({
            files: [bad],
            triggers: EMPTY_TRIGGERS,
          });
          assert.deepStrictEqual([...plan.ids], [...ALL_SHARDS], String(bad));
          assert.isTrue(plan.fullFormal, String(bad));
          const out = outputOf(plan);
          assertFullFormalShards(out, String(bad));
          assertHostedChecks(out, plan.ids, String(bad));
        }),
    });
    assert.strictEqual(failVerdict._tag, "Passed", JSON.stringify(failVerdict));

    const emptyPlan = selectPlan({ files: [], triggers: EMPTY_TRIGGERS });
    assert.deepStrictEqual([...emptyPlan.ids], [...ALL_SHARDS]);
    assert.isTrue(emptyPlan.fullFormal);
    assertFullFormalShards(outputOf(emptyPlan), "empty");

    const mixedPlan = selectPlan({
      files: [
        "formal/notes.json",
        "packages/cli/src/cli.ts",
        "docs/overview.md",
      ],
      triggers: EMPTY_TRIGGERS,
    });
    assert.deepStrictEqual(
      [...mixedPlan.ids],
      ["formal", "packages", "core-mbt"]
    );
    assert.isTrue(mixedPlan.fullFormal);
    const mixedOut = outputOf(mixedPlan);
    assertFullFormalShards(mixedOut, "mixed");
    assert.strictEqual(
      mixedOut.matrix.length,
      packFormalShards(SUITES).length + CORE_SHARD_COUNT + 1,
      "mixed"
    );
    assertHostedChecks(mixedOut, mixedPlan.ids, "mixed");
    assert.isTrue(mixedOut.packages, "mixed");
  });

export const testAdaptiveFormalShards = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x198_f0a4,
      runs: 128,
      gen: (t) => {
        const full = t.int(0, 1) === 1;
        return {
          full,
          triggerFile: full
            ? (t.pick(FULL_FORMAL_FILES) ?? "specs.json")
            : (t.pick(SCOPED_FORMAL_FILES) ?? "docs/overview.md"),
          extras: Arr.makeBy(
            t.int(0, 3),
            () => t.pick(SAFE_EXTRA_FILES) ?? "docs/overview.md"
          ),
        };
      },
      prop: ({ full, triggerFile, extras }) =>
        Effect.sync(() => {
          const files = [triggerFile, ...extras];
          const triggers = full ? EMPTY_TRIGGERS : new Set([triggerFile]);
          const plan = selectPlan({ files, triggers });
          const ids = selectShards({ files, triggers });
          assert.deepStrictEqual([...plan.ids], ids, triggerFile);
          assert.strictEqual(plan.fullFormal, full, triggerFile);
          const out = outputOf(plan, files);
          assert.strictEqual(
            out.has_shards,
            out.matrix.length > 0,
            triggerFile
          );
          assert.strictEqual(
            out.packages,
            Arr.contains(ids, "packages"),
            triggerFile
          );
          assert.strictEqual(out.rust, Arr.contains(ids, "rust"), triggerFile);
          if (full) assertFullFormalShards(out, triggerFile);
          else assertScopedFormalShards(out, files, triggerFile);
          assertHostedChecks(out, ids, triggerFile, plan.dogfoodModules);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
