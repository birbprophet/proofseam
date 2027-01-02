import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  ALL_SHARDS,
  buildSelectOutput,
  isUnsafePath,
  loadSpecsTriggers,
  parseSpecsTriggers,
  selectPlan,
  selectShards,
} from "../select-shards.ts";
import { selectShardOps } from "./assertions.fake.ts";
import {
  BAD_GLOB_PATHS,
  EMPTY_TRIGGERS,
  EXACT_ROUTES,
  FAIL_CLOSED_PATHS,
  RAW_INVALID_SPECS_JSON,
  readPath,
  REPO_ROOT,
  SUITES,
  UNSAFE_PATHS,
  withTempRoot,
} from "./fixtures.fake.ts";

const {
  assertFullFormalShards,
  assertHostedChecks,
  assertScopedFormalShards,
  outputOf,
  unionShards,
} = selectShardOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const testRoutingAndWorkflow = () =>
  Effect.gen(function* () {
    const failVerdict = yield* exhaustive({
      axes: {
        file: FAIL_CLOSED_PATHS,
        trigger: [false, true] as const,
      },
      prop: ({ file, trigger }) =>
        Effect.sync(() => {
          const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
          assert.deepStrictEqual(
            selectShards({ files: [file], triggers: tr }),
            [...ALL_SHARDS],
            file
          );
        }),
    });
    assert.strictEqual(failVerdict._tag, "Passed", JSON.stringify(failVerdict));

    const workflowFiles = Arr.map(
      fs.readdirSync(path.join(REPO_ROOT, ".github/workflows")),
      (name) => `.github/workflows/${name}`
    );
    assert.isTrue(workflowFiles.length > 0);
    for (const wfPath of workflowFiles) {
      assert.deepStrictEqual(
        selectShards({ files: [wfPath], triggers: EMPTY_TRIGGERS }),
        [...ALL_SHARDS],
        wfPath
      );
      assert.deepStrictEqual(
        selectShards({ files: [wfPath], triggers: new Set([wfPath]) }),
        [...ALL_SHARDS],
        wfPath
      );
    }

    const unsafeVerdict = yield* exhaustive({
      axes: {
        bad: UNSAFE_PATHS,
      },
      prop: ({ bad }) =>
        Effect.sync(() => {
          assert.isTrue(isUnsafePath(bad), String(bad));
          assert.deepStrictEqual(
            selectShards({ files: [bad], triggers: EMPTY_TRIGGERS }),
            [...ALL_SHARDS],
            String(bad)
          );
        }),
    });
    assert.strictEqual(
      unsafeVerdict._tag,
      "Passed",
      JSON.stringify(unsafeVerdict)
    );

    const globVerdict = yield* exhaustive({
      axes: {
        globPath: BAD_GLOB_PATHS,
        trigger: [false, true] as const,
      },
      prop: ({ globPath, trigger }) =>
        Effect.sync(() => {
          const tr = trigger ? new Set([globPath]) : EMPTY_TRIGGERS;
          assert.deepStrictEqual(
            selectShards({ files: [globPath], triggers: tr }),
            [...ALL_SHARDS],
            globPath
          );
          assert.deepStrictEqual(
            selectShards({
              files: ["docs/overview.md", globPath],
              triggers: tr,
            }),
            [...ALL_SHARDS],
            globPath
          );
          assert.throws(
            () => parseSpecsTriggers({ critical: [globPath] }),
            undefined,
            undefined,
            globPath
          );
          assert.throws(
            () => parseSpecsTriggers({ mbt: { [globPath]: { covers: [] } } }),
            undefined,
            undefined,
            globPath
          );
          assert.throws(
            () =>
              parseSpecsTriggers({
                mbt: { "formal/a.ts": { covers: [globPath] } },
              }),
            undefined,
            undefined,
            globPath
          );
        }),
    });
    assert.strictEqual(globVerdict._tag, "Passed", JSON.stringify(globVerdict));

    const routeVerdict = yield* exhaustive({
      axes: {
        route: EXACT_ROUTES,
        trigger: [false, true] as const,
      },
      prop: ({ route: [file, want], trigger }) =>
        Effect.sync(() => {
          const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
          const expected = trigger ? unionShards(want, ["formal"]) : want;
          const actual = selectShards({ files: [file], triggers: tr });
          assert.deepStrictEqual(actual, [...expected], file);
          const out = outputOf({ ids: actual, fullFormal: false }, [file]);
          assertHostedChecks(out, actual, file);
          assert.strictEqual(out.has_shards, out.matrix.length > 0, file);
          assert.strictEqual(
            out.packages,
            Arr.contains(actual, "packages"),
            file
          );
          assert.strictEqual(out.rust, Arr.contains(actual, "rust"), file);
        }),
    });
    assert.strictEqual(
      routeVerdict._tag,
      "Passed",
      JSON.stringify(routeVerdict)
    );

    assert.deepStrictEqual(
      selectShards({ files: [], triggers: EMPTY_TRIGGERS }),
      [...ALL_SHARDS]
    );
    const triggers = loadSpecsTriggers(path.join(REPO_ROOT, "specs.json"));
    assert.isTrue(triggers.size > 0);
    const changed = ["examples/quickstart/src/risky.ts"];
    const quickstart = selectPlan({ files: changed, triggers });
    const { matrix } = buildSelectOutput({
      ...quickstart,
      changed,
      suites: SUITES,
    });
    assert.isTrue(Arr.some(matrix, (job) => job.core_mbt));
    assert.isTrue(
      Arr.some(matrix, (job) => job.dogfood && job.dogfood_extras === true)
    );

    for (const trig of triggers) {
      const res = selectShards({ files: [trig], triggers });
      assert.include(res, "formal", trig);
      const plan = selectPlan({ files: [trig], triggers });
      assert.deepStrictEqual([...plan.ids], res, trig);
      const out = outputOf(plan, [trig]);
      assertHostedChecks(out, plan.ids, trig, plan.dogfoodModules);
      if (plan.fullFormal) assertFullFormalShards(out, trig);
      else assertScopedFormalShards(out, [trig], trig);
    }

    const rawJsonVerdict = yield* exhaustive({
      axes: {
        rawJson: RAW_INVALID_SPECS_JSON,
      },
      prop: ({ rawJson }) =>
        Effect.sync(() => {
          withTempRoot((root) => {
            const specFile = path.join(root, "specs.json");
            fs.writeFileSync(specFile, rawJson, "utf8");
            assert.throws(
              () => loadSpecsTriggers(specFile),
              undefined,
              undefined,
              rawJson
            );
          });
        }),
    });
    assert.strictEqual(
      rawJsonVerdict._tag,
      "Passed",
      JSON.stringify(rawJsonVerdict)
    );

    withTempRoot((root) => {
      const validSpec = path.join(root, "specs.json");
      fs.writeFileSync(
        validSpec,
        '{"critical":["docs/a.md"],"mbt":{"formal/x.ts":{"covers":["docs/b.md"],"breaks":[{"file":"docs/b.md","find":"a","replace":"b","killedBy":"gate refuses"}]}}}',
        "utf8"
      );
      assert.deepStrictEqual([...loadSpecsTriggers(validSpec)].sort(), [
        "docs/a.md",
        "docs/b.md",
        "formal/x.ts",
      ]);
    });

    assert.throws(() => parseSpecsTriggers([]));
    assert.throws(() => parseSpecsTriggers({ unknown: [] }));
    assert.throws(() => parseSpecsTriggers({ critical: ["a/*.ts"] }));
    assert.throws(() => parseSpecsTriggers({ critical: ["../escape"] }));
    assert.throws(() =>
      parseSpecsTriggers({ mbt: { "a.ts": { covers: "bad" } } })
    );
    const wf = fs.readFileSync(
      path.join(REPO_ROOT, ".github/workflows/ready.yml"),
      "utf8"
    );
    assert.include(wf, "specs.json");
    assert.include(wf, "packages/ops/src/select-shards.ts");
    assert.include(wf, "node --run select:shards");
    assert.include(
      fs.readFileSync(path.join(REPO_ROOT, "package.json"), "utf8"),
      '"select:shards": "node packages/ops/src/select-shards.ts"'
    );
    assert.include(wf, "contents: read");
    assert.notInclude(wf, "statuses: write");
    assert.strictEqual(
      Str.split("mold-${{ env.MOLD_VERSION }}")(wf).length - 1,
      20
    );
    const steps = Str.split("\n      - ")(wf);
    const step = (name: string): string => {
      const found = Arr.filter(steps, Str.startsWith(`name: ${name}\n`));
      assert.strictEqual(found.length, 1, name);
      return found[0] ?? "";
    };
    const mutantCache = step("Restore kcheck-mutants target cache");
    const mutantKey =
      "key: kcheck-mutants-v2-${{ runner.os }}-${{ runner.arch }}-mold-${{ env.MOLD_VERSION }}-${{ hashFiles('rust-toolchain.toml', 'rust/Cargo.lock', 'rust/Cargo.toml', 'rust/proofseam-kcheck-core/**', 'rust/proofseam-kcheck/**') }}";
    assert.include(step("Save kcheck-mutants target cache"), mutantKey);
    assert.include(mutantCache, mutantKey);
    assert.notInclude(mutantCache, "restore-keys:");
    assert.include(mutantCache, "id: kcheck-mutants-cache");
    const normalize = step("Normalize kcheck source mtimes");
    assert.include(
      normalize,
      "if: steps.kcheck-mutants-cache.outputs.cache-hit == 'true'"
    );
    assert.include(
      normalize,
      "git ls-files -z -- rust/proofseam-kcheck-core rust/proofseam-kcheck | xargs -0 touch -h -d @1 --"
    );
    assert.isBelow(wf.indexOf(mutantCache), wf.indexOf(normalize));
    assert.isBelow(
      wf.indexOf(normalize),
      wf.indexOf(step("Check formal models"))
    );
    const dogfoodStep = step("Dogfood");
    assert.include(dogfoodStep, "if: matrix.shard.dogfood == true");
    assert.include(
      dogfoodStep,
      "DOGFOOD_MODULES: ${{ matrix.shard.dogfood_modules }}"
    );
    assert.include(
      dogfoodStep,
      "DOGFOOD_EXTRAS: ${{ matrix.shard.dogfood_extras }}"
    );
    assert.include(dogfoodStep, 'vp run dogfood "${args[@]}"');
    assert.include(step("Check Lean"), "if: matrix.shard.lean == true");
    for (const command of [
      "vp run lean:check\n",
      "vp test run --project integration-sdf ",
      "vp run kcheck:self-check",
    ])
      assert.include(step("Check Lean"), command);
    const coreStep = step("Check core MBT");
    assert.include(coreStep, "if: matrix.shard.core_mbt == true");
    assert.include(coreStep, "CORE_SHARD: ${{ matrix.shard.core_shard }}");
    assert.include(coreStep, "CORE_FILES: ${{ matrix.shard.core_files }}");
    assert.include(
      coreStep,
      'vp test run --project integration-witness --project integration-verifier --maxWorkers=4 --reporter=default --reporter=github-actions "${files[@]}"'
    );
    assert.include(
      coreStep,
      'vp test run --project integration-witness --project integration-verifier --shard "$CORE_SHARD" --maxWorkers=4 --reporter=default --reporter=github-actions'
    );
    assert.include(
      step("Check formal models"),
      "if: matrix.shard.formal == true"
    );
    assert.include(
      wf,
      "fetch-depth: ${{ (matrix.shard.dogfood == true || (matrix.shard.formal == true && matrix.shard.formal_scoped == true && !matrix.shard.formal_targets)) && '0' || '1' }}"
    );
    assert.include(step("Check formal models"), 'CARGO_INCREMENTAL: "1"');
    const formalStep = step("Check formal models");
    for (const line of [
      'FORMAL_JOBS: "3"',
      "FORMAL_SCOPED: ${{ matrix.shard.formal_scoped }}",
      "FORMAL_SLOTS: ${{ matrix.shard.formal_slots }}",
      "FORMAL_TOTAL: ${{ matrix.shard.formal_total }}",
      "FORMAL_TARGETS: ${{ matrix.shard.formal_targets }}",
    ])
      assert.include(formalStep, line);
    const body = Str.replaceAll(
      /^ {10}/gmu,
      ""
    )(Str.split("run: |\n")(formalStep)[1] ?? "");
    const runFormalStep = (input: {
      readonly slots: string;
      readonly scoped: string;
      readonly base: string;
      readonly failing: string;
      readonly targets?: string;
    }) =>
      withTempRoot((root) => {
        const calls = path.join(root, "calls");
        fs.writeFileSync(calls, "");
        fs.writeFileSync(
          path.join(root, "vp"),
          '#!/usr/bin/env bash\nprintf "%s\\n" "$*" >> "$CALLS"\n[ "${*: -1}" != "$FAILING" ]\n',
          { mode: 0o755 }
        );
        fs.writeFileSync(
          path.join(root, "git"),
          '#!/usr/bin/env bash\nif [ "$1" = merge-base ]; then printf "%s" "$BASE"; else printf "%s\\0" "$DIFF"; fi\n',
          { mode: 0o755 }
        );
        const result = spawnSync("bash", ["-c", body], {
          encoding: "utf8",
          env: {
            PATH: `${root}:${readPath}`,
            CALLS: calls,
            FAILING: input.failing,
            BASE: input.base,
            DIFF: "packages/core/src/verifier/sandbox.ts",
            FORMAL_JOBS: "3",
            FORMAL_SCOPED: input.scoped,
            FORMAL_SLOTS: input.slots,
            FORMAL_TOTAL: "9",
            FORMAL_TARGETS: input.targets ?? "",
          },
        });
        return {
          ok: result.status === 0,
          calls: Arr.filter(
            Str.split("\n")(readUtf8(calls)),
            Str.isNonEmpty
          ).sort(),
        };
      });
    const stepVerdict = yield* exhaustive({
      axes: {
        slots: ["2", "1 4 7 9", "", "1 x", "0 1"] as const,
        scoped: ["true", "false", ""] as const,
        base: ["", "base"] as const,
        failing: ["", "4/9"] as const,
      },
      prop: ({ slots, scoped, base, failing }) =>
        Effect.sync(() => {
          const label = JSON.stringify({ slots, scoped, base, failing });
          const valid = slots === "2" || slots === "1 4 7 9";
          const unsharded = scoped === "true" && base === "";
          const prefix =
            scoped === "true"
              ? "exec formal --changed packages/core/src/verifier/sandbox.ts --shard "
              : "exec formal --shard ";
          const got = runFormalStep({ slots, scoped, base, failing });
          assert.strictEqual(
            got.ok,
            valid && (unsharded || !(failing === "4/9" && slots === "1 4 7 9")),
            label
          );
          const expected = unsharded
            ? ["exec formal"]
            : Arr.map(Str.split(" ")(slots), (slot) => `${prefix}${slot}/9`);
          assert.deepStrictEqual(got.calls, valid ? expected : [], label);
        }),
    });
    assert.strictEqual(stepVerdict._tag, "Passed", JSON.stringify(stepVerdict));
    const targeted = runFormalStep({
      slots: "1",
      scoped: "true",
      base: "",
      failing: "",
      targets: "packages/core/src/contract/solana-tx-envelope.mbt.test.ts",
    });
    assert.isTrue(targeted.ok);
    assert.deepStrictEqual(targeted.calls, [
      "exec formal --changed packages/core/src/contract/solana-tx-envelope.mbt.test.ts --shard 1/9",
    ]);
    const actions = Arr.fromIterable(
      Str.matchAll(wf, /^\s*(?:- )?uses: (\S+)$/gmu)
    );
    assert.isAbove(actions.length, 0);
    for (const [, action] of actions)
      assert.match(action ?? "", /^[\w./-]+@[0-9a-f]{40}$/u);
    assert.notMatch(wf, /:\s*write(?:-all)?\b/u);
  });
