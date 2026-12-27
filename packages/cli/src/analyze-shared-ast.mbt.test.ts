import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { planSourceFixes, runAnalyzeReport } from "./analyze.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";

const TIMEOUT = 60_000;

const PLAN_CASES = [
  {
    name: "pure-eval",
    source: 'export const two = eval("1 + 1");\n',
  },
  {
    name: "pure-function",
    source: 'export const add = new Function("a", "b", "return a + b");\n',
  },
  {
    name: "jsx-in-js",
    source: 'export const view = () => <div data={eval("1 + 1")} />;\n',
  },
  {
    name: "broken",
    source: "export const broken = (;\n",
  },
  {
    name: "clean",
    source: "export const ok = (a, b) => a + b;\n",
  },
] as const;

it.effect(
  "planSourceFixes produces identical edits when given a shared parseJsSync result",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          ext: [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"],
          item: PLAN_CASES,
        } as const,
        prop: ({ ext, item }) =>
          Effect.sync(() => {
            const filename = `src/sample${ext}`;
            const parsed = W.parseJsSync({ filename, source: item.source });
            const fresh = planSourceFixes({ filename, source: item.source });
            const shared = planSourceFixes({
              filename,
              source: item.source,
              parsed,
            });
            assert.deepStrictEqual(shared, fresh);
            if (ext === ".js" && item.name === "jsx-in-js") {
              assert.strictEqual(shared.length, 0);
              const diags = W.collectDiagnostics({
                filename,
                source: item.source,
                parsed,
              });
              assert.isTrue(
                Arr.some(diags, (d) => d.code === "PROOFSEAM_UNSAFE_CODE")
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.live(
  "runAnalyzeReport invalidates cached AST only for rewritten files and keeps exact diagnostic parity",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const cwd = fs.mkdtempSync(path.join(dir, "analyze-shared-"));
        putFile(cwd)(
          "src/math/fixable.ts",
          'export const two = eval("1 + 1");\n'
        );
        putFile(cwd)(
          "src/math/magic.ts",
          "export const fee = (amount: bigint) => (amount * 30n) / 10_000n;\n"
        );
        putFile(cwd)(
          "src/app/nondet.ts",
          "export const stamp = () => Date.now();\n"
        );
        putFile(cwd)("src/app/jsx.js", "export const view = () => <div />;\n");
        putFile(cwd)(
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            witness: { mathPaths: ["src/math/**"] },
          })
        );

        const dry = yield* runAnalyzeReport({
          cwd,
          fix: true,
          dryRun: true,
        });
        assert.strictEqual(dry.report.appliedFixes, 0);
        assert.strictEqual(dry.report.fixes.length, 1);

        const fixed = yield* runAnalyzeReport({
          cwd,
          fix: true,
        });
        assert.strictEqual(fixed.report.appliedFixes, 1);
        assert.strictEqual(fixed.report.fixes.length, 1);
        assert.isFalse(
          Arr.some(
            fixed.report.findings,
            (f) =>
              f.file === "src/math/fixable.ts" &&
              f.code === "PROOFSEAM_UNSAFE_CODE"
          )
        );
        assert.isTrue(
          Arr.some(
            fixed.report.findings,
            (f) =>
              f.file === "src/math/fixable.ts" &&
              f.code === "PROOFSEAM_MAGIC_CONSTANT"
          )
        );
        assert.isTrue(
          Arr.some(
            fixed.report.findings,
            (f) =>
              f.file === "src/math/magic.ts" &&
              f.code === "PROOFSEAM_MAGIC_CONSTANT"
          )
        );
        assert.isTrue(
          Arr.some(
            fixed.report.findings,
            (f) =>
              f.file === "src/app/nondet.ts" &&
              f.code === "PROOFSEAM_NONDETERMINISM"
          )
        );

        const after = yield* runAnalyzeReport({ cwd });
        assert.deepStrictEqual(after.report.findings, fixed.report.findings);
      })
    ),
  TIMEOUT
);
