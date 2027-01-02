import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { planSourceFixes, runAnalyzeReport } from "../analyze.ts";
import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import { runCli } from "../index.ts";
import { analyzeScopeOps, BASELINE, LOUD, readUtf8 } from "./fixtures.fake.ts";

const { configure, plant } = analyzeScopeOps;

export const registerParseAndBudgetTests = () => {
  it.live(
    "shared parse reuse preserves planSourceFixes, fails closed on mismatch, and invalidates rewritten files",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const cases = [
            {
              name: "pure-eval",
              source: 'export const two = eval("1 + 1");\n',
            },
            {
              name: "pure-function",
              source:
                'export const add = new Function("a", "b", "return a + b");\n',
            },
            {
              name: "jsx-in-js",
              source:
                'export const view = () => <div data={eval("1 + 1")} />;\n',
            },
            {
              name: "broken",
              source: "export const broken = (;\n",
            },
          ] as const;
          const planVerdict = yield* exhaustive({
            axes: {
              ext: [
                ".ts",
                ".tsx",
                ".mts",
                ".cts",
                ".js",
                ".jsx",
                ".mjs",
                ".cjs",
              ] as const,
              item: cases,
            },
            prop: ({ ext, item }) =>
              Effect.sync(() => {
                const filename = `src/sample${ext}`;
                const parsed = W.parseJsSync({ filename, source: item.source });
                const fresh = planSourceFixes({
                  filename,
                  source: item.source,
                });
                const shared = planSourceFixes({
                  filename,
                  source: item.source,
                  parsed,
                });
                assert.deepStrictEqual(shared, fresh);
                if (ext === ".js" && item.name === "jsx-in-js")
                  assert.strictEqual(shared.length, 0);
              }),
          });
          assert.strictEqual(
            planVerdict._tag,
            "Passed",
            JSON.stringify(planVerdict)
          );

          const evalOne = 'export const x = eval("1");\n';
          const evalTwo = 'export const x = eval("2");\n';
          const parsedOne = W.parseJsSync({
            filename: "src/a.ts",
            source: evalOne,
          });
          const cloned = { ...parsedOne };
          const jsxSource =
            'export const view = () => <div data={eval("1 + 1")} />;\n';
          const jsxFallback = W.parseJsSync({
            filename: "src/view.jsx",
            source: jsxSource,
          });
          const mismatchVerdict = yield* exhaustive({
            axes: {
              mode: ["source", "clone", "jsx-fallback"] as const,
            },
            prop: ({ mode }) =>
              Effect.sync(() => {
                if (mode === "jsx-fallback") {
                  assert.deepStrictEqual(
                    planSourceFixes({
                      filename: "src/view.js",
                      source: jsxSource,
                      parsed: jsxFallback,
                    }),
                    []
                  );
                  return;
                }
                const supplied = mode === "source" ? parsedOne : cloned;
                const got = planSourceFixes({
                  filename: "src/a.ts",
                  source: evalTwo,
                  parsed: supplied,
                });
                assert.deepStrictEqual(
                  got,
                  planSourceFixes({ filename: "src/a.ts", source: evalTwo })
                );
                assert.strictEqual(got[0]?.replacement, "(2)");
              }),
          });
          assert.strictEqual(
            mismatchVerdict._tag,
            "Passed",
            JSON.stringify(mismatchVerdict)
          );

          const modeVerdict = yield* exhaustive({
            axes: { dryRun: [true, false] as const },
            prop: ({ dryRun }) =>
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
                putFile(cwd)("src/app/nondet.ts", LOUD);
                putFile(cwd)(
                  "src/app/jsx.js",
                  "export const view = () => <div />;\n"
                );
                configure(cwd, { mathPaths: ["src/math/**"] });
                const res = yield* runAnalyzeReport({ cwd, fix: true, dryRun });
                assert.strictEqual(res.report.appliedFixes, dryRun ? 0 : 1);
                assert.strictEqual(res.report.fixes.length, 1);
                if (!dryRun) {
                  assert.isFalse(
                    Arr.some(
                      res.report.findings,
                      (f) =>
                        f.file === "src/math/fixable.ts" &&
                        f.code === "PROOFSEAM_UNSAFE_CODE"
                    )
                  );
                  assert.isTrue(
                    Arr.some(
                      res.report.findings,
                      (f) =>
                        f.file === "src/math/fixable.ts" &&
                        f.code === "PROOFSEAM_MAGIC_CONSTANT"
                    )
                  );
                }
              }),
          });
          assert.strictEqual(
            modeVerdict._tag,
            "Passed",
            JSON.stringify(modeVerdict)
          );
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.live(
    "both analyzers refuse exhausted obligations without creating or updating a matching baseline",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const file = "budget.mbt.test.ts";
          const header = 'import { assert } from "vitest";';
          const call =
            "checkTape({ gen: () => 1, prop: (x) => assert(x === x) });";
          const suffix =
            "const a = () => {" +
            Str.repeat(500)("void {};") +
            "};" +
            Str.repeat(80)("a();") +
            Str.repeat(1001)("false && 0;");
          const cases = yield* exhaustive({
            axes: {
              tool: ["cli", "witness"] as const,
              variant: ["flat", "cr"] as const,
            },
            prop: ({ tool, variant }) =>
              Effect.gen(function* () {
                const inputs = {
                  flat:
                    'eval("1");\n' +
                    header +
                    "\n" +
                    call +
                    "\n1" +
                    Str.repeat(2_000)("+1"),
                  cr: Arr.join([header, call, call, suffix], "\r"),
                };
                const cwd = plant(dir, { [file]: inputs[variant] });
                const target = path.join(cwd, BASELINE);
                const args = ["analyze", "--cwd", cwd, "--baseline", "init"];
                const result =
                  tool === "cli" ? yield* runCli(args) : yield* W.runCli(args);
                assert.strictEqual(result.exitCode, 2);
                assert.isFalse(fs.existsSync(target));
                if (variant === "flat") {
                  assert.include(
                    result.output,
                    `PROOFSEAM_UNSAFE_CODE ${file}:1:`
                  );
                  assert.strictEqual(
                    Str.split(
                      result.output,
                      `PROOFSEAM_UNRESOLVED_OBLIGATION ${file}:1:`
                    ).length,
                    2
                  );
                }
                if (variant === "cr") {
                  for (const line of [2, 3])
                    assert.include(
                      result.output,
                      `PROOFSEAM_VACUOUS_OBLIGATION ${file}:${String(line)}:`
                    );
                  assert.include(result.output, "work-limit budget exhausted");
                }
              }),
          });
          assert.strictEqual(cases._tag, "Passed", JSON.stringify(cases));
          const parser = yield* exhaustive({
            axes: {
              tool: ["cli", "witness"] as const,
              action: ["check", "update"] as const,
            },
            prop: ({ tool, action }) =>
              Effect.gen(function* () {
                const cwd = plant(dir, { [file]: "checkTape({" });
                const run = (mode: string) => {
                  const args = ["analyze", "--cwd", cwd];
                  if (mode !== "check") args.push("--baseline", mode);
                  return tool === "cli" ? runCli(args) : W.runCli(args);
                };
                assert.strictEqual((yield* run("init")).exitCode, 0);
                assert.strictEqual((yield* run(action)).exitCode, 0);
                const target = path.join(cwd, BASELINE);
                const before = readUtf8(target);
                putFile(cwd)(
                  file,
                  "checkTape(" +
                    Str.repeat(2_000)("(") +
                    "1" +
                    Str.repeat(2_001)(")")
                );
                const result = yield* run(action);
                assert.strictEqual(result.exitCode, 2);
                assert.include(
                  result.output,
                  "PROOFSEAM_UNRESOLVED_OBLIGATION"
                );
                assert.strictEqual(readUtf8(target), before);
              }),
          });
          assert.strictEqual(parser._tag, "Passed", JSON.stringify(parser));
          const code = "PROOFSEAM_UNRESOLVED_OBLIGATION";
          const source = Arr.join([header, call, suffix], "\n");
          const baseline = JSON.stringify(
            yield* Effect.fromResult(
              C.makeBaselineManifest([
                { file, codes: [code, "PROOFSEAM_VACUOUS_OBLIGATION"] },
              ])
            )
          );
          const verdict = yield* exhaustive({
            axes: {
              tool: ["cli", "witness"] as const,
              action: ["init", "check", "update", "missing"] as const,
            },
            prop: ({ tool, action }) =>
              Effect.gen(function* () {
                const cwd = plant(dir, { [file]: source });
                const target = path.join(cwd, BASELINE);
                const hasBaseline = action === "check" || action === "update";
                if (hasBaseline) putFile(cwd)(BASELINE, baseline);
                const mode = action === "missing" ? "update" : action;
                const baselineMode = mode === "check" ? undefined : mode;
                const result =
                  tool === "cli"
                    ? yield* runAnalyzeReport({ cwd, baselineMode })
                    : yield* W.runAnalyze({ cwd, baselineMode });
                assert.strictEqual(result.exitCode, 2);
                const report =
                  "report" in result ? result.report : result.analysis;
                assert.isFalse(report.ok);
                assert.deepStrictEqual(
                  Arr.map(report.findings, (f) => f.code),
                  [code, "PROOFSEAM_VACUOUS_OBLIGATION"]
                );
                assert.isTrue(report.findings[0]?.refusal);
                assert.include(
                  report.findings[0].message,
                  "work-limit budget exhausted"
                );
                if ("report" in result) {
                  assert.isFalse(result.report.baseline.wrote);
                  assert.deepStrictEqual(
                    result.report.regressions,
                    Arr.take(result.report.findings, 1)
                  );
                }
                if (!hasBaseline) assert.isFalse(fs.existsSync(target));
                const args = ["analyze", "--cwd", cwd];
                if (mode !== "check") args.push("--baseline", mode);
                const text =
                  tool === "cli" ? yield* runCli(args) : yield* W.runCli(args);
                assert.strictEqual(text.exitCode, 2);
                assert.strictEqual(report.findings[1]?.line, 2);
                for (const f of report.findings)
                  assert.include(
                    text.output,
                    `${f.code} ${file}:${String(f.line)}: ${f.message}`
                  );
                if (action === "missing")
                  assert.include(text.output, "Baseline not found:");
                if (!hasBaseline) assert.isFalse(fs.existsSync(target));
                else assert.strictEqual(readUtf8(target), baseline);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
