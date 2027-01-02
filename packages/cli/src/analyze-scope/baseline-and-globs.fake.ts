import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import { runCli } from "../index.ts";
import { callMcpTool } from "../mcp.ts";
import {
  analyzeScopeOps,
  BASELINE,
  disclosed,
  FIXABLE,
  LOUD,
  LOUD_FILES,
  readUtf8,
  reportOf,
  sealedFiles,
  TREE,
} from "./fixtures.fake.ts";

const { analyze, configure, plant } = analyzeScopeOps;

export const registerBaselineAndGlobTests = () => {
  it.live(
    "a scoped baseline update keeps out-of-scope entries and a refused scope writes nothing",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const tools = ["cli", "witness"] as const;
          const fixedFiles = ["app/ui.ts", "lib/clock.ts"] as const;
          const scopes = ["none", "lib", "app", "typo"] as const;
          const actions = ["update", "check", "init", "fix"] as const;
          const completedSkipped = new Set<string>();
          const completedAccepted = new Set<string>();
          const completedInitAccepted = new Set<string>();
          const completedInitRefused = new Set<string>();
          const completedNonInit = new Set<string>();
          const verdict = yield* exhaustive({
            axes: {
              tool: tools,
              fixed: fixedFiles,
              scope: scopes,
              action: actions,
            },
            prop: ({ tool, fixed, scope, action }) =>
              Effect.gen(function* () {
                const key = `${tool}:${fixed}:${scope}:${action}`;
                if (tool === "witness" && action === "fix") {
                  completedSkipped.add(key);
                } else {
                  const cwd = plant(dir, {
                    ...TREE,
                    "lib/two.ts": FIXABLE,
                    "app/two.ts": FIXABLE,
                  });
                  const all = [
                    ...LOUD_FILES,
                    "app/two.ts",
                    "lib/two.ts",
                  ].sort();
                  const run = (args: ReadonlyArray<string>) =>
                    tool === "cli"
                      ? Effect.option(
                          runCli(["analyze", "--cwd", cwd, ...args])
                        )
                      : Effect.option(
                          W.runCli(["analyze", "--cwd", cwd, ...args])
                        );
                  if (action !== "init") {
                    yield* run(["--baseline", "init"]);
                    assert.deepStrictEqual(sealedFiles(cwd), all);
                    putFile(cwd)(fixed, "export const calm = 1;\n");
                  }
                  const inScope = (file: string) =>
                    scope === "none" || Str.startsWith(`${scope}/`)(file);
                  const ran = yield* run([
                    ...(action === "fix" ? ["--fix"] : []),
                    ...(action === "update" || action === "init"
                      ? ["--baseline", action]
                      : []),
                    ...(scope === "none" ? [] : ["--include", `${scope}/**`]),
                  ]);
                  const refused = scope === "typo";
                  assert.strictEqual(Option.isNone(ran), refused);
                  if (Option.isSome(ran)) {
                    assert.strictEqual(ran.value.exitCode, 0, ran.value.output);
                    assert.strictEqual(
                      disclosed(ran.value.output).length,
                      scope === "none" ? 0 : 1,
                      ran.value.output
                    );
                    completedAccepted.add(key);
                  }
                  for (const file of ["app/two.ts", "lib/two.ts"])
                    assert.strictEqual(
                      readUtf8(path.join(cwd, file)) === FIXABLE,
                      action !== "fix" || !inScope(file)
                    );
                  if (action === "init") {
                    assert.strictEqual(
                      fs.existsSync(path.join(cwd, BASELINE)),
                      !refused
                    );
                    if (!refused) {
                      assert.deepStrictEqual(
                        sealedFiles(cwd),
                        Arr.filter(all, inScope)
                      );
                      completedInitAccepted.add(key);
                    } else {
                      completedInitRefused.add(key);
                    }
                  } else {
                    assert.deepStrictEqual(
                      sealedFiles(cwd),
                      action === "update" && inScope(fixed)
                        ? Arr.filter(all, (f) => f !== fixed)
                        : all
                    );
                    completedNonInit.add(key);
                  }
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const allCells = Arr.flatMap(tools, (tool) =>
            Arr.flatMap(fixedFiles, (fixed) =>
              Arr.flatMap(scopes, (scope) =>
                Arr.map(actions, (action) => ({
                  key: `${tool}:${fixed}:${scope}:${action}`,
                  tool,
                  scope,
                  action,
                }))
              )
            )
          );
          const runnable = Arr.filter(
            allCells,
            (c) => !(c.tool === "witness" && c.action === "fix")
          );
          assert.sameMembers(
            [...completedSkipped],
            Arr.map(
              Arr.filter(
                allCells,
                (c) => c.tool === "witness" && c.action === "fix"
              ),
              (c) => c.key
            )
          );
          assert.sameMembers(
            [...completedAccepted],
            Arr.map(
              Arr.filter(runnable, (c) => c.scope !== "typo"),
              (c) => c.key
            )
          );
          assert.sameMembers(
            [...completedInitAccepted],
            Arr.map(
              Arr.filter(
                runnable,
                (c) => c.action === "init" && c.scope !== "typo"
              ),
              (c) => c.key
            )
          );
          assert.sameMembers(
            [...completedInitRefused],
            Arr.map(
              Arr.filter(
                runnable,
                (c) => c.action === "init" && c.scope === "typo"
              ),
              (c) => c.key
            )
          );
          assert.sameMembers(
            [...completedNonInit],
            Arr.map(
              Arr.filter(runnable, (c) => c.action !== "init"),
              (c) => c.key
            )
          );
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.live(
    "invalid globs and an invalid config are refused, and an excluded path never hides its other name",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const globs = [
            "../x/**",
            "/etc/**",
            "a/../b",
            "{a,b}",
            "a//b",
          ] as const;
          const fields = ["include", "exclude"] as const;
          const vias = ["flag", "config", "mcp", "witness"] as const;
          const completedMcp = new Set<string>();
          const completedWitness = new Set<string>();
          const completedCli = new Set<string>();
          const verdict = yield* exhaustive({
            axes: {
              glob: globs,
              field: fields,
              via: vias,
            },
            prop: ({ glob, field, via }) =>
              Effect.gen(function* () {
                const key = `${glob}:${field}:${via}`;
                const cwd = plant(dir);
                if (via === "mcp") {
                  for (const list of [[glob], []]) {
                    const called = yield* Effect.fromResult(
                      yield* callMcpTool("proofseam_analyze", {
                        cwd,
                        [field]: list,
                      })
                    );
                    assert.isTrue(called.isError);
                  }
                  completedMcp.add(key);
                  return;
                }
                if (via === "witness") {
                  const ran = yield* Effect.result(
                    W.runCli(["analyze", "--cwd", cwd, `--${field}`, glob])
                  );
                  assert.isTrue(Result.isFailure(ran));
                  completedWitness.add(key);
                  return;
                }
                if (via === "config") configure(cwd, { [field]: [glob] });
                const ran = yield* analyze(
                  cwd,
                  via === "flag" ? [`--${field}`, glob] : ["--preview"]
                );
                assert.strictEqual(
                  Result.isFailure(ran) ? ran.failure.code : "accepted",
                  via === "flag" ? "usage" : "config"
                );
                completedCli.add(key);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const expectedFor = (pick: ReadonlyArray<(typeof vias)[number]>) =>
            Arr.flatMap(globs, (glob) =>
              Arr.flatMap(fields, (field) =>
                Arr.map(pick, (via) => `${glob}:${field}:${via}`)
              )
            );
          assert.sameMembers([...completedMcp], expectedFor(["mcp"]));
          assert.sameMembers([...completedWitness], expectedFor(["witness"]));
          assert.sameMembers(
            [...completedCli],
            expectedFor(["flag", "config"])
          );

          const stray = yield* Effect.result(
            W.runCli(["a.lean", "b.lean", "--include", "src/**"])
          );
          assert.include(
            Result.isFailure(stray) ? stray.failure.message : "",
            "need analyze"
          );

          const linked = plant(dir, { "real/clock.ts": LOUD });
          fs.mkdirSync(path.join(linked, "alias"));
          fs.symlinkSync(
            "../real/clock.ts",
            path.join(linked, "alias/clock.ts")
          );
          for (const [name, shown] of [
            ["real", "alias/clock.ts"],
            ["alias", "real/clock.ts"],
          ] as const) {
            const report = yield* reportOf(
              yield* analyze(linked, ["--exclude", `${name}/**`])
            );
            assert.deepStrictEqual(
              Arr.map(report.findings, (f) => f.file),
              [shown]
            );
          }

          const shown = yield* runCli([
            "analyze",
            "--cwd",
            plant(dir),
            "--include",
            "lib/calc.ts",
            "--exclude",
            "app/**",
          ]);
          assert.include(
            shown.output,
            "Scanned 1 file(s) in scope: include lib/calc.ts; exclude app/**"
          );
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
