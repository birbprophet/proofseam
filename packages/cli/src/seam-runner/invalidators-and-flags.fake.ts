import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import { runCli } from "../index.ts";
import type { SeamCommandExecutor } from "../seam-runner-exec.ts";
import { runSeamRunner } from "../seam-runner.ts";
import { VALID_WASM, writeBytes } from "./fixtures.fake.ts";

export const testInvalidatorsAndFlags = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      const gWs = fs.mkdtempSync(path.join(dir, "global-inv-"));
      const gCache = path.join(gWs, ".cache");
      putFile(gWs)("src/math.ts", "export function calc() { return 1; }\n");
      putFile(gWs)("tsconfig.json", '{"compilerOptions":{"strict":true}}\n');
      const gManifest: C.SeamRunnerManifest = {
        schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
        globalInvalidators: ["tsconfig.json"],
        seams: [
          {
            id: "seam-calc",
            kind: "wasm",
            anchors: [{ file: "src/math.ts", symbol: "calc" }],
            command: ["fake-build"],
            artifacts: [{ relPath: "build/calc.wasm", kind: "wasm" }],
          },
        ],
      };
      let gCalls = 0;
      const gExec: SeamCommandExecutor = ({ cwd }) =>
        Effect.sync(() => {
          gCalls += 1;
          writeBytes({
            root: cwd,
            rel: "build/calc.wasm",
            bytes: new Uint8Array([
              0x00,
              0x61,
              0x73,
              0x6d,
              0x01,
              0x00,
              0x00,
              0x00,
              gCalls,
            ]),
          });
          return {
            exitCode: 0,
            timedOut: false,
            elapsedMs: 1,
            output: "ok",
          };
        });

      const gRun1 = yield* runSeamRunner({
        cwd: gWs,
        manifest: gManifest,
        cacheDir: gCache,
        executor: gExec,
      });
      assert.isTrue(gRun1.ok);
      assert.strictEqual(gCalls, 1);
      assert.strictEqual(gRun1.seams[0]?.status, "passed");

      fs.rmSync(path.join(gWs, "build"), { recursive: true, force: true });
      const gHit = yield* runSeamRunner({
        cwd: gWs,
        manifest: gManifest,
        cacheDir: gCache,
        executor: gExec,
      });
      assert.isTrue(gHit.ok);
      assert.strictEqual(gCalls, 1);
      assert.strictEqual(gHit.seams[0]?.status, "cached");
      assert.strictEqual(gHit.seams[0]?.cacheKey, gRun1.seams[0]?.cacheKey);

      putFile(gWs)("tsconfig.json", '{"compilerOptions":{"strict":false}}\n');
      fs.rmSync(path.join(gWs, "build"), { recursive: true, force: true });
      const gChanged = yield* runSeamRunner({
        cwd: gWs,
        manifest: gManifest,
        cacheDir: gCache,
        changedFiles: ["tsconfig.json"],
        executor: gExec,
      });
      assert.isTrue(gChanged.ok);
      assert.strictEqual(gCalls, 2);
      assert.strictEqual(gChanged.seams[0]?.status, "passed");
      assert.strictEqual(gChanged.seams[0]?.cacheStatus, "miss");
      assert.notStrictEqual(
        gChanged.seams[0]?.cacheKey,
        gRun1.seams[0]?.cacheKey
      );

      const badGlobalVerdict = yield* exhaustive({
        axes: {
          fault: ["missing", "symlink", "directory"] as const,
        },
        prop: ({ fault }) =>
          Effect.gen(function* () {
            const ws = fs.mkdtempSync(path.join(dir, `gfail-${fault}-`));
            putFile(ws)(
              "src/math.ts",
              "export function calc() { return 1; }\n"
            );
            const target = path.join(ws, "tsconfig.json");
            if (fault === "symlink") {
              putFile(ws)("decoy.json", "{}");
              fs.symlinkSync(path.join(ws, "decoy.json"), target);
            } else if (fault === "directory") {
              fs.mkdirSync(target, { recursive: true });
            }
            let calls = 0;
            const rep = yield* runSeamRunner({
              cwd: ws,
              manifest: gManifest,
              cacheDir: gCache,
              executor: () =>
                Effect.sync(() => {
                  calls += 1;
                  return {
                    exitCode: 0,
                    timedOut: false,
                    elapsedMs: 1,
                    output: "ok",
                  };
                }),
            });
            assert.isFalse(rep.ok, fault);
            assert.strictEqual(calls, 0, fault);
            assert.strictEqual(rep.seams[0]?.status, "failed", fault);
            assert.isFalse(
              fs.existsSync(path.join(ws, "build/calc.wasm")),
              fault
            );
          }),
      });
      assert.strictEqual(badGlobalVerdict._tag, "Passed");

      const eWs = fs.mkdtempSync(path.join(dir, "extra-inputs-"));
      putFile(eWs)("src/base.ts", "export const baseVal = 1;\n");
      putFile(eWs)("src/dep.ts", "export const depVal = 2;\n");
      putFile(eWs)("src/other.ts", "export const otherVal = 3;\n");
      putFile(eWs)("config.json", '{"v":1}\n');
      const eManifest: C.SeamRunnerManifest = {
        schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
        seams: [
          {
            id: "seam-base",
            kind: "contract",
            anchors: [{ file: "src/base.ts", symbol: "baseVal" }],
            command: [process.execPath, "-e", "process.exit(0)"],
            cache: {
              toolchain: { node: "22" },
              extraInputs: ["config.json"],
            },
          },
          {
            id: "seam-dep",
            kind: "trace",
            anchors: [{ file: "src/dep.ts", symbol: "depVal" }],
            dependsOn: ["seam-base"],
            command: [process.execPath, "-e", "process.exit(0)"],
          },
          {
            id: "seam-other",
            kind: "contract",
            anchors: [{ file: "src/other.ts", symbol: "otherVal" }],
            command: [process.execPath, "-e", "process.exit(0)"],
          },
        ],
      };
      putFile(eWs)("proofseam.seams.json", JSON.stringify(eManifest));
      const extraRun1 = yield* runCli([
        "seam-run",
        "--cwd",
        eWs,
        "--changed",
        "config.json",
        "--json",
      ]);
      assert.strictEqual(extraRun1.exitCode, 0, extraRun1.output);
      assert.isDefined(extraRun1.seamRun);
      assert.deepStrictEqual(extraRun1.seamRun.scope.selectedSeams, [
        "seam-base",
        "seam-dep",
      ]);
      assert.deepStrictEqual(extraRun1.seamRun.scope.skippedSeams, [
        "seam-other",
      ]);
      assert.strictEqual(extraRun1.seamRun.counts.passed, 2);
      assert.strictEqual(extraRun1.seamRun.counts.skipped, 1);

      const baseKeyV1 = extraRun1.seamRun.seams.find(
        (s) => s.seamId === "seam-base"
      )?.cacheKey;
      putFile(eWs)("config.json", '{"v":2}\n');
      const extraRun2 = yield* runCli([
        "seam-run",
        "--cwd",
        eWs,
        "--changed",
        "config.json",
        "--json",
      ]);
      assert.strictEqual(extraRun2.exitCode, 0, extraRun2.output);
      assert.isDefined(extraRun2.seamRun);
      const baseOutcomeV2 = extraRun2.seamRun.seams.find(
        (s) => s.seamId === "seam-base"
      );
      assert.strictEqual(baseOutcomeV2?.status, "passed");
      assert.strictEqual(baseOutcomeV2?.cacheStatus, "miss");
      assert.notStrictEqual(baseOutcomeV2?.cacheKey, baseKeyV1);

      const leanWs = fs.mkdtempSync(path.join(dir, "lean-multi-"));
      putFile(leanWs)("lean/Main.lean", "public import all SubA SubB\n");
      putFile(leanWs)(
        "lean/SubA.lean",
        "namespace Alpha\ntheorem theoremA : Nat := 1\nend Alpha\n"
      );
      putFile(leanWs)(
        "lean/SubB.lean",
        "namespace Beta\ntheorem theoremB : Nat := 2\nend Beta\n"
      );
      const leanManifest: C.SeamRunnerManifest = {
        schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
        seams: [
          {
            id: "lean-alpha",
            kind: "lean-olean",
            anchors: [{ file: "lean/Main.lean", symbol: "Alpha.theoremA" }],
            command: ["fake-lean-a"],
          },
          {
            id: "lean-beta",
            kind: "lean-olean",
            anchors: [{ file: "lean/Main.lean", symbol: "Beta.theoremB" }],
            command: ["fake-lean-b"],
          },
        ],
      };
      const leanRan: Array<string> = [];
      const leanRes = yield* runSeamRunner({
        cwd: leanWs,
        manifest: leanManifest,
        changedFiles: ["lean/SubB.lean"],
        noCache: true,
        executor: ({ seam }) =>
          Effect.sync(() => {
            leanRan.push(seam.id);
            return {
              exitCode: 0,
              timedOut: false,
              elapsedMs: 1,
              output: "ok",
            };
          }),
      });
      assert.isTrue(leanRes.ok);
      assert.deepStrictEqual(leanRes.scope.selectedSeams, ["lean-beta"]);
      assert.deepStrictEqual(leanRan, ["lean-beta"]);

      const cmdWs = fs.mkdtempSync(path.join(dir, "flags-argv-"));
      const cmdCache = path.join(cmdWs, ".cache");
      putFile(cmdWs)("src/check.ts", "export const ok = true;\n");
      const makeCmdManifest = (
        flags: ReadonlyArray<string>,
        command: readonly [string, ...Array<string>]
      ): C.SeamRunnerManifest => ({
        schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
        seams: [
          {
            id: "seam-cmd",
            kind: "wasm",
            anchors: [{ file: "src/check.ts", symbol: "ok" }],
            command,
            artifacts: [{ relPath: "out/cmd.wasm", kind: "wasm" }],
            cache: {
              toolchain: { node: "22" },
              flags,
            },
          },
        ],
      });
      let cmdCalls = 0;
      const cmdExec: SeamCommandExecutor = ({ cwd }) =>
        Effect.sync(() => {
          cmdCalls += 1;
          writeBytes({ root: cwd, rel: "out/cmd.wasm", bytes: VALID_WASM });
          return {
            exitCode: 0,
            timedOut: false,
            elapsedMs: 1,
            output: "ok",
          };
        });

      const cmdA = yield* runSeamRunner({
        cwd: cmdWs,
        manifest: makeCmdManifest([], ["node", "check.js"]),
        cacheDir: cmdCache,
        executor: cmdExec,
      });
      assert.isTrue(cmdA.ok);
      assert.strictEqual(cmdCalls, 1);
      assert.strictEqual(cmdA.seams[0]?.status, "passed");

      fs.rmSync(path.join(cmdWs, "out"), { recursive: true, force: true });
      const cmdB = yield* runSeamRunner({
        cwd: cmdWs,
        manifest: makeCmdManifest(["node"], ["check.js"]),
        cacheDir: cmdCache,
        executor: cmdExec,
      });
      assert.isTrue(cmdB.ok);
      assert.strictEqual(cmdCalls, 2);
      assert.strictEqual(cmdB.seams[0]?.status, "passed");
      assert.strictEqual(cmdB.seams[0]?.cacheStatus, "miss");
      assert.notStrictEqual(cmdB.seams[0]?.cacheKey, cmdA.seams[0]?.cacheKey);
    })
  ).pipe(Effect.provide(NodeServices.layer));
