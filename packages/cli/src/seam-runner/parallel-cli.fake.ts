import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import { runCli } from "../index.ts";
import type { SeamCommandExecutor } from "../seam-runner-exec.ts";
import { runSeamRunner, SEAM_RUN_USAGE } from "../seam-runner.ts";
import { VALID_WASM, writeBytes } from "./fixtures.fake.ts";

export const testParallelAndCli = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      const parWs = fs.mkdtempSync(path.join(dir, "parallel-"));
      putFile(parWs)("src/a.ts", "export const a = 1;\n");
      putFile(parWs)("src/b.ts", "export const b = 2;\n");
      putFile(parWs)("src/c.ts", "export const c = 3;\n");
      putFile(parWs)("src/d.ts", "export const d = 4;\n");
      const parManifest: C.SeamRunnerManifest = {
        schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
        concurrency: 3,
        seams: [
          {
            id: "s-a",
            kind: "contract",
            anchors: [{ file: "src/a.ts", symbol: "a" }],
            command: ["run-a"],
          },
          {
            id: "s-b",
            kind: "contract",
            anchors: [{ file: "src/b.ts", symbol: "b" }],
            command: ["run-b"],
          },
          {
            id: "s-c",
            kind: "contract",
            anchors: [{ file: "src/c.ts", symbol: "c" }],
            command: ["run-c"],
          },
          {
            id: "s-after",
            kind: "contract",
            anchors: [{ file: "src/d.ts", symbol: "d" }],
            dependsOn: ["s-a", "s-b"],
            command: ["run-after"],
          },
        ],
      };
      let active = 0;
      let maxActive = 0;
      const finished = new Set<string>();
      let depOrderOk = true;
      const parExecutor: SeamCommandExecutor = ({ seam }) =>
        Effect.gen(function* () {
          if (
            seam.id === "s-after" &&
            (!finished.has("s-a") || !finished.has("s-b"))
          )
            depOrderOk = false;
          active += 1;
          if (active > maxActive) maxActive = active;
          yield* Effect.sleep(Duration.millis(40));
          active -= 1;
          finished.add(seam.id);
          return {
            exitCode: 0,
            timedOut: false,
            elapsedMs: 40,
            output: seam.id,
          };
        });
      const parReport = yield* runSeamRunner({
        cwd: parWs,
        manifest: parManifest,
        noCache: true,
        executor: parExecutor,
      });
      assert.isTrue(parReport.ok);
      assert.isTrue(depOrderOk);
      assert.isAtLeast(maxActive, 2);
      assert.strictEqual(parReport.counts.passed, 4);

      const timeoutWs = fs.mkdtempSync(path.join(dir, "timeout-"));
      putFile(timeoutWs)("src/slow.ts", "export const slow = 1;\n");
      const slowManifest: C.SeamRunnerManifest = {
        schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
        seams: [
          {
            id: "slow-seam",
            kind: "native",
            anchors: [{ file: "src/slow.ts", symbol: "slow" }],
            command: [process.execPath, "-e", "setInterval(() => {}, 1000)"],
            wallClockCapMs: 120,
          },
        ],
      };
      const slowReport = yield* runSeamRunner({
        cwd: timeoutWs,
        manifest: slowManifest,
        cacheDir: path.join(timeoutWs, ".cache"),
      });
      assert.isFalse(slowReport.ok);
      assert.strictEqual(slowReport.seams[0]?.status, "timed-out");
      assert.isTrue(slowReport.seams[0]?.timedOut);
      assert.strictEqual(slowReport.counts.timedOut, 1);
      assert.isFalse(
        fs.existsSync(path.join(timeoutWs, ".cache", "entries")) &&
          fs.readdirSync(path.join(timeoutWs, ".cache", "entries")).length > 0
      );

      const budgetReport = yield* runSeamRunner({
        cwd: parWs,
        manifest: {
          ...parManifest,
          concurrency: 1,
          totalWallClockCapMs: 60,
        },
        noCache: true,
        executor: () =>
          Effect.gen(function* () {
            yield* Effect.sleep(Duration.millis(45));
            return {
              exitCode: 0,
              timedOut: false,
              elapsedMs: 45,
              output: "ok",
            };
          }),
      });
      assert.isFalse(budgetReport.ok);
      assert.isTrue(budgetReport.totalBudgetExceeded);

      const cliBase = fs.mkdtempSync(path.join(dir, "cli-base-"));
      const cliHead = fs.mkdtempSync(path.join(dir, "cli-head-"));
      putFile(cliBase)(
        "src/math.ts",
        "export function add(x: number) { return x + 1; }\nexport function mul(x: number) { return x * 2; }\n"
      );
      putFile(cliHead)(
        "src/math.ts",
        'export { add } from "./add.ts";\nexport { mul } from "./mul.ts";\n'
      );
      putFile(cliHead)(
        "src/add.ts",
        "export function add(x: number) { return x + 1; }\n"
      );
      putFile(cliHead)(
        "src/mul.ts",
        "export function mul(x: number) { return x * 3; }\n"
      );
      writeBytes({ root: cliHead, rel: "bin/tool.wasm", bytes: VALID_WASM });
      const emitScript =
        'const fs=require("node:fs");fs.mkdirSync("out",{recursive:true});fs.writeFileSync("out/mul.wasm",Buffer.from([0,97,115,109,1,0,0,0]));';
      const cliManifest: C.SeamRunnerManifest = {
        schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
        preconditions: [
          { id: "tool-wasm", path: "bin/tool.wasm", kind: "wasm" },
        ],
        seams: [
          {
            id: "seam-add",
            kind: "contract",
            anchors: [{ file: "src/math.ts", symbol: "add" }],
            command: [process.execPath, "-e", "process.exit(0)"],
          },
          {
            id: "seam-mul",
            kind: "wasm",
            anchors: [{ file: "src/math.ts", symbol: "mul" }],
            command: [process.execPath, "-e", emitScript],
            artifacts: [{ relPath: "out/mul.wasm", kind: "wasm" }],
          },
        ],
      };
      putFile(cliHead)("proofseam.seams.json", JSON.stringify(cliManifest));

      const helpRes = yield* Effect.result(runCli(["seam-run", "--help"]));
      assert.isTrue(Result.isSuccess(helpRes));
      if (Result.isSuccess(helpRes)) {
        assert.strictEqual(helpRes.success.exitCode, 0);
        assert.strictEqual(helpRes.success.output, SEAM_RUN_USAGE);
      }

      const badJobs = yield* Effect.result(
        runCli(["seam-run", "--cwd", cliHead, "--jobs", "0"])
      );
      assert.isTrue(Result.isFailure(badJobs));
      if (Result.isFailure(badJobs))
        assert.strictEqual(badJobs.failure.code, "usage");

      const incFirst = yield* runCli([
        "seam-run",
        "--cwd",
        cliHead,
        "--base-dir",
        cliBase,
        "--jobs",
        "2",
        "--json",
      ]);
      assert.strictEqual(incFirst.exitCode, 0, incFirst.output);
      assert.isDefined(incFirst.seamRun);
      assert.strictEqual(incFirst.seamRun.mode, "incremental");
      assert.deepStrictEqual(incFirst.seamRun.scope.selectedSeams, [
        "seam-mul",
      ]);
      assert.deepStrictEqual(incFirst.seamRun.scope.skippedSeams, ["seam-add"]);
      assert.strictEqual(incFirst.seamRun.counts.passed, 1);
      assert.strictEqual(incFirst.seamRun.counts.skipped, 1);

      fs.rmSync(path.join(cliHead, "out/mul.wasm"));
      const incSecond = yield* runCli([
        "seam-run",
        "--cwd",
        cliHead,
        "--base-dir",
        cliBase,
        "--jobs",
        "2",
      ]);
      assert.strictEqual(incSecond.exitCode, 0, incSecond.output);
      assert.isDefined(incSecond.seamRun);
      assert.strictEqual(incSecond.seamRun.counts.cached, 1);
      assert.include(incSecond.output, "proofseam seam-run: PASS");
      assert.isTrue(fs.existsSync(path.join(cliHead, "out/mul.wasm")));

      fs.rmSync(path.join(cliHead, "bin/tool.wasm"));
      const missingPre = yield* runCli([
        "seam-run",
        "--cwd",
        cliHead,
        "--base-dir",
        cliBase,
        "--json",
      ]);
      assert.strictEqual(missingPre.exitCode, 2);
      assert.strictEqual(missingPre.seamRun?.counts.preconditionFailed, 1);
      assert.isTrue(
        Arr.some(
          missingPre.seamRun?.preconditions ?? [],
          (p) => p.status === "missing"
        )
      );
    })
  ).pipe(Effect.provide(NodeServices.layer));
