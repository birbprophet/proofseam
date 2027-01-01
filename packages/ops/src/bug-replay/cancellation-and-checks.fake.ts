import { ChildProcess } from "node:child_process";
import { channel } from "node:diagnostics_channel";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { runBugReplayCli, toKcheckBenchManifest } from "../bug-replay.ts";
import { installCheckStop, runBenchCli } from "../kcheck-bench.ts";
import {
  bugReplayOps,
  makeSampleManifest,
  observedCheck,
} from "./support.fake.ts";

const { withTempDir } = bugReplayOps;

export const testCancellationOrder = () =>
  Effect.sync(() => {
    for (const reason of ["timeout", "SIGINT", "SIGTERM", "none"]) {
      for (const early of [false, true]) {
        let stops = 0;
        let timedOut = false;
        const cancellation = { aborted: false, stop: (): void => undefined };
        const cancel = () => {
          if (reason === "none") return;
          if (reason === "timeout") timedOut = true;
          else cancellation.aborted = true;
          cancellation.stop();
        };
        if (early) cancel();
        installCheckStop({
          cancellation,
          stop: () => {
            stops += 1;
          },
          timedOut,
        });
        if (!early) cancel();
        assert.strictEqual(stops, reason === "none" ? 0 : 1);
      }
    }
  });

export const testNamedStagesAndExitOne = () =>
  withTempDir("proofseam-verdict-", (dir) =>
    Effect.gen(function* () {
      const sample = makeSampleManifest();
      const [first, ...rest] = sample.mutations;
      const root = path.join(dir, "source");
      fs.mkdirSync(path.join(root, "src"), { recursive: true });
      for (const e of sample.mutations)
        fs.writeFileSync(path.join(root, e.file), e.find);
      const file = path.join(dir, "manifest.json");
      const projection = toKcheckBenchManifest({
        manifest: sample,
        split: "all",
      });
      if (Result.isFailure(projection))
        return assert.fail(projection.failure);
      const row = projection.success.mutations[0];
      for (const change of [
        { oracle: "   " },
        { oracle: "\t\n" },
        { ladder: "   " },
        { ladder: "WontRun" },
        { ladder: " WontHold " },
      ]) {
        for (const bench of [true, false]) {
          const candidate = bench
            ? { version: 2, mutations: [{ ...row, ...change }] }
            : { ...sample, mutations: [{ ...first, ...change }, ...rest] };
          fs.writeFileSync(file, JSON.stringify(candidate));
          const args = [
            "--manifest",
            file,
            "--source-root",
            root,
            "--check-cmd",
            "check",
          ];
          let invocations = 0;
          const runCheck = ({
            mutationId,
          }: {
            readonly mutationId: string;
          }) => {
            invocations += 1;
            return mutationId === ""
              ? observedCheck()
              : Result.succeed({
                  exitCode: 1,
                  signal: null,
                  timedOut: false,
                  evidence:
                    JSON.stringify([
                      change.ladder ?? first.ladder,
                      change.oracle ?? first.oracle,
                    ]) + "\n",
                });
          };
          const result = bench
            ? yield* runBenchCli({
                argv: ["mutate", ...args],
                deps: { mutate: { runCheck } },
              })
            : yield* runBugReplayCli({
                argv: ["replay", "--split", "all", ...args],
                deps: { runCheck },
              });
          assert.strictEqual(result.exitCode, 1);
          assert.strictEqual(result.stdout, "");
          assert.strictEqual(invocations, 0);
        }
      }
      fs.writeFileSync(
        file,
        JSON.stringify({ version: 2, mutations: [row] })
      );
      for (const code of [1, 2, 127]) {
        const script = `grep -q 'ALPHA=1' src/a.txt && exit 0; printf '%s\\n' '${JSON.stringify([row.ladder, row.oracle])}' >&3; exit ${String(code)}`;
        const res = yield* runBenchCli({
          argv: [
            "mutate",
            "--manifest",
            file,
            "--source-root",
            root,
            "--check-cmd",
            "/bin/sh",
            "--check-arg",
            "-c",
            "--check-arg",
            script,
          ],
        });
        assert.strictEqual(res.exitCode, code === 1 ? 0 : 1, res.stderr);
        if (code !== 1) {
          assert.include(res.stderr, "unrecognized check failure");
          assert.strictEqual(res.stdout, "");
        }
      }
    })
  );

export const testInterruptionBeforeStop = () =>
  withTempDir("proofseam-registration-", (dir) =>
    Effect.gen(function* () {
      const projection = toKcheckBenchManifest({
        manifest: makeSampleManifest(),
        split: "all",
      });
      if (Result.isFailure(projection))
        return assert.fail(projection.failure);
      const row = projection.success.mutations[0];
      const file = path.join(dir, "manifest.json");
      fs.writeFileSync(
        file,
        JSON.stringify({ version: 2, mutations: [row] })
      );
      fs.mkdirSync(path.join(dir, "src"));
      fs.writeFileSync(path.join(dir, row.file), row.find);
      const children = channel("child_process");
      for (const signal of ["SIGINT", "SIGTERM"] as const) {
        const existing = new Set(process.listeners(signal));
        const spawned: Array<ChildProcess> = [];
        const interrupt = (message: unknown) => {
          if (
            typeof message !== "object" ||
            message === null ||
            !("process" in message) ||
            !(message.process instanceof ChildProcess)
          )
            return;
          spawned.push(message.process);
          for (const listener of process.listeners(signal))
            if (!existing.has(listener)) listener(signal);
        };
        children.subscribe(interrupt);
        try {
          const res = yield* runBenchCli({
            argv: [
              "mutate",
              "--manifest",
              file,
              "--source-root",
              dir,
              "--check-cmd",
              "/bin/sleep",
              "--check-arg",
              "1",
              "--timeout-ms",
              "10000",
            ],
          });
          assert.strictEqual(res.exitCode, 1);
          assert.strictEqual(res.stdout, "");
          assert.strictEqual(spawned.length, 1);
          assert.strictEqual(spawned[0]?.signalCode, "SIGKILL");
        } finally {
          children.unsubscribe(interrupt);
        }
      }
    })
  );
