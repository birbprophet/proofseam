import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { parseCliArgs } from "@milkenjoyer/formal/cli";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import manifest from "../package.json" with { type: "json" };
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { isFormalHelp } from "./formal-runner.ts";

it.live(
  "formal help selection agrees with the installed parser across flag combinations",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          prefix: [
            [],
            ["doctor"],
            ["--gpu", "--mutate"],
            ["--spec", "a"],
            ["--since", "main"],
            ["--changed", "a"],
            ["--shard", "1/2"],
            ["--invalid"],
            ["--spec"],
            ["--"],
          ] as const,
          suffix: [[], ["--help"], ["-h"], ["--help=true"], ["--gpu"]] as const,
        },
        prop: ({ prefix, suffix }) =>
          Effect.sync(() => {
            const args = [...prefix, ...suffix];
            assert.strictEqual(
              isFormalHelp(args),
              parseCliArgs(args)._tag === "Help",
              JSON.stringify(args)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

const cli = fileURLToPath(new URL("../", import.meta.url));
const omitted = new Set([
  "@effect/ui-opentui",
  "@milkenjoyer/formal",
  "z3-solver",
]);
const options = (cwd: string) => ({
  cwd,
  encoding: "utf8" as const,
  timeout: 30_000,
});

it.live(
  "packed CLI runs lightweight commands and refuses missing formal",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const stage = path.join(dir, "stage");
        const consumer = path.join(dir, "consumer");
        fs.mkdirSync(consumer);
        const dependencies: Record<string, string> = {};
        for (const name of Rec.keys(manifest.dependencies)) {
          if (!omitted.has(name))
            dependencies[name] =
              `file:${fs.realpathSync(path.join(cli, "node_modules", name))}`;
        }
        const { name, version, bin, files, type, exports } = manifest;
        putFile(stage)(
          "package.json",
          JSON.stringify({
            name,
            version,
            bin,
            files,
            type,
            exports,
            dependencies,
          })
        );
        execFileSync(
          "vp",
          ["pack", "--no-dts", "--out-dir", path.join(stage, "dist")],
          options(cli)
        );
        execFileSync(
          "bun",
          ["pm", "pack", "--filename", "cli.tgz"],
          options(stage)
        );
        execFileSync(
          "npm",
          [
            "install",
            "--offline",
            "--ignore-scripts",
            "--no-audit",
            "--no-fund",
            path.join(stage, "cli.tgz"),
          ],
          options(consumer)
        );
        for (const pkg of omitted)
          assert.isFalse(
            fs.existsSync(path.join(consumer, "node_modules", pkg))
          );
        putFile(consumer)("value.ts", "export const value = 1;\n");
        const verdict = yield* exhaustive({
          axes: {
            scenario: [
              { args: ["--help"], code: 0, match: "proofseam <command>" },
              { args: ["--version"], code: 0, match: version },
              { args: ["formal", "--help"], code: 0, match: "usage: formal" },
              {
                args: ["analyze", "--include", "value.ts", "--json"],
                code: 0,
                match: '"scannedFiles":1',
              },
              {
                args: ["formal"],
                code: 1,
                match: "npm install @milkenjoyer/formal@",
              },
            ] as const,
          },
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const result = spawnSync(
                process.execPath,
                [
                  path.join("node_modules", name, bin.proofseam),
                  ...scenario.args,
                ],
                options(consumer)
              );
              assert.isUndefined(result.error);
              assert.strictEqual(result.status, scenario.code, result.stderr);
              assert.include(
                scenario.code === 0 ? result.stdout : result.stderr,
                scenario.match
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  120_000
);
