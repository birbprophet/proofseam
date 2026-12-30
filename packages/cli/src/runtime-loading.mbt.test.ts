import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { parseCliArgs } from "@milkenjoyer/formal/cli";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import { init, Z3_lbool } from "z3-solver";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { isFormalHelp } from "./formal-runner.ts";
import { makeZ3Runner } from "./stateful-drift.ts";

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

it.live("only explicit Z3 false establishes unsatisfiability", () =>
  Effect.gen(function* () {
    const api = yield* Effect.promise(() => init());
    const verdict = yield* exhaustive({
      axes: { status: [Z3_lbool.Z3_L_FALSE, Z3_lbool.Z3_L_UNDEF, -2, 2, 3] },
      prop: ({ status }) =>
        Effect.gen(function* () {
          const runner = makeZ3Runner(() =>
            Promise.resolve({
              ...api,
              Z3: {
                ...api.Z3,
                optimize_check: () => Promise.resolve(Number(status)),
              },
            })
          );
          const result = yield* Effect.result(
            runner("(assert false)", 1, 60_000, String)
          );
          if (status === Z3_lbool.Z3_L_FALSE)
            assert.deepStrictEqual(result, R.succeed(null));
          else {
            assert.isTrue(R.isFailure(result));
            if (R.isFailure(result))
              assert.include(result.failure, "Z3 unknown");
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

const cli = fileURLToPath(new URL("../", import.meta.url));
const decodeManifest = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      name: S.NonEmptyString,
      version: S.NonEmptyString,
      bin: S.Struct({
        cli: S.NonEmptyString,
        proofseam: S.NonEmptyString,
        "proofseam-witness": S.NonEmptyString,
      }),
      files: S.NonEmptyArray(S.NonEmptyString),
      type: S.Literal("module"),
      exports: S.Record(S.String, S.Json),
      dependencies: S.Record(S.String, S.NonEmptyString),
    })
  )
);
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
        const manifest = decodeManifest(
          fs.readFileSync(path.join(cli, "package.json"), "utf8")
        );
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
        putFile(consumer)("specs.json", "{}");
        const shape = { x: { min: 0, max: 1 } };
        putFile(consumer)(
          "migration.json",
          JSON.stringify({
            kind: "migration",
            seamId: "example",
            base: shape,
            head: shape,
          })
        );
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
                args: ["check", "--json"],
                code: 2,
                match: "npm install @milkenjoyer/formal@",
              },
              {
                args: ["gate", "stateful-drift", "migration.json", "--json"],
                code: 1,
                match: "npm install z3-solver@",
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
                scenario.args[0] === "formal" && scenario.code === 1
                  ? result.stderr
                  : result.stdout,
                scenario.match
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  120_000
);
