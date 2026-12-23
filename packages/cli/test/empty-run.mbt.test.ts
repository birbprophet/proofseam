import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { CheckReport, runCli } from "../src/index.ts";

const TIMEOUT = 120_000;
const withDir = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "empty-run-")))
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      ),
      use
    )
  );
const MODULES = {
  Blank: "\n",
  Defs: "def half (n : Nat) : Nat := if n = 0 then 0 else half (n / 2)\ntermination_by n\n",
  Generated:
    "@[ext] structure Box where\n  size : Nat\n  deriving DecidableEq, BEq, ReflBEq, LawfulBEq\n",
  Proved: "theorem fact : 1 = 1 := rfl\n",
} as const;

it.live(
  "verify refuses a module without authored theorems unless the caller opts in",
  () =>
    withDir((dir) =>
      Effect.gen(function* () {
        for (const [name, text] of Rec.toEntries(MODULES)) {
          fs.mkdirSync(path.join(dir, "lean"), { recursive: true });
          fs.writeFileSync(path.join(dir, "lean", `${name}.lean`), text);
        }
        const verify = (module: string, flags: ReadonlyArray<string>) =>
          runCli(["verify", module, "--cwd", dir, ...flags]);
        const verdict = yield* exhaustive({
          axes: {
            run: [
              ["Blank", false, false],
              ["Blank", true, true],
              ["Defs", false, true],
              ["Generated", false, false],
              ["Proved", false, true],
            ] as const,
          },
          prop: ({ run: [module, allow, json] }) =>
            Effect.gen(function* () {
              const label = `${module} ${String(allow)} ${String(json)}`;
              const result = yield* verify(module, [
                ...(allow ? ["--allow-empty"] : []),
                ...(json ? ["--json"] : []),
              ]);
              const passes = allow || module === "Proved";
              assert.strictEqual(
                result.exitCode,
                passes ? 0 : 2,
                `${label} ${result.output}`
              );
              if (!passes)
                assert.include(result.output, "audited 0 theorems", label);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const gated = yield* verify("Generated", ["--check-emitters"]);
        assert.strictEqual(gated.exitCode, 2);
        assert.include(gated.output, "audited 0 theorems");
        const shown = yield* Effect.result(
          verify("Proved", ["--show", "--allow-empty"])
        );
        assert.isTrue(Result.isFailure(shown));
        if (Result.isFailure(shown))
          assert.strictEqual(shown.failure.code, "usage");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "check and watch refuse a run in which no tier executes",
  () =>
    withDir((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            command: ["check", "watch"] as const,
            config: ["none", "empty"] as const,
            strict: [false, true],
          },
          prop: ({ command, config, strict }) =>
            Effect.gen(function* () {
              const cwd = path.join(dir, config);
              fs.mkdirSync(cwd, { recursive: true });
              if (config === "empty")
                fs.writeFileSync(
                  path.join(cwd, "proofseam.json"),
                  '{ "version": 1 }\n'
                );
              const label = `${command} ${config} ${String(strict)}`;
              const args = [
                command,
                "--cwd",
                cwd,
                ...(strict && command === "check" ? ["--strict"] : []),
              ];
              const text = yield* runCli(args);
              assert.strictEqual(text.exitCode, 2, label);
              assert.include(text.output, "FAIL", label);
              assert.include(text.output, "missing-evidence", label);
              const json = yield* runCli([...args, "--json"]);
              assert.strictEqual(json.exitCode, 2, label);
              const report = yield* S.decodeEffect(
                S.fromJsonString(CheckReport)
              )(json.output);
              assert.isFalse(report.ok, label);
              assert.deepStrictEqual(report.ran, [], label);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "check refuses a Classical.choice specification named as an emitter target",
  () =>
    withDir((dir) =>
      Effect.gen(function* () {
        fs.mkdirSync(path.join(dir, "lean"));
        fs.writeFileSync(
          path.join(dir, "lean", "lakefile.toml"),
          'name = "demo"\n\n[[lean_lib]]\nname = "Spec"\n'
        );
        fs.writeFileSync(
          path.join(dir, "lean", "Spec.lean"),
          "noncomputable def pick : Nat := Classical.choice ⟨0⟩\ntheorem fact : 1 = 1 := rfl\n"
        );
        const verdict = yield* exhaustive({
          axes: { gated: [false, true] },
          prop: ({ gated }) =>
            Effect.gen(function* () {
              const result = yield* runCli([
                "check",
                "--cwd",
                dir,
                ...(gated ? ["--assay", "pick"] : []),
              ]);
              assert.strictEqual(result.exitCode, gated ? 2 : 0, result.output);
              if (gated) assert.include(result.output, "emitter target");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
