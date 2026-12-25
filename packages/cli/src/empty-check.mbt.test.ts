import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import { CheckReport, runCli } from "./index.ts";

const TIMEOUT = 120_000;
const withDir = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "empty-check-"))
          )
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      ),
      use
    )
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
        const shown = yield* Effect.result(
          runCli(["verify", "Main", "--show", "--allow-empty"])
        );
        assert.isTrue(Result.isFailure(shown));
        if (Result.isFailure(shown))
          assert.strictEqual(shown.failure.code, "usage");
      })
    ).pipe(Effect.provide(LeanServices.layer)),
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
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
