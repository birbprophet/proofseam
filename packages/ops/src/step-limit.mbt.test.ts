import { readFileSync } from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { runCli } from "@proofseam/cli";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { VerifyStepLimit } from "../../cli/src/cli-shared.ts";
import { putFile, withConsumer } from "../../cli/src/consumer-harness.fake.ts";
import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";

const TIMEOUT = 120_000;
const COMMANDS = {
  verify: { args: ["verify", "Fact"], exitCode: 0 },
  assay: { args: ["verify", "Fact", "--check-emitters"], exitCode: 2 },
  check: { args: ["check"], exitCode: 0 },
} as const;
const DOGFOOD = path.resolve(import.meta.dirname, "./dogfood-self.ts");

it.live(
  "verify and check stop each step at the configured limit and refuse the module",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        assert.strictEqual(yield* VerifyStepLimit, 60_000);
        const dogfood = readFileSync(DOGFOOD, "utf8");
        assert.match(dogfood, /^const KERNEL_STEP_LIMIT_MS = 180_000;$/mu);
        assert.match(
          dogfood,
          /Effect\.provideService\(VerifyStepLimit, KERNEL_STEP_LIMIT_MS\)/u
        );
        putFile(dir)(
          "lean/lakefile.toml",
          'name = "demo"\n\n[[lean_lib]]\nname = "Fact"\n'
        );
        putFile(dir)("lean/Fact.lean", "theorem fact : 1 = 1 := rfl\n");
        const verdict = yield* exhaustive({
          axes: {
            command: Rec.keys(COMMANDS),
            limit: [1, 2, 60_000, 180_000],
          },
          prop: ({ command, limit }) =>
            Effect.gen(function* () {
              const { args, exitCode } = COMMANDS[command];
              const result = yield* runCli([...args, "--cwd", dir]).pipe(
                Effect.provideService(VerifyStepLimit, limit)
              );
              const label = `${command} ${String(limit)}: ${result.output}`;
              const stops = limit <= 2;
              assert.strictEqual(result.exitCode, stops ? 2 : exitCode, label);
              assert.strictEqual(
                Str.includes(`timed out (${String(limit)}ms)`)(result.output),
                stops,
                label
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
