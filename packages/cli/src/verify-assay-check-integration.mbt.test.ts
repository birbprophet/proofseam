import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";

import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import * as Cli from "./index.ts";
import { withTempWorkspace, writeFile } from "./verify-assay-harness.fake.ts";

it.live(
  "enforces real sandboxed Assay gates across imported modules in proofseam check",
  () =>
    Effect.gen(function* () {
      const cases: Array<{
        readonly step: number;
        readonly samples: number;
      }> = [];
      const tapeVerdict = yield* checkTape({
        seed: 0xc11_e002,
        runs: 6,
        gen: (t) => ({
          step: t.int(1, 12),
          samples: t.int(30, 50),
        }),
        prop: (c) =>
          Effect.sync(() => {
            cases.push(c);
          }),
      });
      assert.strictEqual(
        tapeVerdict._tag,
        "Passed",
        JSON.stringify(tapeVerdict)
      );
      const picked = cases[0] ?? { step: 1, samples: 40 };
      const runCase = (
        emitter: string,
        expectedExit: 0 | 2,
        expectedOk: boolean
      ) =>
        withTempWorkspace("cli-check-assay-")((dir) =>
          Effect.gen(function* () {
            writeFile(dir)(
              "lean/lakefile.toml",
              `name = "demo"\n\n[[lean_lib]]\nname = "Demo"\n`
            );
            writeFile(dir)("lean/Demo.lean", `import Demo.Emitter\n`);
            writeFile(dir)("lean/Demo/Emitter.lean", emitter);
            writeFile(dir)(
              "proofseam.json",
              JSON.stringify({
                version: 1,
                mode: "gate",
                verifier: { checkEmitters: true, assaySamples: picked.samples },
              })
            );
            const result = yield* Cli.runCli([
              "check",
              "--cwd",
              dir,
              "--json",
            ]).pipe(Effect.provide(LeanServices.layer));
            assert.strictEqual(result.exitCode, expectedExit, result.output);
            assert.strictEqual(result.check?.ok, expectedOk);
          })
        );
      yield* Effect.all(
        [
          runCase(
            `def emitVal (x : Nat) : Nat := x + ${picked.step}

theorem emitVal_spec (x : Nat) : emitVal x = x + ${picked.step} := rfl
`,
            0,
            true
          ),
          runCase(
            `def emitVal (flag : Bool) : Nat :=
  if flag then 1 else 2

theorem emitVal_pos (flag : Bool) : emitVal flag > 0 := by
  cases flag <;> decide
`,
            2,
            false
          ),
        ],
        { concurrency: 2 }
      );
    }),
  120_000
);
