import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";

import * as Cli from "../src/index.ts";

const withTempWorkspace = <A, E, R>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E, R>
) =>
  Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      return yield* use(dir);
    })
  );

const writeFile = (dir: string, rel: string, content: string) => {
  const full = path.join(dir, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content);
};

it.live(
  "enforces real sandboxed Assay gates across imported modules in proofseam check",
  () =>
    withTempWorkspace("cli-check-assay-", (dir) =>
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
        writeFile(
          dir,
          "lean/lakefile.toml",
          `name = "demo"\n\n[[lean_lib]]\nname = "Demo"\n`
        );
        writeFile(dir, "lean/Demo.lean", `import Demo.Emitter\n`);
        writeFile(
          dir,
          "lean/Demo/Emitter.lean",
          `def emitVal (x : Nat) : Nat := x + ${picked.step}

theorem emitVal_spec (x : Nat) : emitVal x = x + ${picked.step} := rfl
`
        );
        writeFile(
          dir,
          "proofseam.json",
          JSON.stringify({
            version: 1,
            mode: "gate",
            verifier: { checkEmitters: true, assaySamples: picked.samples },
          })
        );
        const passCheck = yield* Cli.runCli([
          "check",
          "--cwd",
          dir,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(passCheck.exitCode, 0, passCheck.output);
        assert.strictEqual(passCheck.check?.ok, true);

        writeFile(
          dir,
          "lean/Demo/Emitter.lean",
          `def emitVal (flag : Bool) : Nat :=
  if flag then 1 else 2

theorem emitVal_pos (flag : Bool) : emitVal flag > 0 := by
  cases flag <;> decide
`
        );
        const failCheck = yield* Cli.runCli([
          "check",
          "--cwd",
          dir,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(failCheck.exitCode, 2, failCheck.output);
        assert.strictEqual(failCheck.check?.ok, false);
      })
    ),
  120_000
);
