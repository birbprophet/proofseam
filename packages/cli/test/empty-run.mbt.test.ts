import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../core/test/exhaustive.ts";
import * as LeanServices from "../../core/test/verifier/lean-services.ts";
import { runCli } from "../src/index.ts";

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
              ["Blank", true, true],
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
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
