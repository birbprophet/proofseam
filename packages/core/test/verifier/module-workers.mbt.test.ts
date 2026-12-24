import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { parseBuildOutput } from "../../src/verifier/lean-audit.ts";
import {
  buildModules,
  exactReplay,
} from "../../src/verifier/module-workers.ts";

const TIMEOUT = 30_000;
const passed = (verdict: { readonly _tag: string }) =>
  assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
const withRoot = <A, E, R>(f: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "workers-")))
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      ),
      f
    )
  );
const write = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
};

const CLOSURE = ["A.B", "A", "Main"] as const;
const LOCS = [3, 5, 7] as const;
const TOTALS = [3, 8, 15] as const;
const rel = (m: string, ext: string) => `${Str.replaceAll(".", "/")(m)}${ext}`;
const MISDEEDS = {
  none: undefined,
  companion: undefined,
  stray: /Unexpected or changed build output: Init\/Prelude\.olean/,
  source: /Unexpected or changed build output: Main\.lean/,
  earlier: /Unexpected or changed build output: A\/B\.olean/,
  erased: /disappeared/,
  absent: /not a regular file/,
  linked: /not a regular file/,
  miscounted: /miscounted/,
  renamed: /skipped/,
  strayLink: /Unexpected or changed build output: Std/,
  restored: /Unexpected or changed build output: A\/B\.olean/,
  planted: /Unexpected or changed build output: Init\/Prelude\.olean/,
} as const;
const MISDEED_KEYS = [
  "none",
  "companion",
  "stray",
  "source",
  "earlier",
  "erased",
  "absent",
  "linked",
  "miscounted",
  "renamed",
  "strayLink",
  "restored",
  "planted",
] as const satisfies ReadonlyArray<keyof typeof MISDEEDS>;

it.effect(
  "builds each module in its own worker and refuses any output that a worker should not have left",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { misdeed: MISDEED_KEYS, stdRoot: [false, true] },
        prop: ({ misdeed, stdRoot }) =>
          withRoot((stageDir) =>
            Effect.gen(function* () {
              const label = `${misdeed} ${String(stdRoot)}`;
              const at = (file: string) => path.join(stageDir, file);
              const files = Arr.map(CLOSURE, (m) => [m, `-- ${m}`] as const);
              for (const [m, text] of files) write(at(rel(m, ".lean")), text);
              const calls: Array<ReadonlyArray<string>> = [];
              const nonces: Array<string> = [];
              const result = yield* Effect.result(
                buildModules({
                  closure: CLOSURE,
                  files,
                  stageDir,
                  stdRoot,
                  nonce: () => {
                    nonces.push(`n${String(nonces.length)}`);
                    return nonces[nonces.length - 1] ?? "";
                  },
                  run: (nonce, args) =>
                    Effect.sync(() => {
                      const index = calls.length;
                      calls.push(args);
                      const m = args[args.length - 1] ?? "";
                      const last = m === "Main";
                      const out = at(rel(m, ".olean"));
                      if (last && misdeed === "linked")
                        fs.symlinkSync(at("A.olean"), out);
                      else if (!last || misdeed !== "absent") write(out, m);
                      if (last && misdeed === "companion")
                        write(at("Main.ir"), "ir");
                      if (last && misdeed === "stray")
                        write(at("Init/Prelude.olean"), "");
                      if (last && misdeed === "source")
                        write(at("Main.lean"), "forged");
                      if (last && misdeed === "earlier")
                        write(at("A/B.olean"), "forged");
                      if (last && misdeed === "erased")
                        fs.rmSync(at("A/B.olean"));
                      if (last && misdeed === "strayLink")
                        fs.symlinkSync("/etc", at("Std"));
                      if (misdeed === "restored" && index > 0)
                        write(at("A/B.olean"), last ? "A.B" : "forged");
                      if (misdeed === "planted" && index > 0)
                        if (last) fs.rmSync(at("Init"), { recursive: true });
                        else write(at("Init/Prelude.olean"), "");
                      const total = TOTALS[index] ?? 0;
                      const name = last && misdeed === "renamed" ? "Other" : m;
                      const wrong = last && misdeed === "miscounted" ? 1 : 0;
                      return `${nonce}:MODLOC:${name}:${String(LOCS[index])}:theorem:${m}.aux\n${nonce}:DRV:${V.KERNEL_VERSION}:${String(total - wrong)}\n`;
                    }),
                  parse: (out, nonce) =>
                    parseBuildOutput({ out, nonce, expectedMods: 1 }),
                })
              );
              const std = stdRoot ? "std" : "partial";
              const stopped = misdeed === "restored" || misdeed === "planted";
              assert.deepStrictEqual(
                calls,
                [
                  ["A.B"],
                  ["--after", "3", std, "1", "A.B", "A"],
                  ...(stopped
                    ? []
                    : [["--after", "8", std, "2", "A.B", "A", "Main"]]),
                ],
                label
              );
              assert.strictEqual(new Set(nonces).size, stopped ? 2 : 3, label);
              const message = MISDEEDS[misdeed];
              if (message !== undefined) {
                assert.isTrue(Result.isFailure(result), label);
                if (Result.isSuccess(result)) return;
                assert.strictEqual(result.failure.code, "spoofing", label);
                assert.match(result.failure.message, message, label);
                return;
              }
              assert.isTrue(
                Result.isSuccess(result),
                `${label} ${JSON.stringify(result)}`
              );
              if (Result.isFailure(result)) return;
              assert.strictEqual(result.success.tcbLoc, 15, label);
              assert.deepStrictEqual(
                [...result.success.meta.keys()],
                [...CLOSURE],
                label
              );
              assert.strictEqual(result.success.auxSet.size, 3, label);
            })
          ),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const REPLAY_NAMES = ["A", "A.B", "A.B.C", "AB", "D.E"] as const;

it.effect(
  "replays a module with submodules alone and trusts only a completed replay",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          moduleName: REPLAY_NAMES,
          output: ["done", "empty", "other", "extra"] as const,
        },
        prop: ({ moduleName, output }) =>
          Effect.gen(function* () {
            const checked: Array<string> = [];
            const replay = exactReplay({
              closure: REPLAY_NAMES,
              nonce: () => "n",
              checker: (m) => Effect.sync(() => checked.push(m)),
              driver: (nonce, m) =>
                Effect.succeed(
                  {
                    done: `${nonce}:REPLAYED:${m}\n`,
                    empty: "",
                    other: `${nonce}:REPLAYED:Other\n`,
                    extra: `${nonce}:REPLAYED:${m}\nmore\n`,
                  }[output]
                ),
            });
            const result = yield* Effect.result(replay(moduleName));
            const parent = moduleName === "A" || moduleName === "A.B";
            const label = `${moduleName} ${output}`;
            assert.deepStrictEqual(checked, parent ? [] : [moduleName], label);
            assert.strictEqual(
              Result.isSuccess(result),
              !parent || output === "done",
              label
            );
          }),
      });
      passed(verdict);
    }),
  TIMEOUT
);
