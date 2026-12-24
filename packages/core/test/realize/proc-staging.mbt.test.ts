import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as R from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  type ProcInput,
  runProcAsync,
  runProcSafe,
} from "../../src/realize/proc.ts";
import { resolveExecutable } from "../../src/realize/rust-guard.ts";
import { resolveStagedExec } from "../../src/staged-exec.ts";
import {
  FAULT_KEYS,
  FAULTS,
  hostOps,
  ORIGINAL,
  reentrant,
  REFUSALS,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  withRoot,
} from "../staged-harness.ts";

const { swapOnceStarted, write } = hostOps;

const marker = (tag: string) => `#!/bin/sh\n: > ran\necho ${tag}\n`;

const FRESH = {
  intact: ORIGINAL,
  "identical-replacement": ORIGINAL,
  "rename-swap": ORIGINAL,
  "in-place-same-size": TAMPERED,
  "symlink-to-identical": ORIGINAL,
  directory: undefined,
  "non-executable": undefined,
  missing: undefined,
} as const;
const PINNED = {
  ...FRESH,
  "rename-swap": undefined,
  "in-place-same-size": undefined,
  "symlink-to-identical": undefined,
} as const;

it.live(
  "runs a command only when its bytes match the identity the caller asked for",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: FAULT_KEYS,
          identity: ["default", "pinned", "fresh"] as const,
          primed: ["resolved", "launched"] as const,
        },
        prop: ({ fault, identity, primed }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const label = `${fault} ${identity} ${primed}`;
              const tool = path.join(root, "bin", "tool");
              const cwd = path.join(root, "work");
              fs.mkdirSync(cwd);
              write(tool, marker(ORIGINAL));
              const base = { cmd: tool, args: [], cwd };
              if (primed === "resolved") resolveStagedExec(tool);
              else yield* runProcAsync(base);
              fs.rmSync(path.join(cwd, "ran"), { force: true });
              FAULTS[fault].apply(tool);
              const out = yield* runProcSafe({
                ...base,
                ...(identity === "default" ? {} : { identity }),
              });
              const expected = (identity === "fresh" ? FRESH : PINNED)[fault];
              assert.strictEqual(
                fs.existsSync(path.join(cwd, "ran")),
                expected !== undefined,
                label
              );
              assert.strictEqual(out.code, expected === undefined ? 1 : 0);
              assert.strictEqual(Str.trim(out.stdout), expected ?? "", label);
              const { code } = FAULTS[fault];
              if (expected === undefined && code !== undefined)
                assert.match(out.stderr, REFUSALS[code], label);
            })
          ),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length * 6);
    }),
  60_000
);

const LOOKUPS = {
  absolute: (root: string) => ({ cmd: path.join(root, "bin", "tool") }),
  relative: () => ({ cmd: "../bin/tool" }),
  searched: (root: string) => ({
    cmd: "tool",
    env: { PATH: `${root}/none:${root}/decoy:../bin:/usr/bin:/bin` },
  }),
  linked: (root: string) => ({ cmd: path.join(root, "alias") }),
} as const;

it.live(
  "keeps the verified bytes mounted however the command was named",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          swap: SWAP_KEYS,
          lookup: ["absolute", "relative", "searched", "linked"] as const,
        },
        prop: ({ swap, lookup }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const tool = path.join(root, "bin", "tool");
              const cwd = path.join(root, "work");
              fs.mkdirSync(cwd);
              write(tool, reentrant(ORIGINAL));
              write(path.join(root, "decoy", "tool"), "decoy", 0o644);
              fs.symlinkSync("bin/tool", path.join(root, "alias"));
              const swapping = yield* Effect.forkChild(
                swapOnceStarted(cwd, () =>
                  SWAPS[swap](tool, `#!/bin/sh\necho ${TAMPERED}\n`)
                )
              );
              const out = yield* runProcAsync({
                ...LOOKUPS[lookup](root),
                args: [cwd],
                cwd,
                timeoutMs: 20_000,
              });
              yield* Fiber.join(swapping);
              assert.strictEqual(
                Str.trim(out.stdout),
                ORIGINAL,
                `${swap} ${lookup}`
              );
              assert.strictEqual(out.code, 0);
            })
          ),
      });
      assert.strictEqual(verdict.runs, SWAP_KEYS.length * 4);
    }),
  60_000
);

const REPORT = `printf '%s\\n' "$0"
pwd -P
cat ../cold-1/data
echo made > made
if echo x 2>/dev/null > ../fresh; then echo open; else echo sealed; fi
if echo x 2>/dev/null > /dev/null; then echo dev; fi
exit 7`;

it.live(
  "preserves argv, streams, exit codes, and workspace access in crowded and small directories",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          siblings: [2, 300] as const,
          linked: [false, true] as const,
        },
        prop: ({ siblings, linked }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const shell = path.join(root, "shell");
              const alias = path.join(root, "alias");
              const cwd = path.join(root, "work");
              fs.copyFileSync("/usr/bin/bash", shell);
              fs.chmodSync(shell, 0o755);
              fs.symlinkSync(shell, alias);
              fs.mkdirSync(cwd);
              for (const n of Arr.range(1, siblings))
                write(path.join(root, `cold-${String(n)}`, "data"), "cold\n");
              const cmd = linked ? alias : shell;
              const out = yield* runProcAsync({
                cmd,
                args: ["-c", REPORT],
                cwd,
              });
              assert.deepStrictEqual(Str.split("\n")(out.stdout), [
                cmd,
                cwd,
                "cold",
                "sealed",
                "dev",
                "",
              ]);
              assert.strictEqual(out.code, 7);
              assert.strictEqual(
                fs.readFileSync(path.join(cwd, "made"), "utf8"),
                "made\n"
              );
              assert.isFalse(fs.existsSync(path.join(root, "fresh")));
              const echoed = yield* runProcAsync({
                cmd,
                args: ["-c", "cat; echo err >&2"],
                cwd,
                input: "typed",
              });
              assert.deepStrictEqual(echoed, {
                code: 0,
                stdout: "typed",
                stderr: "err\n",
              });
              const late: ProcInput = {
                cmd,
                args: ["-c", "sleep 30; : > late"],
                cwd,
                timeoutMs: 300,
              };
              const attempt = runProcSafe(late);
              for (const slow of [yield* attempt, yield* attempt]) {
                assert.isTrue(slow.timedOut);
                assert.match(slow.stderr, /timed out after 300ms/u);
              }
              assert.isFalse(fs.existsSync(path.join(cwd, "late")));
            })
          ),
      });
      assert.strictEqual(verdict.runs, 4);
    }),
  60_000
);

const settled = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));

it.live(
  "re-resolves replay and trace commands per run and pins provenance-checked tools",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { order: [0, 1, 2] as const, start: [0, 1, 2] as const },
        prop: ({ order, start }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const entry = path.join(root, "bin", "impl");
              const witness = settled(
                C.makeWitnessEnvelope({
                  kind: "counterexample",
                  seamId: "seam",
                  property: "p",
                  input: 0,
                  expected: 1,
                })
              );
              for (const step of Arr.range(0, 2)) {
                const value = (start + step * order) % 3;
                write(entry, `#!/bin/sh\necho ${String(value)}\n`);
                const replay = yield* R.replayCounterexample({
                  witness,
                  realization: { kind: "rust", entry: "bin/impl", cwd: root },
                });
                assert.strictEqual(
                  replay._tag,
                  value === 1 ? "translation_mismatch" : "confirmed_refutation"
                );
                write(
                  entry,
                  `#!/bin/sh\necho '{"tick":${String(value)},"state":{}}'\n`
                );
                const side = { command: entry };
                const trace = yield* R.runTraceDiffCommands({
                  seamId: "seam",
                  cwd: root,
                  reference: side,
                  port: side,
                });
                assert.strictEqual(trace.receipt.ticksChecked, 1);
              }
              const native = path.join(root, "bin", "native");
              fs.copyFileSync("/usr/bin/true", native);
              assert.strictEqual(resolveExecutable(native), native);
              const run = { cmd: native, args: [], cwd: root };
              assert.strictEqual((yield* runProcSafe(run)).code, 0);
              fs.copyFileSync("/usr/bin/false", native);
              const refused = yield* runProcSafe(run);
              assert.match(refused.stderr, REFUSALS.changed);
              assert.strictEqual(resolveExecutable(native), native);
              const rebuilt = yield* runProcSafe(run);
              assert.deepStrictEqual(rebuilt, {
                code: 1,
                stdout: "",
                stderr: "",
              });
            })
          ),
      });
      assert.strictEqual(verdict.runs, 9);
    }),
  60_000
);
