import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Sink from "effect/Sink";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { wrapInspectErr } from "./lean-audit.ts";
import { CHECKER_CRASH_MAX_RETRIES, execP, wrapErr } from "./sandbox.ts";

const TIMEOUT = 60_000;
const NONCE = "0123456789abcdef";
const CLOSURE = ["Kit.Base", "Kit.Shape", "Main"] as const;
const DETAILS = [
  ["lean build", "forbidden option maxHeartbeats 0", "forbidden-syntax"],
  ["lean build", "forbidden token opaque", "opaque-declaration"],
  ["lean build", "unaudited import Lean", "unaudited-import"],
  ["lean build", "TCB LOC 9000 exceeds budget", "budget-exceeded"],
  [
    "lean build",
    "Main.lean:3:2: error: (deterministic) timeout at `whnf`",
    "timeout",
  ],
  [
    "lean build",
    `Main.lean:1:0: error: unknown constant\n${NONCE}:MODLOC:quoted`,
    "process-failed",
  ],
  [
    "audit",
    "olean-extension Kit.Shape: Lean.Meta.simpExtension",
    "olean-extension",
  ],
  [
    "audit",
    "definition-choice Main: Main.x depends on Classical.choice",
    "definition-choice",
  ],
  ["audit", "missing Main", "process-failed"],
  [
    "statement-inspect",
    "budget-exceeded statement transitive closure exceeds 5000 constants",
    "budget-exceeded",
  ],
  [
    "statement-inspect",
    "unresolved-dependency missing constant Main.f",
    "unresolved-dependency",
  ],
  ["statement-inspect", "stack overflow", "process-failed"],
] as const;
const row = (kind: string, m: string, width: number) =>
  ({
    START: `${NONCE}:START:4.0.0`,
    MOD: `${NONCE}:MOD:${m}`,
    OLEAN: `${NONCE}:OLEAN:${m}:Init`,
    ROW: `${NONCE}:ROW:${m}:def:1:0:'${m}.f':'${m}.f'::::${Str.repeat(width)("A(B0,B1)")}`,
    PREM: `${NONCE}:PREM:${m}.t:h:${Str.repeat(width)("n < 3 ")}`,
    FORBID: `${NONCE}:FORBID:${m}.f:${m}.f`,
    SEAM: `${NONCE}:SEAM:${m}.t:${m}.f`,
    THM: `${NONCE}:THM:{"name":"${m}.t"}`,
    DEF: `${NONCE}:DEF:{"name":"${m}.f"}`,
    VAC: `${NONCE}:VAC:${m}.t:0:unconditioned::groundRfl:0:0`,
    DEFMETA: `${NONCE}:DEFMETA:${m}.f:1:0:0:0:0:0`,
  })[kind] ?? "";
const NOISE = [
  "START",
  "MOD",
  "OLEAN",
  "ROW",
  "VAC",
  "DEFMETA",
  "PREM",
  "FORBID",
  "SEAM",
  "THM",
  "DEF",
] as const;

it.effect(
  "refusals keep the whole diagnostic and its code but never the driver protocol",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x264_003,
        runs: 600,
        gen: (t) => ({
          detail: t.int(0, DETAILS.length - 1),
          built: t.int(0, CLOSURE.length),
          width: t.int(0, 900),
          noise: Arr.makeBy(t.int(0, 6), () => t.pick(NOISE) ?? "MOD"),
          uncaught: t.int(0, 3) > 0,
        }),
        prop: ({ detail, built, width, noise, uncaught }) =>
          Effect.sync(() => {
            const [lbl, text, expected] = DETAILS[detail] ?? DETAILS[0];
            const done = CLOSURE.slice(0, built);
            const protocol =
              lbl === "lean build"
                ? Arr.map(
                    done,
                    (m) =>
                      `${NONCE}:MODLOC:${m}:3:theorem:${Str.repeat(width)("Kit.aux,")}Kit.end\n`
                  )
                : Arr.map(noise, (k) => `${row(k, "Main", width)}\n`);
            const error = wrapInspectErr({
              mod: "Main",
              lbl,
              ms: 1,
              closure: CLOSURE,
            })(
              `${Arr.join(protocol, "")}\n${uncaught ? "uncaught exception: " : ""}${text}`
            );
            const next = CLOSURE[built];
            const where =
              lbl === "lean build" && next !== undefined ? ` in ${next}` : "";
            const bare =
              lbl !== "lean build" && uncaught && expected !== "process-failed";
            assert.strictEqual(
              error.message,
              bare ? text : `${lbl} failed${where}: ${text}`
            );
            assert.strictEqual(
              error.code,
              uncaught ? expected : "process-failed"
            );
            seen.add(`${String(detail)} ${String(built)}`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(seen.size, DETAILS.length * (CLOSURE.length + 1));
      for (const raw of [
        `${NONCE}:MODLOC:Kit.Base:3::`,
        `${NONCE}:MODLOC:Kit.Base:3::\n`,
      ])
        assert.strictEqual(
          wrapInspectErr({
            mod: "Main",
            lbl: "lean build",
            ms: 1,
            closure: CLOSURE,
          })(raw).message,
          "lean build failed in Kit.Shape: no diagnostic output"
        );
    }),
  TIMEOUT
);

const STATUS_CASES = [
  {
    status: { _tag: "Exited", code: CPS.ExitCode(132) } as const,
    text: "Exited (code 132)",
    crash: true,
  },
  {
    status: { _tag: "Exited", code: CPS.ExitCode(134) } as const,
    text: "Exited (code 134)",
    crash: true,
  },
  {
    status: { _tag: "Exited", code: CPS.ExitCode(135) } as const,
    text: "Exited (code 135)",
    crash: true,
  },
  {
    status: { _tag: "Exited", code: CPS.ExitCode(136) } as const,
    text: "Exited (code 136)",
    crash: true,
  },
  {
    status: { _tag: "Exited", code: CPS.ExitCode(139) } as const,
    text: "Exited (code 139)",
    crash: true,
  },
  {
    status: { _tag: "Exited", code: CPS.ExitCode(1) } as const,
    text: "Exited (code 1)",
    crash: false,
  },
  {
    status: { _tag: "Exited", code: CPS.ExitCode(137) } as const,
    text: "Exited (code 137)",
    crash: false,
  },
  {
    status: { _tag: "Exited", code: CPS.ExitCode(143) } as const,
    text: "Exited (code 143)",
    crash: false,
  },
  {
    status: { _tag: "Signaled", signal: "SIGILL" } as const,
    text: "Signaled (SIGILL)",
    crash: true,
  },
  {
    status: { _tag: "Signaled", signal: "SIGABRT" } as const,
    text: "Signaled (SIGABRT)",
    crash: true,
  },
  {
    status: { _tag: "Signaled", signal: "SIGBUS" } as const,
    text: "Signaled (SIGBUS)",
    crash: true,
  },
  {
    status: { _tag: "Signaled", signal: "SIGFPE" } as const,
    text: "Signaled (SIGFPE)",
    crash: true,
  },
  {
    status: { _tag: "Signaled", signal: "SIGSEGV" } as const,
    text: "Signaled (SIGSEGV)",
    crash: true,
  },
  {
    status: { _tag: "Signaled", signal: "SIGKILL" } as const,
    text: "Signaled (SIGKILL)",
    crash: false,
  },
  {
    status: { _tag: "Signaled", signal: "SIGTERM" } as const,
    text: "Signaled (SIGTERM)",
    crash: false,
  },
] as const;

const OUTPUT_CASES = [
  { out: "", err: "", trimmed: "" },
  { out: " \n", err: "\t", trimmed: "" },
  { out: "stdout fail\n", err: "", trimmed: "stdout fail" },
  { out: "", err: "forged decl", trimmed: "forged decl" },
  { out: "", err: "Exited (code 139)", trimmed: "Exited (code 139)" },
] as const;

const INVALID_RETRIES = [-1, Number.NaN, Number.POSITIVE_INFINITY, 1.5];

const makeHandle = (i: {
  readonly status: CPS.ExitStatus;
  readonly out: string;
  readonly err: string;
}) => {
  const stdout =
    i.out === "" ? Stream.empty : Stream.succeed(Buffer.from(i.out, "utf8"));
  const stderr =
    i.err === "" ? Stream.empty : Stream.succeed(Buffer.from(i.err, "utf8"));
  const code = i.status._tag === "Exited" ? i.status.code : CPS.ExitCode(1);
  return CPS.makeHandle({
    pid: CPS.ProcessId(1),
    exitCode: Effect.succeed(code),
    exitStatus: Effect.succeed(i.status),
    isRunning: Effect.succeed(false),
    kill: () => Effect.void,
    stdin: Sink.drain,
    stdout,
    stderr,
    all: stdout,
    getInputFd: () => Sink.drain,
    getOutputFd: () => Stream.empty,
    unref: Effect.succeed(Effect.void),
  });
};

it.effect(
  "retries only bounded silent crash statuses and surfaces exit codes and signals",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          status: STATUS_CASES,
          output: OUTPUT_CASES,
          retries: [undefined, 0, CHECKER_CRASH_MAX_RETRIES] as const,
          failCount: [
            1,
            CHECKER_CRASH_MAX_RETRIES,
            CHECKER_CRASH_MAX_RETRIES + 1,
          ] as const,
        },
        prop: ({ status, output, retries, failCount }) =>
          Effect.gen(function* () {
            const r = String(retries);
            const f = String(failCount);
            const label = `${status.text}|${output.trimmed}|${r}|${f}`;
            let spawns = 0;
            const spawner = CPS.make(() =>
              Effect.sync(() => {
                spawns += 1;
                return spawns <= failCount
                  ? makeHandle({
                      status: status.status,
                      out: output.out,
                      err: output.err,
                    })
                  : makeHandle({
                      status: { _tag: "Exited", code: CPS.ExitCode(0) },
                      out: "ok",
                      err: "",
                    });
              })
            );
            const result = yield* execP({
              s: spawner,
              c0: "/bin/true",
              a0: [],
              o: { env: {} },
              retrySilentCrash: retries,
            }).pipe(Effect.result);
            const budget = retries ?? 0;
            const retryable = output.trimmed === "" && status.crash;
            const shouldSucceed = retryable && failCount <= budget;
            const expectedSpawns = retryable
              ? Math.min(failCount + 1, budget + 1)
              : 1;
            assert.strictEqual(spawns, expectedSpawns, label);
            if (shouldSucceed) {
              assert.isTrue(Result.isSuccess(result), label);
              if (Result.isSuccess(result))
                assert.strictEqual(result.success.out, "ok", label);
              return;
            }
            assert.isTrue(Result.isFailure(result), label);
            if (Result.isFailure(result)) {
              const expectedFailure =
                output.trimmed !== "" ? output.trimmed : status.text;
              assert.strictEqual(result.failure, expectedFailure, label);
              const wrapped = wrapErr({
                mod: "Main",
                lbl: "kernel replay",
                ms: 1,
              })(result.failure);
              assert.strictEqual(wrapped.code, "process-failed", label);
              assert.strictEqual(
                wrapped.message,
                `kernel replay failed: ${expectedFailure}`,
                label
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const bad of INVALID_RETRIES) {
        let spawns = 0;
        const spawner = CPS.make(() =>
          Effect.sync(() => {
            spawns += 1;
            return makeHandle({
              status: { _tag: "Exited", code: CPS.ExitCode(139) },
              out: "",
              err: "",
            });
          })
        );
        const result = yield* execP({
          s: spawner,
          c0: "/bin/true",
          a0: [],
          o: { env: {} },
          retrySilentCrash: bad,
        }).pipe(Effect.result);
        assert.strictEqual(spawns, 1, String(bad));
        assert.isTrue(Result.isFailure(result), String(bad));
        if (Result.isFailure(result))
          assert.strictEqual(result.failure, "Exited (code 139)", String(bad));
      }
    }),
  TIMEOUT
);
