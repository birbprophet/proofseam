import { Buffer } from "node:buffer";

import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as Option from "effect/Option";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Stream from "effect/Stream";

import { decodeStrictUtf8 } from "../../strict-utf8.ts";
import { LIVE_CLOCK, SPAWN_CTX } from "../proc-watchdog.ts";
import { type ProcResult, sanitizedEnv } from "../proc.ts";

const MAX_TOOL_OUTPUT_BYTES = 16 * 1024 * 1024;

const collectStream = (
  s: Stream.Stream<Uint8Array, unknown>
): E.Effect<string, string> =>
  E.suspend(() => {
    let total = 0;
    const chunks: Array<Buffer> = [];
    return s.pipe(
      Stream.mapError((e) => (e instanceof Error ? e.message : String(e))),
      Stream.tap((c) => {
        total += c.byteLength;
        if (total > MAX_TOOL_OUTPUT_BYTES)
          return E.fail("Toolchain output exceeded maxBuffer");
        chunks.push(Buffer.from(c));
        return E.void;
      }),
      Stream.runDrain,
      E.flatMap(() =>
        E.try({
          try: () => decodeStrictUtf8(Buffer.concat(chunks)),
          catch: () => "Toolchain output contained invalid UTF-8",
        })
      )
    );
  });

export const runToolchainProc = (i: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string> | undefined;
  readonly input?: string | undefined;
  readonly timeoutMs?: number | undefined;
}): E.Effect<ProcResult> => {
  const timeoutMs = i.timeoutMs ?? 90_000;
  const stdin =
    i.input === undefined
      ? ("ignore" as const)
      : {
          stream: Stream.make(Buffer.from(i.input, "utf8")),
          endOnDone: true,
        };
  const run = E.scoped(
    E.gen(function* () {
      const sp = yield* ChildProcessSpawner.ChildProcessSpawner;
      const cmd = ChildProcess.make(i.cmd, [...i.args], {
        cwd: i.cwd,
        env: sanitizedEnv(i.env),
        extendEnv: false,
        windowsHide: true,
        killSignal: "SIGTERM",
        forceKillAfter: "150 millis",
        stdin,
        stdout: "pipe",
        stderr: "pipe",
      });
      const h = yield* sp
        .spawn(cmd)
        .pipe(E.mapError((e) => (e instanceof Error ? e.message : String(e))));
      const [stdout, stderr, status] = yield* E.all(
        [
          collectStream(h.stdout),
          collectStream(h.stderr),
          h.exitStatus.pipe(
            E.mapError((e) => (e instanceof Error ? e.message : String(e)))
          ),
        ],
        { concurrency: 3 }
      );
      if (status._tag === "Signaled")
        return {
          code: 1,
          stdout,
          stderr: `${stderr}\nterminated by signal ${String(status.signal)}`,
        };
      return { code: Number(status.code), stdout, stderr };
    })
  );
  return SPAWN_CTX.pipe(
    E.flatMap((ctx) =>
      E.provideContext(
        run.pipe(
          E.timeoutOption(timeoutMs),
          E.map((opt): ProcResult =>
            Option.isNone(opt)
              ? {
                  code: 1,
                  stdout: "",
                  stderr: `Timed out after ${String(timeoutMs)}ms`,
                  timedOut: true,
                }
              : opt.value
          ),
          E.catch((message) =>
            E.succeed<ProcResult>({ code: 1, stdout: "", stderr: message })
          )
        ),
        ctx
      )
    ),
    E.provideService(Clock.Clock, LIVE_CLOCK)
  );
};
