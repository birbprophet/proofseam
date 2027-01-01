import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as P from "effect/Predicate";
import * as Str from "effect/String";

import type { ParityExpected, ParityOutcome } from "../arena-kcheck.ts";

export const EXPECTED_AXES: ReadonlyArray<ParityExpected> = [
  "accept",
  "reject",
];
export const OUTCOME_AXES: ReadonlyArray<ParityOutcome> = [
  "accept",
  "reject",
  "policy",
  "io",
  "timeout",
  "signal",
  "error",
];
export const EXIT_CODES: ReadonlyArray<number | null> = [null, 0, 1, 2, 3, 42];

export const outcomeExitCode = (outcome: ParityOutcome): number | null => {
  if (outcome === "accept") return 0;
  if (outcome === "reject") return 1;
  if (outcome === "io") return 2;
  if (outcome === "policy") return 3;
  if (outcome === "timeout" || outcome === "signal") return null;
  return 99;
};

const makeStub = (dir: string, name: string, body: string): string => {
  const p = path.join(dir, name);
  fs.writeFileSync(p, `#!/bin/sh\n${body}\n`, { mode: 0o755 });
  return p;
};

export interface PidProbeOps {
  readonly platform: NodeJS.Platform;
  readonly signalZero: (pid: number) => void;
  readonly readProcStat: (pid: number) => string;
  readonly runPsStat: (pid: number) => {
    readonly status: number | null;
    readonly stdout: string;
    readonly error?: Error | undefined;
  };
}

const signalZeroAlive = (
  pid: number,
  signalZero: (pid: number) => void
): boolean => {
  try {
    signalZero(pid);
    return true;
  } catch (error) {
    if (!P.hasProperty(error, "code") || error.code !== "ESRCH") throw error;
    return false;
  }
};

const isPidAliveWith = (pid: number, ops: PidProbeOps): boolean => {
  if (!signalZeroAlive(pid, ops.signalZero)) return false;
  if (ops.platform === "win32") return true;
  if (ops.platform === "linux") {
    try {
      const stat = ops.readProcStat(pid);
      const closeParen = Str.lastIndexOf(")")(stat);
      if (Option.isSome(closeParen)) {
        const rest = Str.trim(Str.slice(closeParen.value + 1)(stat));
        if (Str.startsWith("Z")(rest) || Str.startsWith("X")(rest)) {
          return false;
        }
      }
      return true;
    } catch (error) {
      if (
        !P.hasProperty(error, "code") ||
        (error.code !== "ENOENT" && error.code !== "ESRCH")
      )
        throw error;
      return false;
    }
  }
  try {
    const res = ops.runPsStat(pid);
    if (res.error !== undefined) return true;
    if (res.status !== 0) return signalZeroAlive(pid, ops.signalZero);
    const procState = Str.trim(res.stdout);
    if (procState === "") return signalZeroAlive(pid, ops.signalZero);
    if (Str.startsWith("Z")(procState) || Str.startsWith("X")(procState))
      return false;
    return true;
  } catch {
    return true;
  }
};

const defaultRunPsStat = (pid: number) => {
  const res = spawnSync("ps", ["-o", "stat=", "-p", String(pid)], {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "ignore"],
  });
  return {
    status: res.status,
    stdout: typeof res.stdout === "string" ? res.stdout : "",
    error: res.error,
  };
};

export const isPidAlive = (pid: number): boolean =>
  isPidAliveWith(pid, {
    platform: process.platform,
    signalZero: (target) => {
      process.kill(target, 0);
    },
    readProcStat: (target) =>
      fs.readFileSync(`/proc/${String(target)}/stat`, "utf8"),
    runPsStat: defaultRunPsStat,
  });
const WAIT_CLOCK = Clock.Clock.defaultValue();
const waitUntil = (
  predicate: () => boolean,
  timeoutMs: number
): Promise<boolean> =>
  Effect.runPromise(
    Effect.gen(function* () {
      const deadline =
        WAIT_CLOCK.monotonicTimeNanosUnsafe() + BigInt(timeoutMs) * 1_000_000n;
      while (WAIT_CLOCK.monotonicTimeNanosUnsafe() < deadline) {
        if (predicate()) return true;
        yield* Effect.sleep("20 millis");
      }
      return predicate();
    })
  );

export const arenaSupportOps = { isPidAliveWith, makeStub, waitUntil };
