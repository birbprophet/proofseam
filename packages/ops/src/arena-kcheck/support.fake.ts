import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as P from "effect/Predicate";
import * as Str from "effect/String";

import type { ParityExpected, ParityOutcome } from "../arena-kcheck.ts";

export const TIMEOUT = 60_000;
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

export const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
  } catch (error) {
    if (!P.hasProperty(error, "code") || error.code !== "ESRCH") throw error;
    return false;
  }
  if (process.platform === "win32") return true;
  if (process.platform === "linux") {
    try {
      const stat = fs.readFileSync(`/proc/${String(pid)}/stat`, "utf8");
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
    const res = spawnSync("ps", ["-o", "stat=", "-p", String(pid)], {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "ignore"],
    });
    if (res.status !== 0) return false;
    const procState = Str.trim(res.stdout);
    if (
      procState === "" ||
      Str.startsWith("Z")(procState) ||
      Str.startsWith("X")(procState)
    )
      return false;
    return true;
  } catch {
    return true;
  }
};
const WAIT_CLOCK = Clock.Clock.defaultValue();
export const waitUntil = (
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

export const arenaSupportOps = { makeStub };
