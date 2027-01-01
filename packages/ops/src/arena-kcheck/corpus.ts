import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readdirSync } from "node:fs";
import { basename, join, relative } from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { runtimeOps } from "./runtime.ts";
import { classifyParityExit } from "./stats-parity.ts";
import type {
  ChildTracker,
  ParityCaseResult,
  ParityExpected,
} from "./types.ts";

const walkFiles = (
  baseDir: string,
  currentDir: string = baseDir
): ReadonlyArray<string> => {
  const collected: Array<string> = [];
  for (const entry of readdirSync(currentDir, { withFileTypes: true })) {
    const full = join(currentDir, entry.name);
    if (entry.isDirectory()) {
      for (const child of walkFiles(baseDir, full)) collected.push(child);
    } else if (entry.isFile()) {
      collected.push(Str.replaceAll("\\", "/")(relative(baseDir, full)));
    }
  }
  return Arr.sort(collected, Str.Order);
};

const extractTarArchive = (
  archivePath: string,
  targetDir: string,
  onError: (message: string) => never = runtimeOps.fail
): void => {
  mkdirSync(targetDir, { recursive: true });
  const res = spawnSync("tar", ["-xzf", archivePath, "-C", targetDir], {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
  });
  if (res.error || res.status !== 0) {
    return onError(
      `failed to extract archive ${archivePath}: ${res.error?.message ?? res.stderr}`
    );
  }
};

const verifyArchiveDigest = async (
  archivePath: string,
  expectedMap: ReadonlyMap<string, string>,
  pinnedSha256: string | undefined,
  label: string,
  onError: (message: string) => never = runtimeOps.fail
): Promise<string> => {
  if (archivePath === "") return "";
  if (!runtimeOps.isReadableNonEmptyFile(archivePath))
    return onError(`corpus archive is missing or empty: ${archivePath}`);
  const actual = await runtimeOps.sha256File(archivePath);
  if (pinnedSha256 !== undefined && actual !== pinnedSha256) {
    return onError(
      `${label} archive sha256 mismatch: expected pinned ${pinnedSha256}, got ${actual}`
    );
  }
  const expectedFromFile = expectedMap.get(basename(archivePath));
  if (expectedFromFile !== undefined && actual !== expectedFromFile) {
    return onError(
      `${label} archive sha256 mismatch vs SHA256SUMS: expected ${expectedFromFile}, got ${actual}`
    );
  }
  return actual;
};

const runOneParityCase = (options: {
  readonly bin: string;
  readonly casePath: string;
  readonly fullPath: string;
  readonly expected: ParityExpected;
  readonly flags: ReadonlyArray<string>;
  readonly timeoutMs: number;
  readonly tracker?: ChildTracker;
}): Promise<ParityCaseResult> =>
  Effect.runPromise(
    Effect.gen(function* () {
      const started = runtimeOps.readMonotonicNanos();
      if (options.tracker?.isAborted() === true) {
        return {
          path: options.casePath,
          expected: options.expected,
          outcome: "signal" as const,
          exitCode: null,
          stdoutSha256: runtimeOps.sha256Text(""),
          stderrTail: `aborted by ${options.tracker.reason() ?? "signal"}`,
          durationMs: 0,
        };
      }
      const runChild = Effect.callback<Omit<ParityCaseResult, "durationMs">>(
        (resume) => {
          const stdoutHash = createHash("sha256");
          const stderrChunks: Array<Buffer> = [];
          let settled = false;
          let unsubscribeAbort: (() => void) | undefined;

          const detached =
            process.platform !== "win32" && options.tracker !== undefined;
          const child = spawn(
            options.bin,
            [...options.flags, options.fullPath],
            {
              stdio: ["ignore", "pipe", "pipe"],
              detached,
            }
          );

          const cleanup = (): void => {
            if (unsubscribeAbort !== undefined) {
              unsubscribeAbort();
              unsubscribeAbort = undefined;
            }
            options.tracker?.unregister(child);
          };

          const finish = (exitCode: number | null, errText: string): void => {
            if (settled) return;
            settled = true;
            cleanup();
            const stderrAll =
              errText !== ""
                ? errText
                : runtimeOps.decodeUtf8Strict(Buffer.concat(stderrChunks));
            const stderrLines = Arr.takeRight(
              Str.split("\n")(Str.trim(stderrAll)),
              3
            );
            resume(
              Effect.succeed({
                path: options.casePath,
                expected: options.expected,
                outcome: classifyParityExit({ exitCode, timedOut: false }),
                exitCode,
                stdoutSha256: stdoutHash.digest("hex"),
                stderrTail: Arr.join(stderrLines, " | "),
              })
            );
          };

          child.stdout.on("data", (chunk: Buffer) => {
            stdoutHash.update(chunk);
          });
          child.stderr.on("data", (chunk: Buffer) => {
            stderrChunks.push(chunk);
          });
          child.on("error", (err) => {
            finish(null, err.message);
          });
          child.on("close", (code) => {
            finish(code, "");
          });
          child.on("exit", (code) => {
            if (options.tracker?.isAborted() === true) {
              finish(
                code,
                `aborted by ${options.tracker.reason() ?? "signal"}`
              );
            }
          });

          options.tracker?.register(child, detached);
          if (options.tracker !== undefined) {
            unsubscribeAbort = options.tracker.onAbort(() => {
              runtimeOps.killChildProcess(child, "SIGKILL", detached);
            });
          }

          return Effect.sync(() => {
            if (!settled) {
              settled = true;
              cleanup();
              runtimeOps.killChildProcess(child, "SIGKILL", detached);
            }
          });
        }
      );

      const trackedChild =
        options.tracker === undefined
          ? runChild
          : Effect.raceFirst(
              runChild,
              Effect.callback<void>((resume) => {
                const unsub = options.tracker?.onAbort(() => {
                  resume(Effect.void);
                });
                return Effect.sync(() => {
                  unsub?.();
                });
              }).pipe(
                Effect.andThen(Effect.sleep(250)),
                Effect.map(() => ({
                  path: options.casePath,
                  expected: options.expected,
                  outcome: "signal" as const,
                  exitCode: null,
                  stdoutSha256: runtimeOps.sha256Text(""),
                  stderrTail: `aborted by ${options.tracker?.reason() ?? "signal"}`,
                }))
              )
            );

      const maybeResult = yield* trackedChild.pipe(
        Effect.timeoutOption(options.timeoutMs)
      );
      const finished = runtimeOps.readMonotonicNanos();
      const durationMs = runtimeOps.elapsedMs(started, finished);
      return Option.match(maybeResult, {
        onNone: () => ({
          path: options.casePath,
          expected: options.expected,
          outcome: classifyParityExit({ exitCode: null, timedOut: true }),
          exitCode: null,
          stdoutSha256: runtimeOps.sha256Text(""),
          stderrTail: `timed out after ${String(options.timeoutMs)}ms`,
          durationMs,
        }),
        onSome: (result) => ({
          ...result,
          durationMs,
        }),
      });
    })
  );

const mapWithConcurrency = async <T, R>(
  items: ReadonlyArray<T>,
  concurrency: number,
  worker: (item: T) => Promise<R>
): Promise<ReadonlyArray<R>> => {
  const results = Array.from<R>({ length: items.length });
  let nextIndex = 0;
  const runWorker = async (): Promise<void> => {
    for (;;) {
      const idx = nextIndex;
      if (idx >= items.length) return;
      nextIndex += 1;
      const item = items[idx];
      if (item !== undefined) {
        results[idx] = await worker(item);
      }
    }
  };
  const count = Num.clamp(concurrency, {
    minimum: 1,
    maximum: Math.max(1, items.length),
  });
  await Promise.all(Array.from({ length: count }, () => runWorker()));
  return results;
};

const loadCorpusCases = async (
  corpusDir: string,
  name: string,
  pinnedCounts:
    | { readonly total: number; readonly good: number; readonly bad: number }
    | undefined,
  onError: (message: string) => never = runtimeOps.fail
): Promise<{
  readonly cases: ReadonlyArray<{
    readonly path: string;
    readonly fullPath: string;
    readonly expected: ParityExpected;
  }>;
  readonly goodCount: number;
  readonly badCount: number;
  readonly manifestSha256: string;
}> => {
  const files = Arr.filter(walkFiles(corpusDir), Str.endsWith(".ndjson"));
  if (files.length === 0) {
    return onError(`no .ndjson files found in corpus ${name}: ${corpusDir}`);
  }
  const cases: Array<{
    readonly path: string;
    readonly fullPath: string;
    readonly expected: ParityExpected;
  }> = [];
  let goodCount = 0;
  let badCount = 0;
  for (const rel of files) {
    let expected: ParityExpected;
    if (Str.startsWith("good/")(rel)) {
      expected = "accept";
      goodCount += 1;
    } else if (Str.startsWith("bad/")(rel)) {
      expected = "reject";
      badCount += 1;
    } else {
      return onError(
        `unexpected .ndjson outside good/ or bad/ in corpus ${name}: ${rel}`
      );
    }
    cases.push({ path: rel, fullPath: join(corpusDir, rel), expected });
  }
  if (
    pinnedCounts !== undefined &&
    (cases.length !== pinnedCounts.total ||
      goodCount !== pinnedCounts.good ||
      badCount !== pinnedCounts.bad)
  ) {
    return onError(
      `corpus ${name} count mismatch: expected ${String(pinnedCounts.total)} (${String(pinnedCounts.good)} good, ${String(pinnedCounts.bad)} bad), got ${String(cases.length)} (${String(goodCount)} good, ${String(badCount)} bad)`
    );
  }
  const manifestLines: Array<string> = [];
  for (const item of cases) {
    const digest = await runtimeOps.sha256File(item.fullPath);
    manifestLines.push(`${item.path}\t${digest}`);
  }
  const manifestSha256 = runtimeOps.sha256Text(
    `${Arr.join(manifestLines, "\n")}\n`
  );
  return { cases, goodCount, badCount, manifestSha256 };
};

export const corpusOps = {
  extractTarArchive,
  verifyArchiveDigest,
  runOneParityCase,
  mapWithConcurrency,
  loadCorpusCases,
};
