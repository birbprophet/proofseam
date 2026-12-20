import {
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  watch,
  writeFileSync,
} from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { describe, expect, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  makeSchemaVectorsRealizationLayer,
  RealizationBackend,
  type SchemaVectorsManifest,
} from "@proofseam/realize";
import { runProcAsync } from "@proofseam/realize/rust-toolchain";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const repoRoot = fileURLToPath(new URL("../../..", import.meta.url));
const decodeCaseId = Schema.decodeSync(C.CaseId);

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
    return true;
  } catch {
    return false;
  }
};

const forceKillPid = (pid: number): void => {
  if (pid <= 0 || !isPidAlive(pid)) return;
  try {
    process.kill(pid, "SIGKILL");
  } catch {
    return;
  }
};

const readPidIfReady = (pidFile: string): number | undefined => {
  if (!existsSync(pidFile)) return undefined;
  const parsed = Number.parseInt(Str.trim(readFileSync(pidFile, "utf8")), 10);
  return Number.isInteger(parsed) && parsed > 0 ? parsed : undefined;
};

const watchForPidFile = (dir: string, pidFile: string): Effect.Effect<number> =>
  Effect.callback<number>((resume) => {
    const immediate = readPidIfReady(pidFile);
    if (immediate !== undefined) {
      resume(Effect.succeed(immediate));
      return;
    }
    let done = false;
    const watcher = watch(dir, () => {
      if (done) return;
      const pid = readPidIfReady(pidFile);
      if (pid === undefined) return;
      done = true;
      watcher.close();
      resume(Effect.succeed(pid));
    });
    const afterWatch = readPidIfReady(pidFile);
    if (afterWatch !== undefined) {
      done = true;
      watcher.close();
      resume(Effect.succeed(afterWatch));
      return;
    }
    return Effect.sync(() => {
      done = true;
      watcher.close();
    });
  });

const watchForArrivalCount = (
  dir: string,
  expectedCount: number
): Effect.Effect<ReadonlyArray<number>> =>
  Effect.callback<ReadonlyArray<number>>((resume) => {
    const readArrivals = (): ReadonlyArray<number> | undefined => {
      const files = Arr.filter(readdirSync(dir), Str.startsWith("arrived-"));
      if (files.length < expectedCount) return undefined;
      const pids = Arr.map(files, (f) => readPidIfReady(join(dir, f)));
      return Arr.every(pids, (p): p is number => p !== undefined)
        ? pids
        : undefined;
    };
    const immediate = readArrivals();
    if (immediate !== undefined) {
      resume(Effect.succeed(immediate));
      return;
    }
    let done = false;
    const watcher = watch(dir, () => {
      if (done) return;
      const pids = readArrivals();
      if (pids === undefined) return;
      done = true;
      watcher.close();
      resume(Effect.succeed(pids));
    });
    const afterWatch = readArrivals();
    if (afterWatch !== undefined) {
      done = true;
      watcher.close();
      resume(Effect.succeed(afterWatch));
      return;
    }
    return Effect.sync(() => {
      done = true;
      watcher.close();
    });
  });

const makeWorkspace = (prefix: string): string => {
  const cacheRoot = join(repoRoot, ".cache");
  mkdirSync(cacheRoot, { recursive: true });
  const dir = mkdtempSync(join(cacheRoot, prefix));
  mkdirSync(join(dir, "spec"), { recursive: true });
  writeFileSync(join(dir, "spec", "v.lean"), "def ok := true\n", "utf8");
  return dir;
};

const benchManifest: SchemaVectorsManifest = {
  sourcePath: "spec/v.lean",
  evaluator: "Bench.eval",
  payloadName: "BenchPayload",
  fields: [{ name: "amount", type: "integer" }],
};

const makeRequest = (relativePath: string) => ({
  moduleName: "BenchMod",
  specHash: "sha256:bench",
  relativePath,
  vectors: [
    {
      caseId: decodeCaseId("a"),
      inputJson: '{"amount":1}',
      expectedJson: '{"amount":1}',
    },
  ],
  manifest: benchManifest,
});

describe("non-blocking realization subprocess execution", () => {
  it.live(
    "preserves process.env in inherit mode and strips custom vars in sanitized mode",
    () =>
      Effect.gen(function* () {
        const key = "PROOFSEAM_ENV_MODE_TEST";
        const previous = process.env[key];
        process.env[key] = "present-value";
        try {
          const script = `process.stdout.write(process.env[${JSON.stringify(key)}] ?? "missing")`;
          const inherited = yield* runProcAsync({
            cmd: process.execPath,
            args: ["-e", script],
            cwd: repoRoot,
            envMode: "inherit",
          });
          const sanitized = yield* runProcAsync({
            cmd: process.execPath,
            args: ["-e", script],
            cwd: repoRoot,
          });
          expect(inherited.code).toBe(0);
          expect(inherited.stdout).toBe("present-value");
          expect(sanitized.code).toBe(0);
          expect(sanitized.stdout).toBe("missing");
        } finally {
          if (previous === undefined) delete process.env[key];
          else process.env[key] = previous;
        }
      })
  );

  it.live.skipIf(process.platform === "win32")(
    "keeps event-loop callbacks responsive while multiple realization subprocesses overlap concurrently",
    () =>
      Effect.gen(function* () {
        const tmp = makeWorkspace("proofseam-concurrent-");
        const barrierDir = join(tmp, "barrier");
        const releaseFile = join(barrierDir, "release");
        mkdirSync(barrierDir, { recursive: true });
        let childPids: ReadonlyArray<number> = [];
        try {
          const mockLean = join(tmp, "mock-lean.sh");
          const barrierJs = `const fs=require("node:fs");const path=require("node:path");const dir=${JSON.stringify(barrierDir)};const rel=${JSON.stringify(releaseFile)};const tmpFile=path.join(dir,"tmp-"+process.pid);const arrFile=path.join(dir,"arrived-"+process.pid);fs.writeFileSync(tmpFile,String(process.pid));fs.renameSync(tmpFile,arrFile);const done=()=>{process.stdout.write("a\\tpass\\n");process.exit(0);};if(fs.existsSync(rel))done();const w=fs.watch(dir,()=>{if(fs.existsSync(rel)){w.close();done();}});if(fs.existsSync(rel)){w.close();done();}`;
          writeFileSync(
            mockLean,
            `#!/bin/sh\nif [ "$1" = "--version" ]; then\n  echo "Lean (version 4.36.0, commit 000000000000)"\n  exit 0\nfi\nexec "${process.execPath}" -e ${JSON.stringify(barrierJs)}\n`,
            "utf8"
          );
          chmodSync(mockLean, 0o755);
          const layer = makeSchemaVectorsRealizationLayer({
            workspaceRoot: tmp,
            leanBinary: mockLean,
          });
          const arrivalsFiber = yield* Effect.forkChild(
            watchForArrivalCount(barrierDir, 4)
          );
          const realizeFiber = yield* Effect.forkChild(
            Effect.gen(function* () {
              const backend = yield* RealizationBackend;
              return yield* Effect.forEach(
                [0, 1, 2, 3],
                (idx) =>
                  backend.realize(makeRequest(`out/mod_${String(idx)}.ts`)),
                { concurrency: 4 }
              );
            }).pipe(Effect.provide(layer))
          );
          childPids = yield* Fiber.join(arrivalsFiber);
          expect(childPids.length).toBe(4);
          expect(Arr.every(childPids, isPidAlive)).toBe(true);
          let ticks = 0;
          yield* Effect.forEach(
            [0, 1, 2, 3, 4],
            () =>
              Effect.callback<void>((resume) => {
                setImmediate(() => {
                  ticks += 1;
                  resume(Effect.void);
                });
              }),
            { concurrency: 1 }
          );
          expect(ticks).toBe(5);
          writeFileSync(releaseFile, "go", "utf8");
          const artifacts = yield* Fiber.join(realizeFiber);
          expect(artifacts.length).toBe(4);
        } finally {
          for (const pid of childPids) forceKillPid(pid);
          rmSync(tmp, { recursive: true, force: true });
        }
      })
  );

  it.live.skipIf(process.platform === "win32")(
    "terminates child process and cleans up temp workspace on fiber interruption",
    () =>
      Effect.gen(function* () {
        const tmp = makeWorkspace("proofseam-interrupt-");
        const pidFile = join(tmp, "child.pid");
        let childPid = 0;
        try {
          const mockLean = join(tmp, "mock-lean-hang.sh");
          const hangJs = `const fs=require("node:fs");const tmp=${JSON.stringify(`${pidFile}.tmp`)};fs.writeFileSync(tmp,String(process.pid));fs.renameSync(tmp,${JSON.stringify(pidFile)});setInterval(()=>{},60000);`;
          writeFileSync(
            mockLean,
            `#!/bin/sh\nif [ "$1" = "--version" ]; then\n  echo "Lean (version 4.36.0, commit 000000000000)"\n  exit 0\nfi\nexec "${process.execPath}" -e ${JSON.stringify(hangJs)}\n`,
            "utf8"
          );
          chmodSync(mockLean, 0o755);
          const layer = makeSchemaVectorsRealizationLayer({
            workspaceRoot: tmp,
            leanBinary: mockLean,
          });
          const pidFiber = yield* Effect.forkChild(
            watchForPidFile(tmp, pidFile)
          );
          const realizeFiber = yield* Effect.forkChild(
            Effect.gen(function* () {
              const backend = yield* RealizationBackend;
              return yield* backend.realize(makeRequest("out/interrupted.ts"));
            }).pipe(Effect.provide(layer))
          );
          childPid = yield* Fiber.join(pidFiber);
          expect(childPid).toBeGreaterThan(0);
          expect(isPidAlive(childPid)).toBe(true);
          const cacheDir = join(tmp, ".cache");
          const beforeDirs = Arr.filter(
            readdirSync(cacheDir),
            Str.startsWith("proofseam-realize-")
          );
          expect(beforeDirs.length).toBeGreaterThan(0);
          yield* Fiber.interrupt(realizeFiber);
          expect(isPidAlive(childPid)).toBe(false);
          const afterDirs = existsSync(cacheDir)
            ? Arr.filter(
                readdirSync(cacheDir),
                Str.startsWith("proofseam-realize-")
              )
            : [];
          expect(afterDirs).toStrictEqual([]);
        } finally {
          forceKillPid(childPid);
          rmSync(tmp, { recursive: true, force: true });
        }
      })
  );
});
