import { execFile, spawn } from "node:child_process";
import { existsSync, rmdirSync, rmSync, statSync } from "node:fs";
import { dirname, isAbsolute, join, relative, sep } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import { expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { mutantTargetDir } from "./kcheck-mutant-harness.fake.ts";

class HarnessLockError extends Schema.TaggedError<
  HarnessLockError,
  { readonly brand: unique symbol }
>()("HarnessLockError", {
  message: Schema.String,
  cause: Schema.optional(Schema.Defect()),
}) {}

const ChildOutput = Schema.Struct({ binary: Schema.String });
const decodeChildOutput = Schema.decodeUnknownOption(
  Schema.fromJsonString(ChildOutput)
);

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
const TARGET_DIR = join(ROOT, "rust", "target");
const HARNESS_URL = pathToFileURL(
  fileURLToPath(new URL("./kcheck-mutant-harness.fake.ts", import.meta.url))
).href;
const SUITES = [
  "arena_boundary",
  "conformance",
  "session_boundary",
  "whnf_boundary",
  "proofseam-kcheck",
] as const;
const OPT_LEVELS = ["0", "1"] as const;
const INVALID_SUITES = [
  "",
  ".",
  "..",
  "../escape",
  "a/b",
  "a\\b",
  "suite name",
  "suite\u0000name",
] as const;
const LOCK_REL_PATHS = [
  join("debug", ".cargo-lock"),
  join("debug", ".cargo-build-lock"),
  join("debug", ".cargo-artifact-lock"),
  join("opt1", "debug", ".cargo-lock"),
  join("opt1", "debug", ".cargo-build-lock"),
  join("opt1", "debug", ".cargo-artifact-lock"),
] as const;
const CHILD_TIMEOUT_MS = 45_000;
const TEST_TIMEOUT_MS = 90_000;

const toLockError = (cause: unknown): HarnessLockError =>
  Schema.is(HarnessLockError)(cause)
    ? cause
    : HarnessLockError.make({
        message: cause instanceof Error ? cause.message : String(cause),
        cause,
      });

const isStrictlyInside = (parent: string, child: string): boolean => {
  const rel = relative(parent, child);
  return rel !== "" && !Str.startsWith("..")(rel) && !isAbsolute(rel);
};

const LOCK_SCRIPT = `
import fcntl, os, sys
paths = sys.argv[1:]
fds = []
for p in paths:
    os.makedirs(os.path.dirname(p), exist_ok=True)
    fd = os.open(p, os.O_CREAT | os.O_RDWR, 0o644)
    fcntl.flock(fd, fcntl.LOCK_EX)
    fds.append(fd)
sys.stdout.write("READY\\n")
sys.stdout.flush()
sys.stdin.read()
for fd in fds:
    fcntl.flock(fd, fcntl.LOCK_UN)
    os.close(fd)
`;

const withSharedTargetLocks = <A, E, R>(
  use: () => Effect.Effect<A, E, R>
): Effect.Effect<A, E | HarnessLockError, R> =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.tryPromise({
          try: async () => {
            const lockPaths = Arr.map(LOCK_REL_PATHS, (rel) =>
              join(TARGET_DIR, rel)
            );
            const createdFiles = Arr.filter(lockPaths, (p) => !existsSync(p));
            const createdDirs: Array<string> = [];
            for (const p of lockPaths) {
              let dir = dirname(p);
              while (dir !== ROOT && !existsSync(dir)) {
                if (!Arr.contains(createdDirs, dir)) createdDirs.push(dir);
                dir = dirname(dir);
              }
            }
            const child = spawn("python3", ["-c", LOCK_SCRIPT, ...lockPaths], {
              stdio: ["pipe", "pipe", "pipe"],
            });
            await new Promise<void>((resolve, reject) => {
              let stdout = "";
              let stderr = "";
              const cleanup = () => {
                child.stdout.off("data", onData);
                child.stderr.off("data", onErr);
                child.off("exit", onExit);
                child.off("error", onError);
              };
              const onData = (chunk: Buffer) => {
                stdout += chunk.toString("utf8");
                if (Str.includes("READY\n")(stdout)) {
                  cleanup();
                  resolve();
                }
              };
              const onErr = (chunk: Buffer) => {
                stderr += chunk.toString("utf8");
              };
              const onExit = (code: number | null) => {
                cleanup();
                reject(
                  HarnessLockError.make({
                    message: `lock holder exited early (${String(code)}): ${stderr}`,
                  })
                );
              };
              const onError = (cause: Error) => {
                cleanup();
                reject(toLockError(cause));
              };
              child.stdout.on("data", onData);
              child.stderr.on("data", onErr);
              child.once("exit", onExit);
              child.once("error", onError);
            });
            return { child, createdFiles, createdDirs };
          },
          catch: toLockError,
        }),
        ({ child, createdFiles, createdDirs }) =>
          Effect.promise(async () => {
            await new Promise<void>((resolve) => {
              if (child.exitCode !== null || child.signalCode !== null) {
                resolve();
                return;
              }
              child.once("exit", () => resolve());
              child.stdin.end();
            });
            for (const file of createdFiles) rmSync(file, { force: true });
            const deepestFirst = [...createdDirs].sort(
              (a, b) => b.length - a.length
            );
            for (const dir of deepestFirst) {
              try {
                rmdirSync(dir);
              } catch {
                continue;
              }
            }
          })
      ),
      () => use()
    )
  );

const compileInChild = (suite: string, optLevel: "0" | "1") =>
  Effect.tryPromise({
    try: () =>
      new Promise<string>((resolve, reject) => {
        const code = `const { compileTarget } = await import(${JSON.stringify(HARNESS_URL)}); process.stdout.write(JSON.stringify({ binary: compileTarget({ suite: ${JSON.stringify(suite)}, optLevel: ${JSON.stringify(optLevel)} }) }));`;
        execFile(
          process.execPath,
          ["--input-type=module", "-e", code],
          {
            cwd: ROOT,
            encoding: "utf8",
            env: { ...process.env, CARGO_TARGET_DIR: TARGET_DIR },
            timeout: CHILD_TIMEOUT_MS,
            maxBuffer: 1 << 20,
          },
          (err, stdout, stderr) => {
            if (err !== null) {
              reject(
                HarnessLockError.make({
                  message: `${suite} (opt${optLevel}) failed in child: ${err.message}\n${stderr}\n${stdout}`,
                  cause: err,
                })
              );
              return;
            }
            Option.match(decodeChildOutput(stdout), {
              onNone: () =>
                reject(
                  HarnessLockError.make({
                    message: `unexpected child output: ${stdout}`,
                  })
                ),
              onSome: ({ binary }) => resolve(binary),
            });
          }
        );
      }),
    catch: toLockError,
  });

it.effect(
  "keeps target directories isolated, deterministic, bounded, and safe",
  () =>
    Effect.gen(function* () {
      const seen = new Map<string, string>();
      const valid = yield* exhaustive({
        axes: { suite: SUITES, optLevel: OPT_LEVELS },
        prop: ({ suite, optLevel }) =>
          Effect.sync(() => {
            const first = mutantTargetDir({ suite, optLevel });
            const second = mutantTargetDir({ suite, optLevel });
            expect(second).toBe(first);
            expect(isStrictlyInside(TARGET_DIR, first), first).toBe(true);
            expect(first).not.toBe(TARGET_DIR);
            expect(first).not.toBe(join(TARGET_DIR, "opt1"));
            const key = `${suite}:opt${optLevel}`;
            const prior = seen.get(first);
            expect(
              prior,
              `${key} shares ${first} with ${prior ?? ""}`
            ).toBeUndefined();
            seen.set(first, key);
          }),
      });
      expect(valid._tag, JSON.stringify(valid)).toBe("Passed");

      const invalid = yield* exhaustive({
        axes: { suite: INVALID_SUITES, optLevel: OPT_LEVELS },
        prop: ({ suite, optLevel }) =>
          Effect.sync(() => {
            expect(() => mutantTargetDir({ suite, optLevel }), suite).toThrow(
              "not a valid Cargo target name"
            );
          }),
      });
      expect(invalid._tag, JSON.stringify(invalid)).toBe("Passed");
    })
);

it.effect(
  "compiles concurrently while rust/target and rust/target/opt1 locks are held",
  () =>
    withSharedTargetLocks(() =>
      Effect.gen(function* () {
        const pairs = [
          ["whnf_boundary", "0"],
          ["arena_boundary", "0"],
        ] as const;
        const results = yield* Effect.forEach(
          pairs,
          ([suite, optLevel]) =>
            Effect.map(compileInChild(suite, optLevel), (binary) => ({
              suite,
              optLevel,
              binary,
            })),
          { concurrency: 2 }
        );
        const sharedDebug = join(TARGET_DIR, "debug");
        const sharedOpt1Debug = join(TARGET_DIR, "opt1", "debug");
        const binaryDirs = new Set<string>();
        for (const { suite, optLevel, binary } of results) {
          const expectedDir = mutantTargetDir({ suite, optLevel });
          expect(
            isStrictlyInside(expectedDir, binary),
            `${binary} not inside ${expectedDir}`
          ).toBe(true);
          expect(Str.startsWith(`${sharedDebug}${sep}`)(binary), binary).toBe(
            false
          );
          expect(
            Str.startsWith(`${sharedOpt1Debug}${sep}`)(binary),
            binary
          ).toBe(false);
          expect(statSync(binary).isFile(), binary).toBe(true);
          binaryDirs.add(expectedDir);
        }
        expect(binaryDirs.size).toBe(pairs.length);
      })
    ),
  TEST_TIMEOUT_MS
);
