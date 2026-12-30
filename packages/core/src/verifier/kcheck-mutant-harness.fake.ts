import { execFile, spawnSync } from "node:child_process";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import { beforeAll, describe, expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";

const execFileAsync = promisify(execFile);

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
const MANIFEST = join(ROOT, "rust", "Cargo.toml");
const TARGET_DIR = join(ROOT, "rust", "target");
const PROCESS_TIMEOUT_MS = 50_000;
const COMPILE_TIMEOUT_MS = 100_000;
const HOOK_TIMEOUT_MS = 110_000;
const SEEDS_VARIABLE = "PROOFSEAM_KCHECK_SEEDS";
const INVALID_SEEDS = ["0", "1025", "-1", "abc", ""] as const;
const STARTED = /^running 1 test$/mu;
const FINISHED =
  /^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; 0 ignored;/mu;

const CargoLine = Schema.Struct({ reason: Schema.String });
const CargoArtifact = Schema.Struct({
  reason: Schema.Literal("compiler-artifact"),
  executable: Schema.String,
  target: Schema.Struct({
    name: Schema.String,
    kind: Schema.Array(Schema.String),
  }),
});
const decodeLine = Schema.decodeUnknownOption(Schema.fromJsonString(CargoLine));
const decodeArtifact = Schema.decodeUnknownOption(
  Schema.fromJsonString(CargoArtifact)
);

type RustRun = { readonly passed: boolean; readonly output: string };

const SUITE_NAME = /^[A-Za-z0-9_-]+$/u;

export const mutantTargetDir = (input: {
  readonly suite: string;
  readonly optLevel: "0" | "1";
}): string => {
  const { optLevel, suite } = input;
  if (!SUITE_NAME.test(suite))
    throw new Error(`${suite} is not a valid Cargo target name`);
  return join(TARGET_DIR, "kcheck-mutants", `opt${optLevel}`, suite);
};

const compile = (suite: string, optLevel: "0" | "1"): string => {
  const targetDir = mutantTargetDir({ suite, optLevel });
  const targetFlags =
    process.env["CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS"] ??
    process.env["CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUSTFLAGS"] ??
    "";
  const env: NodeJS.ProcessEnv = {
    ...process.env,
    CARGO_TARGET_DIR: targetDir,
    CARGO_BUILD_BUILD_DIR: targetDir,
    CARGO_PROFILE_DEV_OPT_LEVEL: optLevel,
    CARGO_PROFILE_DEV_DEBUG: "0",
    RUSTFLAGS:
      targetFlags === "" ? "-D warnings" : `${targetFlags} -D warnings`,
  };
  delete env["CARGO_ENCODED_RUSTFLAGS"];
  const res = spawnSync(
    "cargo",
    [
      "test",
      "--locked",
      "--offline",
      "--manifest-path",
      MANIFEST,
      "--target-dir",
      targetDir,
      "-p",
      "proofseam-kcheck",
      suite === "proofseam-kcheck" ? "--bin" : "--test",
      suite,
      "--no-run",
      "--message-format=json",
    ],
    { cwd: ROOT, encoding: "utf8", env, timeout: COMPILE_TIMEOUT_MS }
  );
  const output = `${res.stderr}\n${res.stdout}`;
  if (res.error !== undefined || res.signal !== null || res.status !== 0)
    throw new Error(`${suite} did not compile: ${output}`, {
      cause: res.error,
    });
  const lines = Arr.filter(
    Str.split("\n")(res.stdout),
    (line) => Str.trim(line) !== ""
  );
  const reasons = Arr.map(lines, (line) =>
    Option.map(decodeLine(line), ({ reason }) => reason)
  );
  if (
    Arr.some(
      reasons,
      (reason) => Option.isNone(reason) || reason.value === "compiler-message"
    )
  )
    throw new Error(`${suite} compiled with diagnostics: ${output}`);
  const executables = Arr.flatMap(lines, (line) =>
    Option.match(decodeArtifact(line), {
      onNone: () => [],
      onSome: ({ executable, target }) =>
        target.name === suite &&
        Arr.contains(target.kind, suite === "proofseam-kcheck" ? "bin" : "test")
          ? [executable]
          : [],
    })
  );
  const [executable] = executables;
  if (executable === undefined || executables.length !== 1)
    throw new Error(`${suite} has no single test binary: ${output}`);
  return executable;
};

export const compileTarget = (input: {
  readonly suite: string;
  readonly optLevel: "0" | "1";
}): string => compile(input.suite, input.optLevel);

const executeAsync = async (input: {
  readonly binary: string;
  readonly filter: string;
  readonly seeds?: string;
  readonly signal?: AbortSignal;
}): Promise<RustRun | undefined> => {
  const { binary, filter, seeds, signal: abortSignal } = input;
  let stdout = "";
  let stderr = "";
  let status: number | null = 0;
  let signal: string | null = null;
  let error: unknown;
  try {
    const res = await execFileAsync(binary, [filter, "--exact"], {
      cwd: ROOT,
      encoding: "utf8",
      env:
        seeds === undefined
          ? process.env
          : { ...process.env, [SEEDS_VARIABLE]: seeds },
      timeout: PROCESS_TIMEOUT_MS,
      maxBuffer: 1 << 24,
      ...(abortSignal === undefined ? {} : { signal: abortSignal }),
    });
    stdout = res.stdout;
    stderr = res.stderr;
  } catch (caught) {
    if (abortSignal?.aborted === true) return undefined;
    if (
      typeof caught === "object" &&
      caught !== null &&
      "stdout" in caught &&
      "stderr" in caught &&
      "code" in caught &&
      typeof caught.code === "number"
    ) {
      stdout = String(caught.stdout);
      stderr = String(caught.stderr);
      status = caught.code;
      signal =
        "signal" in caught && typeof caught.signal === "string"
          ? caught.signal
          : null;
    } else {
      error = caught;
      status = null;
    }
  }
  const output = `${stderr}\n${stdout}`;
  const finished = FINISHED.exec(stdout);
  const verdict =
    finished === null ? "" : Arr.join(Arr.drop([...finished], 1), " ");
  const passed = status === 0 && verdict === "ok 1 0";
  const failed = status === 101 && verdict === "FAILED 0 1";
  if (
    error !== undefined ||
    signal !== null ||
    !STARTED.test(stdout) ||
    !(passed || failed)
  )
    throw new Error(
      `${filter} left no runtime verdict (status ${String(status)}, signal ${String(signal)}): ${output}`,
      { cause: error }
    );
  return { passed, output };
};

export const describeRustSuite = (
  input: {
    readonly title: string;
    readonly behavior: string;
    readonly optLevel: "0" | "1";
    readonly tests: readonly [string, ...ReadonlyArray<string>];
  } & (
    | { readonly suite: string; readonly seeded: string }
    | { readonly suite: "cli" | "proofseam-kcheck"; readonly seeded?: never }
  )
): void => {
  const { behavior, optLevel, seeded, suite, tests, title } = input;
  describe(title, () => {
    let binary = "";

    beforeAll(() => {
      binary = compile(suite, optLevel);
    }, HOOK_TIMEOUT_MS);

    it.effect(
      behavior,
      () =>
        Effect.gen(function* () {
          const failFast = process.env["FORMAL_MUTANT_PLAN"] !== undefined;
          const collected = yield* Effect.forEach(
            tests,
            (filter) =>
              Effect.promise((signal) =>
                executeAsync({
                  binary,
                  filter,
                  ...(failFast ? { signal } : {}),
                })
              ).pipe(
                Effect.flatMap((run) =>
                  failFast && run !== undefined && !run.passed
                    ? Effect.fail({ filter, run })
                    : Effect.succeed(
                        run === undefined ? undefined : ([filter, run] as const)
                      )
                )
              ),
            { concurrency: 4 }
          ).pipe(Effect.result);
          if (Result.isFailure(collected)) {
            const { filter, run } = collected.failure;
            expect(run.passed, `${filter}\n${run.output}`).toBe(true);
            return;
          }
          const runs = new Map(
            Arr.filterMap(collected.success, (entry) =>
              entry === undefined ? Result.failVoid : Result.succeed(entry)
            )
          );
          const verdict = yield* exhaustive({
            axes: { filter: tests },
            prop: ({ filter }) =>
              Effect.sync(() => {
                const run = runs.get(filter);
                expect(run?.passed, `${filter}\n${run?.output ?? ""}`).toBe(
                  true
                );
              }),
          });
          expect(verdict._tag, JSON.stringify(verdict)).toBe("Passed");
        }),
      HOOK_TIMEOUT_MS
    );

    if (seeded === undefined) return;
    it.effect(
      `fails closed for every invalid ${SEEDS_VARIABLE} value`,
      () =>
        Effect.gen(function* () {
          const runs = new Map(
            yield* Effect.forEach(
              INVALID_SEEDS,
              (seeds) =>
                Effect.map(
                  Effect.promise(() =>
                    executeAsync({ binary, filter: seeded, seeds })
                  ),
                  (run) => [seeds, run] as const
                ),
              { concurrency: 4 }
            )
          );
          const verdict = yield* exhaustive({
            axes: { seeds: INVALID_SEEDS },
            prop: ({ seeds }) =>
              Effect.sync(() => {
                const run = runs.get(seeds);
                expect(run?.passed, `${seeds}\n${run?.output ?? ""}`).toBe(
                  false
                );
                expect(run?.output, seeds).toContain(SEEDS_VARIABLE);
              }),
          });
          expect(verdict._tag, JSON.stringify(verdict)).toBe("Passed");
        }),
      HOOK_TIMEOUT_MS
    );
  });
};
