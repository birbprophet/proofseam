import { spawnSync } from "node:child_process";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { beforeAll, describe, expect, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
const MANIFEST = join(ROOT, "rust", "Cargo.toml");
const TARGET_DIR = join(ROOT, "rust", "target");
const PROCESS_TIMEOUT_MS = 50_000;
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

const compile = (suite: string, optLevel: "0" | "1"): string => {
  const env: NodeJS.ProcessEnv = {
    ...process.env,
    CARGO_TARGET_DIR: TARGET_DIR,
    CARGO_PROFILE_DEV_OPT_LEVEL: optLevel,
    CARGO_PROFILE_DEV_DEBUG: "0",
    RUSTFLAGS: "-D warnings",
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
      TARGET_DIR,
      "-p",
      "proofseam-kcheck",
      "--test",
      suite,
      "--no-run",
      "--message-format=json",
    ],
    { cwd: ROOT, encoding: "utf8", env, timeout: PROCESS_TIMEOUT_MS }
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
        target.name === suite && Arr.contains(target.kind, "test")
          ? [executable]
          : [],
    })
  );
  const [executable] = executables;
  if (executable === undefined || executables.length !== 1)
    throw new Error(`${suite} has no single test binary: ${output}`);
  return executable;
};

const execute = (input: {
  readonly binary: string;
  readonly filter: string;
  readonly seeds?: string;
}): RustRun => {
  const { binary, filter, seeds } = input;
  const res = spawnSync(binary, [filter, "--exact"], {
    cwd: ROOT,
    encoding: "utf8",
    env:
      seeds === undefined
        ? process.env
        : { ...process.env, [SEEDS_VARIABLE]: seeds },
    timeout: PROCESS_TIMEOUT_MS,
  });
  const output = `${res.stderr}\n${res.stdout}`;
  const finished = FINISHED.exec(res.stdout);
  const verdict =
    finished === null ? "" : Arr.join(Arr.drop([...finished], 1), " ");
  const passed = res.status === 0 && verdict === "ok 1 0";
  const failed = res.status === 101 && verdict === "FAILED 0 1";
  if (
    res.error !== undefined ||
    res.signal !== null ||
    !STARTED.test(res.stdout) ||
    !(passed || failed)
  )
    throw new Error(
      `${filter} left no runtime verdict (status ${String(res.status)}, signal ${String(res.signal)}): ${output}`,
      { cause: res.error }
    );
  return { passed, output };
};

export const describeRustSuite = (input: {
  readonly title: string;
  readonly behavior: string;
  readonly suite: string;
  readonly optLevel: "0" | "1";
  readonly tests: readonly [string, ...ReadonlyArray<string>];
  readonly seeded: string;
}): void => {
  const { behavior, optLevel, seeded, suite, tests, title } = input;
  describe(title, () => {
    const semantic = new Map<string, RustRun>();
    const refusals = new Map<string, RustRun>();

    beforeAll(() => {
      semantic.clear();
      refusals.clear();
      const binary = compile(suite, optLevel);
      for (const filter of tests) {
        const run = execute({ binary, filter });
        semantic.set(filter, run);
        if (!run.passed) return;
      }
      for (const seeds of INVALID_SEEDS)
        refusals.set(seeds, execute({ binary, filter: seeded, seeds }));
    }, HOOK_TIMEOUT_MS);

    it.effect(behavior, () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { filter: tests },
          prop: ({ filter }) =>
            Effect.sync(() => {
              const run = semantic.get(filter);
              expect(run?.passed, `${filter}\n${run?.output ?? ""}`).toBe(true);
            }),
        });
        expect(verdict._tag, JSON.stringify(verdict)).toBe("Passed");
      })
    );

    it.effect(`fails closed for every invalid ${SEEDS_VARIABLE} value`, () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { seeds: INVALID_SEEDS },
          prop: ({ seeds }) =>
            Effect.sync(() => {
              const run = refusals.get(seeds);
              expect(run?.passed, `${seeds}\n${run?.output ?? ""}`).toBe(false);
              expect(run?.output, seeds).toContain(SEEDS_VARIABLE);
            }),
        });
        expect(verdict._tag, JSON.stringify(verdict)).toBe("Passed");
      })
    );
  });
};
