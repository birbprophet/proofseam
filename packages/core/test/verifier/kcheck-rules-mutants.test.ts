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
const SUITE = "conformance";

const RUST_TESTS = [
  "rules::values_use_declared_levels_and_honest_annotations",
  "rules::values_have_their_stated_types",
  "rules::native_arithmetic_matches_machine_integers",
  "rules::eta_and_proof_irrelevance_compare_types",
  "rules::definitions_unfold_and_opaques_do_not",
  "rules::projections_reach_their_field_unless_it_leaks_from_a_proof",
  "rules::refusals_leave_the_checker_usable",
  "rules::quotients_need_their_canonical_types",
  "rules::answers_follow_replaced_local_bindings",
] as const;

const INVALID_SEEDS = ["0", "1025", "-1", "abc", ""] as const;

const CargoArtifact = Schema.Struct({
  reason: Schema.Literal("compiler-artifact"),
  executable: Schema.String,
  target: Schema.Struct({
    name: Schema.String,
    kind: Schema.Array(Schema.String),
  }),
});

const decodeArtifact = Schema.decodeUnknownOption(
  Schema.fromJsonString(CargoArtifact)
);

const extractExecutable = (stdout: string): string | undefined => {
  for (const line of Str.split("\n")(stdout)) {
    const trimmed = Str.trim(line);
    if (trimmed.length === 0) continue;
    const decoded = decodeArtifact(trimmed);
    if (
      Option.isSome(decoded) &&
      decoded.value.target.name === SUITE &&
      Arr.contains(decoded.value.target.kind, "test")
    ) {
      return decoded.value.executable;
    }
  }
  return undefined;
};

let cachedBin: string | undefined;

const ensureTestBinary = (): string => {
  if (cachedBin !== undefined) return cachedBin;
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
      SUITE,
      "--no-run",
      "--message-format=json",
    ],
    {
      cwd: ROOT,
      encoding: "utf8",
      env: {
        ...process.env,
        CARGO_TARGET_DIR: TARGET_DIR,
        CARGO_PROFILE_DEV_OPT_LEVEL: "0",
        CARGO_PROFILE_DEV_DEBUG: "0",
      },
    }
  );
  const combined = `${res.stderr}\n${res.stdout}`;
  expect(res.error).toBeUndefined();
  expect(res.signal).toBeNull();
  expect(res.status, combined).toBe(0);
  const bin = extractExecutable(res.stdout);
  expect(bin, combined).toBeDefined();
  if (bin === undefined) throw new Error("missing compiled Rust test binary");
  cachedBin = bin;
  return bin;
};

describe("proofseam-kcheck-core kernel rule-law Rust suite", () => {
  beforeAll(() => {
    cachedBin = undefined;
  });

  it.effect(
    "passes every Rust multi-seed kernel rule-law property test",
    () =>
      Effect.gen(function* () {
        const bin = ensureTestBinary();
        const verdict = yield* exhaustive({
          axes: {
            testFilter: RUST_TESTS,
          },
          prop: ({ testFilter }) =>
            Effect.sync(() => {
              const res = spawnSync(bin, [testFilter, "--exact"], {
                cwd: ROOT,
                encoding: "utf8",
                env: process.env,
              });
              const combined = `${res.stderr}\n${res.stdout}`;
              expect(res.error).toBeUndefined();
              expect(res.signal).toBeNull();
              expect(res.status, `${testFilter}\n${combined}`).toBe(0);
              expect(res.stdout, combined).toContain(
                "test result: ok. 1 passed; 0 failed;"
              );
            }),
        });
        expect(verdict._tag, JSON.stringify(verdict)).toBe("Passed");
      }),
    60_000
  );

  it.effect(
    "fails closed for every invalid PROOFSEAM_KCHECK_SEEDS value",
    () =>
      Effect.gen(function* () {
        const bin = ensureTestBinary();
        const verdict = yield* exhaustive({
          axes: {
            badSeeds: INVALID_SEEDS,
          },
          prop: ({ badSeeds }) =>
            Effect.sync(() => {
              const res = spawnSync(
                bin,
                ["rules::values_have_their_stated_types", "--exact"],
                {
                  cwd: ROOT,
                  encoding: "utf8",
                  env: {
                    ...process.env,
                    PROOFSEAM_KCHECK_SEEDS: badSeeds,
                  },
                }
              );
              const combined = `${res.stderr}\n${res.stdout}`;
              expect(res.error).toBeUndefined();
              expect(res.signal).toBeNull();
              expect(res.status, `${badSeeds}\n${combined}`).not.toBe(0);
              expect(combined, badSeeds).toContain("PROOFSEAM_KCHECK_SEEDS");
            }),
        });
        expect(verdict._tag, JSON.stringify(verdict)).toBe("Passed");
      }),
    60_000
  );
});
