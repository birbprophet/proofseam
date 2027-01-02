import { availableParallelism } from "node:os";

import { TimeSequencer } from "@milkenjoyer/ci-runtime/time-sequencer";
import { fmt } from "@milkenjoyer/lint/fmt";
import { lint } from "@milkenjoyer/lint/lint";
import { defineConfig } from "vite-plus";

const ignores = [
  "**/dist/**",
  "node_modules/**",
  ".cache/**",
  ".alchemy/**",
  ".venv/**",
  "rust/target/**",
  "lean/.lake/**",
];

const splitSuites = "packages/*/src/**/*-[0-9].mbt.test.ts";
const opsVerifierSuites =
  "packages/ops/src/{driver-catch-guard,driver-keywords,kcheck-realize,step-limit}.mbt.test.ts";
const opsRealizeSuites =
  "packages/ops/src/select-shards{,-git,-imports}.mbt.test.ts";
const opsRustSuites = "packages/ops/src/rust-realize-kcheck.mbt.test.ts";
const opsPackageSuites = "packages/ops/src/eager-import-guard.mbt.test.ts";
const cliVerifierSuites = [
  "packages/cli/src/verify-assay{,-check}-integration.mbt.test.ts",
  "packages/cli/src/{base-statements,empty-check,empty-run}.mbt.test.ts",
  "packages/cli/src/verify-refusal.mbt.test.ts",
  "packages/cli/src/policy-{check,diff,mint}-integration.mbt.test.ts",
];

const fsModuleCachePath = process.env.VITEST_FS_MODULE_CACHE_PATH;
const underFormal = process.env["FORMAL_MUTANT_PLAN"] !== undefined;
const warmUnderFormal = underFormal
  ? ({ isolate: false } as const)
  : ({} as const);

export default defineConfig({
  resolve: { tsconfigPaths: true },
  test: {
    passWithNoTests: true,
    runner: "./packages/core/src/specs-anchors-runner.fake.ts",
    forceRerunTriggers: [
      "package.json",
      "bun.lock",
      "bunfig.toml",
      "vite.config.ts",
      "tsconfig.json",
    ],
    ...(fsModuleCachePath === undefined || fsModuleCachePath === ""
      ? { fsModuleCache: false }
      : { fsModuleCachePath }),
    maxWorkers: underFormal ? 1 : Math.min(availableParallelism(), 4),
    sequence: {
      sequencer: TimeSequencer,
    },
    projects: [
      {
        extends: true,
        test: {
          name: "packages",
          isolate: false,
          include: ["packages/core/src/**/*.test.ts", opsPackageSuites],
          exclude: [
            "packages/core/src/{realize,witness,verifier}/**/*.test.ts",
          ],
        },
      },
      {
        extends: true,
        test: {
          name: "integration-realize",
          isolate: false,
          include: ["packages/core/src/realize/**/*.test.ts", opsRealizeSuites],
          exclude: [
            "packages/core/src/realize/rust-realize*.test.ts",
            "packages/core/src/realize/{sdf-equiv,arith-parity,strict-lean-audit,aeneas-differential}.mbt.test.ts",
            splitSuites,
          ],
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-realize-rust",
          include: [
            "packages/core/src/realize/rust-realize*.test.ts",
            opsRustSuites,
          ],
          fileParallelism: false,
          hookTimeout: 30_000,
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-witness",
          include: ["packages/core/src/witness/**/*.test.ts"],
          exclude: [splitSuites],
          testTimeout: 30_000,
          ...warmUnderFormal,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-verifier",
          include: [
            "packages/core/src/verifier/**/*.test.ts",
            ...cliVerifierSuites,
            opsVerifierSuites,
          ],
          exclude: [
            "packages/core/src/verifier/kcheck-*-mutants.mbt.test.ts",
            splitSuites,
          ],
          hookTimeout: 30_000,
          maxConcurrency: 3,
          testTimeout: 30_000,
          ...warmUnderFormal,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-cli",
          isolate: false,
          include: ["packages/{cli,ops}/src/**/*.test.ts"],
          exclude: [
            ...cliVerifierSuites,
            opsVerifierSuites,
            opsRealizeSuites,
            opsRustSuites,
            opsPackageSuites,
            splitSuites,
          ],
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-split-suites",
          include: [splitSuites],
          hookTimeout: 30_000,
          maxConcurrency: 3,
          testTimeout: 30_000,
          ...warmUnderFormal,
        },
      },
      {
        extends: true,
        test: {
          name: "web",
          include: ["apps/web/src/**/*.test.ts"],
          testTimeout: 60_000,
          ...warmUnderFormal,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-sdf",
          include: [
            "packages/core/src/realize/{sdf-equiv,arith-parity,strict-lean-audit,aeneas-differential}.mbt.test.ts",
          ],
          fileParallelism: false,
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-kcheck-mutants",
          include: ["packages/core/src/verifier/kcheck-*-mutants.mbt.test.ts"],
          fileParallelism: false,
          testTimeout: 60_000,
          ...warmUnderFormal,
        },
      },
    ],
  },
  run: {
    tasks: {
      check: { command: "vp check", cache: false },
      "test:all": { command: "vp test run", cache: false },
      "rust:check": {
        command:
          "cargo clippy --workspace --all-targets --all-features --manifest-path rust/Cargo.toml -- -D warnings && cargo deny --manifest-path rust/Cargo.toml --config deny.toml check bans licenses sources && cargo machete rust && cd rust && cargo fmt --check",
        cache: false,
      },
      "rust:test": {
        command: "cargo test --manifest-path rust/Cargo.toml",
        cache: false,
      },
      "lean:check": {
        command: "bun run packages/ops/src/lean-check.ts",
        cache: false,
      },
      "kcheck:self-check": {
        command: "bun run packages/ops/src/kcheck-self-check.ts",
        cache: false,
      },
      verify: {
        command: "vp exec toolchain verify",
        cache: false,
      },
    },
  },
  staged: {
    "*.{js,jsx,ts,tsx,cjs,mjs,cts,mts}": [
      "vp fmt --no-error-on-unmatched-pattern",
      "vp lint --no-error-on-unmatched-pattern",
    ],
    "*.{json,jsonc,css,html,md,toml}": "vp fmt --no-error-on-unmatched-pattern",
    "*.rs": "rustfmt",
  },
  fmt: {
    ...fmt({ ignores }),
    overrides: [
      {
        files: ["packages/ops/src/tcb-manifest-guard/tcb.manifest.json"],
        options: { objectWrap: "collapse", printWidth: 140 },
      },
    ],
  },
  lint: lint({
    ignores,
    scriptFiles: [
      "packages/ops/src/select-shards.ts",
      "packages/ops/src/select-shards-lib/weights.ts",
      "packages/ops/src/select-shards-lib/weights-run.ts",
      "packages/ops/src/select-shards-lib/weights-verifier.ts",
      "packages/ops/src/select-shards-lib/routing.ts",
      "packages/ops/src/select-shards-lib/matrix.ts",
      "packages/ops/src/select-shards-lib/cli.ts",
      "packages/ops/src/select-shards-lib/specs.ts",
      "packages/ops/src/select-shards-lib/imports.ts",
      "packages/ops/src/select-shards-lib/imports-parse.ts",
      "packages/ops/src/select-shards-lib/packing.ts",
      "packages/ops/src/select-shards-lib/runtime-and-packing.ts",
    ],
  }),
});
