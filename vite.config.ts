import { availableParallelism } from "node:os";

import { TimeSequencer } from "@milkenjoyer/ci-runtime/time-sequencer";
import { fmt } from "@milkenjoyer/lint/fmt";
import { lint } from "@milkenjoyer/lint/lint";
import { defineConfig } from "vite-plus";
import type { OxlintConfig } from "vite-plus/lint";

const ignores = [
  "**/dist/**",
  "node_modules/**",
  ".cache/**",
  ".alchemy/**",
  ".venv/**",
  "rust/target/**",
  "lean/.lake/**",
];

const sharedLint = lint({ ignores });
const proofseamLint: OxlintConfig = {
  ...sharedLint,
  overrides: (sharedLint.overrides ?? []).map((override) => ({
    ...override,
    files: override.files.filter((glob) => glob !== "packages/ops/src/**"),
  })),
};

const splitSuites = "packages/*/test/**/*-[0-9]{-mbt,.mbt}.test.ts";

const fsModuleCachePath = process.env.VITEST_FS_MODULE_CACHE_PATH;

export default defineConfig({
  resolve: { tsconfigPaths: true },
  test: {
    passWithNoTests: true,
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
    maxWorkers: Math.min(availableParallelism(), 4),
    sequence: {
      sequencer: TimeSequencer,
    },
    projects: [
      {
        extends: true,
        test: {
          name: "packages",
          isolate: false,
          include: ["packages/*/test/**/*.test.ts"],
          exclude: [
            "packages/cli/test/**/*.test.ts",
            "packages/core/test/{realize,witness,verifier}/**/*.test.ts",
          ],
        },
      },
      {
        extends: true,
        test: {
          name: "integration-realize",
          include: ["packages/core/test/realize/**/*.test.ts"],
          exclude: [
            "packages/core/test/realize/rust-realize*.test.ts",
            "packages/core/test/realize/sdf-equiv.test.ts",
            splitSuites,
          ],
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-realize-rust",
          include: ["packages/core/test/realize/rust-realize*.test.ts"],
          fileParallelism: false,
          hookTimeout: 30_000,
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-witness",
          include: ["packages/core/test/witness/**/*.test.ts"],
          exclude: [splitSuites],
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-verifier",
          include: [
            "packages/core/test/verifier/**/*.test.ts",
            "packages/cli/test/verify-assay{,-check}-integration-mbt.test.ts",
            "packages/cli/test/{base-statements,empty-check,empty-run,step-limit}.mbt.test.ts",
            "packages/cli/test/verify-refusal.mbt.test.ts",
            "packages/cli/test/policy-{check,diff,mint}-integration-mbt.test.ts",
          ],
          exclude: [
            "packages/core/test/verifier/kcheck-*-mutants.test.ts",
            splitSuites,
          ],
          hookTimeout: 30_000,
          maxConcurrency: 3,
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-cli",
          include: ["packages/cli/test/**/*.test.ts"],
          exclude: [
            "packages/cli/test/verify-assay{,-check}-integration-mbt.test.ts",
            "packages/cli/test/{base-statements,empty-check,empty-run,step-limit}.mbt.test.ts",
            "packages/cli/test/verify-refusal.mbt.test.ts",
            "packages/cli/test/policy-{check,diff,mint}-integration-mbt.test.ts",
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
        },
      },
      {
        extends: true,
        test: {
          name: "web",
          include: ["apps/web/test/**/*.test.ts"],
          testTimeout: 60_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-sdf",
          include: ["packages/core/test/realize/sdf-equiv.test.ts"],
          fileParallelism: false,
          testTimeout: 30_000,
        },
      },
      {
        extends: true,
        test: {
          name: "integration-kcheck-mutants",
          include: ["packages/core/test/verifier/kcheck-*-mutants.test.ts"],
          fileParallelism: false,
          testTimeout: 60_000,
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
        command: "bun run packages/core/scripts/lean-check.ts",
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
  fmt: fmt({ ignores }),
  lint: proofseamLint,
});
