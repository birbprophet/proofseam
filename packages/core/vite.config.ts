import { defineConfig } from "vite-plus";

const warmSuites = [
  "src/{contract,witness}/**/!(witness-staging.mbt).test.ts",
  "src/harness/**/*.test.ts",
  "src/realize/**/!(rust-realize-sequences.mbt|rust-realize-vectors.mbt|rust-syntax-lazy.mbt|sdf-equiv.mbt).test.ts",
  "src/verifier/**/!(driver-cache.mbt|executable-identity.mbt|executable-toctou.mbt|kcheck-*-mutants.mbt|lean-services.mbt).test.ts",
];

const underFormal = process.env["FORMAL_MUTANT_PLAN"] !== undefined;

export default defineConfig({
  resolve: { tsconfigPaths: true },
  test: {
    runner: "./src/specs-anchors-runner.fake.ts",
    ...(underFormal ? { maxWorkers: 1 } : {}),
    projects: [
      {
        extends: true,
        test: {
          name: "warm",
          include: warmSuites,
          pool: "threads",
          isolate: !underFormal,
        },
      },
      {
        extends: true,
        test: {
          name: "isolated",
          include: ["src/**/*.test.ts"],
          exclude: warmSuites,
        },
      },
    ],
  },
  pack: {
    dts: true,
    entry: [
      "src/index.ts",
      "src/contract/index.ts",
      "src/verifier/index.ts",
      "src/verifier/anti-theater-mint.ts",
      "src/verifier/independent-kernel.ts",
      "src/verifier/nanoda-quorum.ts",
      "src/verifier/statement-inspect.ts",
      "src/verifier/vacuity-gate.ts",
      "src/verifier/verdict-axioms.ts",
      "src/realize/index.ts",
      "src/realize/cli.ts",
      "src/realize/rust-toolchain.ts",
      "src/witness/index.ts",
      "src/witness/stateful-drift.ts",
    ],
    copy: [
      { from: "src/witness/driver.lean", to: "dist/witness" },
      { from: "src/witness/driver.lean", to: "dist" },
      { from: "src/witness/driver/prelude.lean", to: "dist/witness/driver" },
      { from: "src/witness/driver/tactics.lean", to: "dist/witness/driver" },
      { from: "src/witness/driver/compare.lean", to: "dist/witness/driver" },
      { from: "src/witness/driver/analyze-a.lean", to: "dist/witness/driver" },
      { from: "src/witness/driver/analyze-b.lean", to: "dist/witness/driver" },
      { from: "src/witness/driver/gate.lean", to: "dist/witness/driver" },
      { from: "src/witness/driver/prelude.lean", to: "dist/driver" },
      { from: "src/witness/driver/tactics.lean", to: "dist/driver" },
      { from: "src/witness/driver/compare.lean", to: "dist/driver" },
      { from: "src/witness/driver/analyze-a.lean", to: "dist/driver" },
      { from: "src/witness/driver/analyze-b.lean", to: "dist/driver" },
      { from: "src/witness/driver/gate.lean", to: "dist/driver" },
    ],
  },
});
