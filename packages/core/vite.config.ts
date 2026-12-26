import { defineConfig } from "vite-plus";

const warmSuites = [
  "src/{contract,witness}/**/!(shell-scan.mbt|witness-staging.mbt).test.ts",
  "src/harness/**/*.test.ts",
  "src/realize/**/!(proc-staging.mbt|proc-staging-2.mbt|rust-realize-sequences.mbt|rust-realize-vectors.mbt|rust-syntax-lazy.mbt|sdf-equiv.mbt).test.ts",
  "src/verifier/{anti-theater-evidence,assay-discovery,assay-external-flags,assay-provision,audit-rows,axiom-rows,immutability-report,immutability-scope,meta-policy,module-workers,name-grammar,olean-deps,option-scanner,refusal-message,statement-immutability}.mbt.test.ts",
];

const underFormal = process.env["FORMAL_MUTANT_PLAN"] !== undefined;

export default defineConfig({
  resolve: { tsconfigPaths: true },
  test: {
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
    ],
  },
});
