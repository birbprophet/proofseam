import { defineConfig } from "vite-plus";

const warmSuites = [
  "src/{contract-lock-self,contract-lock-self-2,contract-mirror-guard,dogfood-lake,dogfood-mint,dogfood-mint-2,dogfood-receipt,dogfood-statements,driver-catch-guard,driver-catch-guard-2,driver-catch-guard-3,driver-catch-guard-4,driver-keywords,eager-import-guard,kcheck-realize,kcheck-realize-2,kcheck-realize-3,kcheck-realize-4,kcheck-realize-5,kcheck-realize-6,kcheck-realize-7,kcheck-realize-8,merge-base,select-shards,select-shards-git,select-shards-imports,specs-anchors,step-limit}.mbt.test.ts",
];

const underFormal = process.env["FORMAL_MUTANT_PLAN"] !== undefined;

export default defineConfig({
  resolve: { tsconfigPaths: true },
  test: {
    runner: "../core/src/specs-anchors-runner.fake.ts",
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
});
