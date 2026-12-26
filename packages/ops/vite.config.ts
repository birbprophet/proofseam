import { defineConfig } from "vite-plus";

const warmSuites = [
  "src/{contract-lock-self,contract-lock-self-2,dogfood-lake,dogfood-mint,dogfood-mint-2,dogfood-receipt,dogfood-statements,dogfood-statements-2,specs-anchors}.mbt.test.ts",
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
});
