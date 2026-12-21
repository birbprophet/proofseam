import { defineConfig } from "vite-plus";

export default defineConfig({
  resolve: { tsconfigPaths: true },
  pack: {
    dts: true,
    entry: ["src/index.ts", "src/cli.ts", "src/witness-cli.ts"],
    copy: [{ from: "../core/src/witness/driver.lean", to: "dist" }],
    deps: {
      alwaysBundle: [/^@proofseam\/core(?:\/|$)/],
      onlyBundle: false,
    },
  },
});
