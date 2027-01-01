import { defineConfig } from "vite-plus";

export default defineConfig({
  resolve: { tsconfigPaths: true },
  test: { runner: "../core/src/specs-anchors-runner.fake.ts" },
  pack: {
    dts: true,
    entry: [
      "src/index.ts",
      "src/cli.ts",
      "src/contract.ts",
      "src/witness-cli.ts",
    ],
    copy: [
      { from: "../core/src/witness/driver.lean", to: "dist" },
      { from: "../core/src/witness/driver/prelude.lean", to: "dist/driver" },
      { from: "../core/src/witness/driver/tactics.lean", to: "dist/driver" },
      { from: "../core/src/witness/driver/compare.lean", to: "dist/driver" },
      { from: "../core/src/witness/driver/analyzea.lean", to: "dist/driver" },
      { from: "../core/src/witness/driver/analyzeb.lean", to: "dist/driver" },
      { from: "../core/src/witness/driver/gate.lean", to: "dist/driver" },
      { from: "../../lean/lakefile.toml", to: "dist/assay" },
      { from: "../../lean/lake-manifest.json", to: "dist/assay" },
      { from: "../../lean/lean-toolchain", to: "dist/assay" },
    ],
    deps: {
      alwaysBundle: [/^@proofseam\/core(?:\/|$)/],
      onlyBundle: false,
    },
  },
});
