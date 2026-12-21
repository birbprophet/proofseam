import { defineConfig } from "vite-plus";

export default defineConfig({
  resolve: { tsconfigPaths: true },
  pack: {
    dts: true,
    entry: ["src/index.ts", "src/cli.ts", "src/witness-cli.ts"],
  },
});
