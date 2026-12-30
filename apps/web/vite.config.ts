import tailwindcss from "@tailwindcss/vite";
import * as Str from "effect/String";
import { defineConfig, type Plugin } from "vite-plus";

const inlineCssPlugin = (): Plugin => ({
  name: "inline-built-css",
  apply: "build",
  enforce: "post",
  generateBundle(_options, bundle) {
    const linkPattern =
      /<link\s+rel="stylesheet"[^>]*href="\/(assets\/[^"]+\.css)"[^>]*>/g;
    const inlined = new Set<string>();
    for (const page of ["index.html", "brand.html"]) {
      const htmlChunk = page in bundle ? bundle[page] : undefined;
      if (htmlChunk?.type !== "asset")
        throw new Error(`Missing built page ${page}`);
      let html = String(htmlChunk.source);
      for (const [tag, cssFile] of html.matchAll(linkPattern)) {
        if (!(cssFile in bundle)) continue;
        const cssChunk = bundle[cssFile];
        if (cssChunk.type !== "asset") continue;
        html = Str.replace(
          tag,
          `<style>${Str.trim(String(cssChunk.source))}</style>`
        )(html);
        inlined.add(cssFile);
      }
      htmlChunk.source = html;
    }
    for (const cssFile of inlined) delete bundle[cssFile];
  },
});

const underFormal = process.env["FORMAL_MUTANT_PLAN"] !== undefined;

export default defineConfig({
  plugins: [tailwindcss(), inlineCssPlugin()],
  test: {
    runner: "../../packages/core/src/specs-anchors-runner.fake.ts",
    pool: "threads",
    isolate: !underFormal,
  },
  build: {
    assetsInlineLimit: 0,
    rolldownOptions: { input: ["index.html", "brand.html"] },
  },
});
