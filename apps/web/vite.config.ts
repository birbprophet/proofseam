import tailwindcss from "@tailwindcss/vite";
import * as Str from "effect/String";
import { defineConfig, type Plugin } from "vite-plus";

const inlineCssPlugin = (): Plugin => ({
  name: "inline-built-css",
  apply: "build",
  enforce: "post",
  generateBundle(_options, bundle) {
    if (!("index.html" in bundle)) return;
    const htmlChunk = bundle["index.html"];
    if (htmlChunk.type !== "asset") return;
    let html = String(htmlChunk.source);
    const linkPattern =
      /<link\s+rel="stylesheet"[^>]*href="\/(assets\/[^"]+\.css)"[^>]*>/g;
    for (const match of html.matchAll(linkPattern)) {
      const cssFile = match[1];
      if (!(cssFile in bundle)) continue;
      const cssChunk = bundle[cssFile];
      if (cssChunk.type !== "asset") continue;
      html = Str.replace(
        match[0],
        `<style>${Str.trim(String(cssChunk.source))}</style>`
      )(html);
      delete bundle[cssFile];
    }
    htmlChunk.source = html;
  },
});

export default defineConfig({
  plugins: [tailwindcss(), inlineCssPlugin()],
  build: { assetsInlineLimit: 0 },
});
