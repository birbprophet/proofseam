import { execFileSync } from "node:child_process";
import { mkdtempDisposableSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { Effect } from "effect";
import * as Arr from "effect/Array";

import { MARK_PATH, SHARE_IMAGE } from "./pages.ts";
import { inlineTokens } from "./theme.ts";

const { width, height, headline, line } = SHARE_IMAGE;
const asset = (name: string) => new URL(`../public/${name}`, import.meta.url);
const embed = (name: string, type: string) =>
  `url(data:${type};base64,${readFileSync(asset(name), "base64")})`;
const face = (name: string, weight: number) =>
  `@font-face{font-family:Space;font-weight:${weight};src:${embed(name, "font/woff2")}}`;

const style = `${face("face0.woff2", 400)}${face("face2.woff2", 600)}${inlineTokens(
  `*{margin:0}body{width:${width}px;height:${height}px;overflow:hidden;background:linear-gradient(var(--color-surface) 16px,transparent 120px),${embed("lake.webp", "image/webp")} 0 16px/cover no-repeat;color:var(--color-ink);font-family:Space;text-align:center;text-shadow:var(--text-shadow-lake)}.brand{display:flex;justify-content:center;align-items:center;gap:14px;padding-top:42px;font-size:42px;font-weight:600;letter-spacing:var(--tracking-brand)}svg{width:58px}h1{margin-top:8px;font-size:92px;font-weight:600;line-height:1;letter-spacing:var(--tracking-title)}p{margin-top:12px;font-size:36px;line-height:1.1;letter-spacing:var(--tracking-body)}`
)}`;
const html = `<!doctype html><meta charset="utf-8"><style>${style}</style><div class="brand"><svg viewBox="0 0 32 30" fill="currentColor"><path d="${MARK_PATH}"/></svg>Proofseam</div><h1>${Arr.join(headline, "<br>")}</h1><p>${Arr.join(line, "<br>")}</p>`;

using work = mkdtempDisposableSync(join(import.meta.dirname, "share-image-"));
const page = join(work.path, "share.html");
const shot = join(work.path, "share.png");
await Effect.runPromise(
  writeFileAtomic(page, html).pipe(Effect.provide(NodeServices.layer))
);
execFileSync("google-chrome", [
  "--headless",
  "--hide-scrollbars",
  "--force-device-scale-factor=1",
  `--window-size=${width},${height}`,
  `--screenshot=${shot}`,
  page,
]);
execFileSync("convert", [
  shot,
  "-strip",
  "-colors",
  "256",
  `PNG8:${fileURLToPath(asset("og.png"))}`,
]);
