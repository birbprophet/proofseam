import { existsSync } from "node:fs";
import { registerHooks } from "node:module";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { BroadcastChannel } from "node:worker_threads";

import * as Str from "effect/String";

const progress = new BroadcastChannel("specs-anchors");
progress.unref();
let entry = "";
const importers = new Map<string, Set<string>>();
const registrations = new Map<string, string>();
const mark = (url: string): void => {
  if (registrations.has(url)) return;
  registrations.set(url, entry);
  for (const parent of importers.get(url) ?? []) mark(parent);
};

registerHooks({
  load(url, context, next) {
    if (Str.includes("?vitest=")(url)) {
      entry = url;
      progress.postMessage(fileURLToPath(url));
    }
    return next(url, context);
  },
  resolve(id, context, next) {
    const parent = context.parentURL;
    if (
      !entry ||
      !parent ||
      !Str.startsWith("file:")(parent) ||
      Str.includes("/node_modules/")(parent)
    )
      return next(id);
    if (id === "@effect/vitest" || id === "vitest" || id === "vite-plus/test") {
      mark(parent);
      return next(id);
    }
    if (Str.startsWith("@proofseam/")(id)) {
      const [, pkg = "", ...parts] = Str.split("/")(id);
      const path = resolve("packages", pkg, "src", ...parts);
      id = pathToFileURL(
        existsSync(path + ".ts") ? path + ".ts" : resolve(path, "index.ts")
      ).href;
    }
    if (
      Str.startsWith(".")(id) &&
      Str.endsWith(".test.ts")(id) &&
      context.parentURL !== undefined
    ) {
      mark(parent);
      return next(`${id}?wrapper=${encodeURIComponent(context.parentURL)}`);
    }
    const found = next(id);
    if (
      !Str.startsWith("file:")(found.url) ||
      Str.includes("/node_modules/")(found.url)
    )
      return found;
    const parents = importers.get(found.url) ?? new Set<string>();
    parents.add(parent);
    importers.set(found.url, parents);
    const owner = registrations.get(found.url);
    if (owner === undefined) return found;
    mark(parent);
    if (owner === entry) return found;
    const url = new URL(found.url);
    url.searchParams.set("registration", entry);
    return { ...found, url: url.href };
  },
});
