import { existsSync } from "node:fs";
import { registerHooks } from "node:module";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { BroadcastChannel } from "node:worker_threads";

import { parseExpression } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";
import type { TestRunner } from "vite-plus/test";

const progress = new BroadcastChannel("specs-anchors");
progress.unref();
let entry = "";
const safe = (callback: unknown, data: number) => {
  if (typeof callback !== "function") return false;
  const parsed = Result.try(() =>
    parseExpression(`(${Function.prototype.toString.call(callback)})`, {
      sourceType: "module",
      plugins: ["typescript"],
    })
  );
  if (Result.isFailure(parsed)) return false;
  const fn = parsed.success;
  if (fn.type !== "ArrowFunctionExpression") return false;
  return (
    fn.params.length <= data &&
    !Arr.some(fn.params, (p) => p.type === "RestElement")
  );
};

type Runner = typeof TestRunner;
interface Registration {
  (...args: unknown[]): unknown;
  readonly [key: PropertyKey]: unknown;
}
const callable = (value: unknown): value is Registration =>
  typeof value === "function";
export const observe = ({
  api,
  runner,
  chain,
}: {
  readonly api: Registration;
  readonly runner: Runner;
  readonly chain: ReadonlyArray<string>;
}): Registration =>
  new Proxy(api, {
    get(target, key) {
      const member: unknown = target[key];
      return callable(member)
        ? observe({ api: member, runner, chain: [...chain, String(key)] })
        : member;
    },
    apply(target, self, args: unknown[]) {
      const tasks = runner.getCurrentSuite().tasks;
      const start = tasks.length;
      const result: unknown = target.apply(self, args);
      if (tasks.length > start) {
        const callback = Arr.findLast(args, (a) => typeof a === "function");
        const data =
          chain.includes("prop") ||
          chain.includes("for") ||
          chain.includes("each")
            ? 1
            : 0;
        const checked = callback._tag === "Some" && safe(callback.value, data);
        for (const task of Arr.drop(tasks, start))
          if (task.type === "test")
            Reflect.set(task.meta, "contextSafe", checked);
      }
      return callable(result)
        ? observe({ api: result, runner, chain })
        : result;
    },
  });

const adapter = (url: string, id: string) => {
  const names =
    id === "@effect/vitest"
      ? ["it", "test", "effect", "live", "prop"]
      : ["it", "test"];
  const source =
    `export * from "${url}"; import * as api from "${url}"; import {observe} from "${import.meta.url}";` +
    Arr.join(
      Arr.map(
        names,
        (name) =>
          `export const ${name}=observe({api:api.${name},runner:api.TestRunner,chain:["${name}"]});`
      ),
      ""
    );
  return {
    url: "data:text/javascript," + encodeURIComponent(source),
    shortCircuit: true,
  };
};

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
      return adapter(next(id).url, id);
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
