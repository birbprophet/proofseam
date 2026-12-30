import { existsSync, writeSync, readFileSync } from "node:fs";
import { dirname, resolve, relative } from "node:path";
import { env } from "node:process";
import { BroadcastChannel } from "node:worker_threads";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import type * as Fiber from "effect/Fiber";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as S from "effect/Schema";
import { createVitest } from "vite-plus/test/node";

import type { Test } from "./specs-anchors-tests.ts";

const { files, configs, twins, projects } = S.decodeSync(
  S.fromJsonString(
    S.Struct({
      files: S.Array(S.String),
      configs: S.Array(S.Struct({ file: S.String, config: S.String })),
      twins: S.Array(S.String),
      projects: S.Array(S.String),
    })
  )
)(readFileSync(0, "utf8"));
const expected = resolve("packages/core/src/specs-anchors-runner.fake.ts");
const errors: Array<string> = [];
const inspect = async (
  root: string,
  config: string | undefined,
  paths: ReadonlyArray<string>,
  required: boolean
) => {
  const ctx = await createVitest({
    root,
    ...(config === undefined ? {} : { config }),
    watch: false,
    run: true,
    cache: false,
    fsModuleCache: false,
  });
  try {
    const specs = await ctx.globTestSpecifications();
    for (const project of ctx.projects) {
      if (project.config.runner !== expected)
        errors.push(
          `${config ?? root}: project ${project.name} must use ${expected}`
        );
    }
    for (const file of paths) {
      const matches = Arr.filter(specs, (s) => s.moduleId === resolve(file));
      if (required) {
        if (!Arr.some(matches, (s) => projects.includes(s.project.name)))
          errors.push(
            `${file}: twin outside required ready.yml Vitest projects`
          );
      } else if (matches.length === 0)
        errors.push(`${file}: no Vitest project in ${config ?? root}`);
    }
  } finally {
    await ctx.close();
  }
};
if (!existsSync(expected)) errors.push(`missing runner: ${expected}`);
await inspect(resolve("."), undefined, twins, true);
env["FORMAL_MUTANT_PLAN"] = "collect";
const groups = new Map<
  string,
  { root: string; config: string | undefined; paths: Array<string> }
>();
for (const file of files) {
  let owner = dirname(file);
  while (owner !== "." && !existsSync(resolve(owner, "package.json")))
    owner = dirname(owner);
  const root = resolve(owner);
  const override = Option.getOrUndefined(
    Arr.findFirst(configs, (c) => c.file === file)
  )?.config;
  const config = override === undefined ? undefined : resolve(override);
  const key = `${root}\0${config ?? ""}`;
  const group = groups.get(key) ?? { root, config, paths: [] };
  group.paths.push(file);
  groups.set(key, group);
}
for (const { root, config, paths } of groups.values())
  await inspect(root, config, paths, false);
const vitest = await createVitest({
  config: false,
  watch: false,
  run: true,
  cache: false,
  fsModuleCache: false,
  maxWorkers: 1,
  isolate: false,
  pool: "threads",
  allowOnly: false,
  include: [...files],
  experimental: { viteModuleRunner: false, nodeLoader: false },
  execArgv: [
    "--import",
    resolve(import.meta.dirname, "specs-anchors-resolve.ts"),
  ],
});
const progress = new BroadcastChannel("specs-anchors");
let timer: Fiber.Fiber<void> | undefined;
progress.onmessage = ({ data }) => {
  if (typeof data !== "string") return;
  timer?.interruptUnsafe();
  writeSync(2, `loading ${data}\n`);
  timer = Effect.runFork(
    Effect.delay(
      Effect.sync(() => {
        process.stderr.write(`collection timed out loading ${data}`, () => {
          process.exit(1);
        });
      }),
      15_000
    )
  );
};
try {
  const { testModules, unhandledErrors } = await vitest.collect([], {
    staticParse: false,
  });
  errors.push(...Arr.map(unhandledErrors, (e) => String(e)));
  const result = new Map<string, ReadonlyArray<Test>>();
  for (const mod of testModules) {
    const file = relative(vitest.config.root, mod.moduleId);
    if (result.has(file)) errors.push(`${file}: collected twice`);
    for (const e of mod.errors()) errors.push(`${file}: ${e.message}`);
    for (const suite of mod.children.allSuites())
      for (const e of suite.errors()) errors.push(`${file}: ${e.message}`);
    for (const test of mod.children.allTests())
      for (const e of test.result().errors ?? [])
        errors.push(`${file}: ${test.fullName}: ${e.message}`);
    result.set(
      file,
      Arr.map([...mod.children.allTests()], (test) => ({
        title: test.fullName,
        mode: test.options.mode,
        fails: test.options.fails === true,
      }))
    );
  }
  if (errors.length > 0) process.exitCode = 1;
  process.stdout.write(
    S.encodeSync(S.fromJsonString(S.Unknown))({
      errors,
      tests: R.fromEntries(result),
    })
  );
} finally {
  timer?.interruptUnsafe();
  progress.close();
  await vitest.close();
}
