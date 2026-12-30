import { writeSync, readFileSync } from "node:fs";
import { resolve, relative } from "node:path";
import { BroadcastChannel } from "node:worker_threads";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import type * as Fiber from "effect/Fiber";
import * as R from "effect/Record";
import * as S from "effect/Schema";
import { createVitest } from "vite-plus/test/node";

import type { Test } from "./specs-anchors-tests.ts";

const files = S.decodeSync(S.fromJsonString(S.Array(S.String)))(
  readFileSync(0, "utf8")
);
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
const verified = S.is(S.Struct({ contextSafe: S.Literal(true) }));
let timer: Fiber.Fiber<void> | undefined;
progress.onmessage = ({ data }) => {
  if (typeof data !== "string") return;
  timer?.interruptUnsafe();
  writeSync(2, `loading ${data}\n`);
  timer = Effect.runFork(
    Effect.delay(
      Effect.sync(() => {
        writeSync(2, `collection timed out loading ${data}`);
        process.exit(1);
      }),
      15_000
    )
  );
};
try {
  const { testModules, unhandledErrors } = await vitest.collect([], {
    staticParse: false,
  });
  const errors = Arr.map(unhandledErrors, (e) => String(e));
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
        contextSafe: verified(test.meta()),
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
