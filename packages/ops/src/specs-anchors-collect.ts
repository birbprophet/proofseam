import { readFileSync } from "node:fs";
import { resolve, relative } from "node:path";

import * as Arr from "effect/Array";
import * as R from "effect/Record";
import * as S from "effect/Schema";
import { createVitest } from "vite-plus/test/node";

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
  allowOnly: true,
  include: [...files],
  experimental: { viteModuleRunner: false, nodeLoader: false },
  execArgv: [
    "--import",
    resolve(import.meta.dirname, "specs-anchors-resolve.ts"),
  ],
});
try {
  const { testModules, unhandledErrors } = await vitest.collect([], {
    staticParse: false,
  });
  const errors = Arr.map(unhandledErrors, (e) => String(e));
  const result = new Map<
    string,
    ReadonlyArray<{ title: string; mode: string; fails: boolean }>
  >();
  for (const mod of testModules) {
    const file = relative(vitest.config.root, mod.moduleId);
    if (result.has(file)) errors.push(`${file}: collected twice`);
    for (const e of mod.errors()) errors.push(`${file}: ${e.message}`);
    for (const suite of mod.children.allSuites())
      for (const e of suite.errors()) errors.push(`${file}: ${e.message}`);
    result.set(
      file,
      Arr.map([...mod.children.allTests()], (test) => ({
        title: test.fullName,
        mode: test.options.mode,
        fails: test.options.fails === true,
      }))
    );
  }
  if (errors.length > 0) {
    process.stderr.write(Arr.join(errors, "\n"));
    process.exitCode = 1;
  } else
    process.stdout.write(
      S.encodeSync(S.fromJsonString(S.Unknown))(R.fromEntries(result))
    );
} finally {
  await vitest.close();
}
