import { spawnSync } from "node:child_process";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { leanAntiSlopFindings } from "./lean-check.ts";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../..");

const DISALLOWED_SNIPPETS = [
  "set_option linter.unusedVariables false",
  "set_option weak.linter.unusedTactic false",
  "set_option weak.linter.all false",
  "set_option warningAsError false",
  "set_option debug.skipKernelTC true",
  "theorem bad : True := sorry",
  "theorem bad : True := by admit",
  "axiom bad : False",
] as const;

const ProbeResult = Schema.fromJsonString(
  Schema.Struct({
    good: Schema.Struct({
      exeNames: Schema.Array(Schema.String),
      exeSrcDirs: Schema.Array(Schema.String),
      errors: Schema.Array(Schema.String),
    }),
    unnamed: Schema.Struct({
      errors: Schema.Array(Schema.String),
    }),
    overlap: Schema.Struct({
      errors: Schema.Array(Schema.String),
    }),
  })
);

it.effect(
  "leanAntiSlopFindings rejects linter disables and soundness escapes in both library and exe sources",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          snippet: DISALLOWED_SNIPPETS,
          forbidPlausible: [true, false],
        },
        prop: ({ snippet, forbidPlausible }) =>
          Effect.sync(() => {
            const hits = leanAntiSlopFindings({
              file: forbidPlausible
                ? "lean/proofseam/sample.lean"
                : "lean/pbt/plausiblecheck.lean",
              source: `${snippet}\n`,
              isRoot: false,
              forbidPlausible,
            });
            assert.isAbove(
              hits.length,
              0,
              `expected finding for ${snippet} (forbidPlausible=${String(forbidPlausible)})`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");

      const libPlausible = leanAntiSlopFindings({
        file: "lean/proofseam/sample.lean",
        source: "import Plausible\n",
        isRoot: false,
        forbidPlausible: true,
      });
      assert.isAbove(libPlausible.length, 0);

      const exePlausible = leanAntiSlopFindings({
        file: "lean/pbt/plausiblecheck.lean",
        source: "import Plausible\n",
        isRoot: false,
        forbidPlausible: false,
      });
      assert.strictEqual(exePlausible.length, 0);
    })
);

it("parseLakefile extracts lean_exe names and fails closed on unnamed executables", () => {
  const probe = Arr.join(
    [
      'import { parseLakefile } from "./packages/ops/src/lean-check.ts";',
      'const good = parseLakefile(\'name = "demo"\\ndefaultTargets = ["proofseam", "pbt"]\\n[[lean_lib]]\\nname = "proofseam"\\n[[lean_exe]]\\nname = "pbt"\\nsrcDir = "pbt"\\nroot = "plausiblecheck"\\n\');',
      'const unnamed = parseLakefile(\'name = "demo"\\n[[lean_lib]]\\nname = "proofseam"\\n[[lean_exe]]\\nsrcDir = "pbt"\\nroot = "plausiblecheck"\\n\');',
      'const overlap = parseLakefile(\'name = "demo"\\n[[lean_lib]]\\nname = "pbt"\\n[[lean_exe]]\\nname = "pbt"\\nsrcDir = "pbt"\\nroot = "plausiblecheck"\\n\');',
      "process.stdout.write(JSON.stringify({ good, unnamed, overlap }));",
    ],
    "\n"
  );
  const result = spawnSync("bun", ["-e", probe], {
    cwd: REPO_ROOT,
    encoding: "utf8",
  });
  assert.strictEqual(result.status, 0, result.stderr);
  const parsed = Schema.decodeSync(ProbeResult)(result.stdout);
  assert.deepStrictEqual(parsed.good.exeNames, ["pbt"]);
  assert.deepStrictEqual(parsed.good.exeSrcDirs, ["pbt"]);
  assert.strictEqual(parsed.good.errors.length, 0);
  assert.isAbove(
    Arr.filter(parsed.unnamed.errors, Str.includes("without name")).length,
    0
  );
  assert.isAbove(
    Arr.filter(parsed.overlap.errors, Str.includes("overlaps")).length,
    0
  );
});
