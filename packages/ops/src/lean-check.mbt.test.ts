import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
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

it.effect(
  "lean:check propagates property program failures after normal and prebuilt builds",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { prebuilt: ["0", "1"], failure: ["exit 17", "kill -TERM $$"] },
        prop: ({ prebuilt, failure }) =>
          Effect.sync(() => {
            const root = fs.mkdtempSync(
              path.join(os.tmpdir(), "lean-properties-")
            );
            try {
              const script = "packages/ops/src/lean-check.ts";
              const lean = path.join(root, "lean");
              const build = path.join(lean, ".lake/build");
              const bin = path.join(build, "bin");
              const lib = path.join(build, "lib/lean");
              for (const dir of [
                bin,
                lib,
                path.join(lean, "pbt"),
                path.join(root, "packages/ops/src"),
              ]) {
                fs.mkdirSync(dir, { recursive: true });
              }
              fs.symlinkSync(
                path.join(REPO_ROOT, "node_modules"),
                path.join(root, "node_modules")
              );
              for (const file of [
                script,
                "lean/lean-toolchain",
                "lean/lakefile.toml",
              ]) {
                fs.copyFileSync(
                  path.join(REPO_ROOT, file),
                  path.join(root, file)
                );
              }
              for (const name of ["proofseam", "plausiblecheck"]) {
                fs.writeFileSync(
                  path.join(
                    lean,
                    name === "proofseam" ? "" : "pbt",
                    `${name}.lean`
                  ),
                  "import Std\n"
                );
                fs.writeFileSync(path.join(lib, `${name}.olean`), "");
              }
              for (const name of ["lake", "rustc", "leanchecker"]) {
                fs.writeFileSync(
                  path.join(bin, name),
                  '#!/bin/sh\necho "$@"\n',
                  { mode: 0o755 }
                );
              }
              fs.writeFileSync(
                path.join(bin, "pbt"),
                `#!/bin/sh\necho property-sentinel >&2\n${failure}\n`,
                { mode: 0o755 }
              );
              const result = spawnSync("bun", [script], {
                cwd: root,
                encoding: "utf8",
                env: {
                  ...process.env,
                  ELAN_HOME: build,
                  PROOFSEAM_LEAN_PREBUILT: prebuilt,
                },
              });
              assert.strictEqual(result.status, 1, result.stderr);
              assert.include(
                result.stdout,
                "build --wfail proofseam Assay pbt"
              );
              assert.strictEqual(
                Str.includes("--no-build")(result.stdout),
                prebuilt === "1"
              );
              assert.include(result.stderr, "property-sentinel");
            } finally {
              fs.rmSync(root, { recursive: true, force: true });
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);
