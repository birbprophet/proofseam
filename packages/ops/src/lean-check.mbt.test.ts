import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { withLakeWorkspaceLockPromise } from "@proofseam/core/realize";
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
              fs.symlinkSync(
                path.join(REPO_ROOT, "tsconfig.json"),
                path.join(root, "tsconfig.json")
              );
              fs.symlinkSync(
                path.join(REPO_ROOT, "packages/core"),
                path.join(root, "packages/core")
              );
              for (const file of [
                script,
                "packages/ops/src/lean-check-static.ts",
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
              fs.writeFileSync(
                path.join(bin, "lean"),
                "#!/bin/sh\necho 0123456789abcdef\n",
                { mode: 0o755 }
              );
              fs.writeFileSync(
                path.join(bin, "pbt.trace"),
                '{"outputs":"0123456789abcdef"}'
              );
              fs.writeFileSync(path.join(bin, "pbt.hash"), "0123456789abcdef");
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

it.effect(
  "lean:check rejects a restored passing binary after a failing rebuild in both modes",
  () =>
    Effect.gen(function* () {
      const root = fs.mkdtempSync(path.join(os.tmpdir(), "lean-restore-"));
      try {
        const script = "packages/ops/src/lean-check.ts";
        const lean = path.join(root, "lean");
        const source = path.join(lean, "pbt/plausiblecheck.lean");
        const binary = path.join(lean, ".lake/build/bin/pbt");
        const saved = path.join(root, "saved");
        fs.mkdirSync(path.dirname(source), { recursive: true });
        fs.mkdirSync(path.dirname(path.join(root, script)), {
          recursive: true,
        });
        fs.symlinkSync(
          path.join(REPO_ROOT, "node_modules"),
          path.join(root, "node_modules")
        );
        fs.symlinkSync(
          path.join(REPO_ROOT, "tsconfig.json"),
          path.join(root, "tsconfig.json")
        );
        fs.symlinkSync(
          path.join(REPO_ROOT, "packages/core"),
          path.join(root, "packages/core")
        );
        for (const file of [
          script,
          "packages/ops/src/lean-check-static.ts",
          "lean/lean-toolchain",
        ]) {
          fs.copyFileSync(path.join(REPO_ROOT, file), path.join(root, file));
        }
        fs.writeFileSync(
          path.join(lean, "lakefile.toml"),
          `name = "demo"
[leanOptions]
warningAsError = true
autoImplicit = false
relaxedAutoImplicit = false
[[lean_lib]]
name = "proofseam"
[[lean_lib]]
name = "Assay"
[[lean_exe]]
name = "pbt"
srcDir = "pbt"
root = "plausiblecheck"
`
        );
        for (const name of ["proofseam", "Assay"]) {
          fs.writeFileSync(path.join(lean, `${name}.lean`), "import Std\n");
        }
        fs.writeFileSync(
          source,
          'def main : IO Unit := do\n  IO.println "old-program"\n'
        );
        const args = ["build", "--wfail", "proofseam", "Assay", "pbt"];
        let env = process.env;
        let build = spawnSync("lake", args, { cwd: lean, encoding: "utf8" });
        if (
          build.error &&
          "code" in build.error &&
          build.error.code === "ENOENT"
        ) {
          const bin = path.join(root, "bin");
          fs.mkdirSync(bin);
          const tool = (name: string, body: string) =>
            fs.writeFileSync(
              path.join(bin, name),
              `#!/bin/sh\nset -eu\n${body}\n`,
              { mode: 0o755 }
            );
          tool("leanchecker", "exit 0");
          tool("rustc", "exit 0");
          tool("lean", "sha256sum .lake/build/bin/pbt | cut -c1-16");
          tool(
            "lake",
            `src=pbt/plausiblecheck.lean
out=.lake/build/bin/pbt
lib=.lake/build/lib/lean
mkdir -p .lake/build/bin "$lib"
cmp -s "$src" "$lib/plausiblecheck.olean" && exit 0
case "$*" in *--no-build*) exit 1 ;; esac
cp "$src" "$lib/plausiblecheck.olean"
touch "$lib/proofseam.olean" "$lib/Assay.olean"
echo '#!/bin/sh' > "$out"
echo 'echo old-program' >> "$out"
if grep -q sentinel "$src"; then echo 'echo sentinel >&2; exit 1' >> "$out"; fi
chmod +x "$out"
hash=$(lean)
printf '%s' "$hash" > "$out.hash"
printf '{"outputs":"%s"}' "$hash" > "$out.trace"`
          );
          env = {
            ...env,
            ELAN_HOME: root,
            PATH: `${bin}${path.delimiter}${env.PATH ?? ""}`,
          };
          build = spawnSync("lake", args, { cwd: lean, env, encoding: "utf8" });
        }
        assert.strictEqual(build.status, 0, build.stdout + build.stderr);
        const copy = (from: string, to: string) => {
          const result = spawnSync("cp", ["-p", from, to], {
            encoding: "utf8",
          });
          assert.strictEqual(result.status, 0, result.stderr);
        };
        copy(binary, saved);
        fs.appendFileSync(source, '  throw (IO.userError "sentinel")\n');
        for (const restored of [false, true]) {
          if (restored) copy(saved, binary);
          const verdict = yield* exhaustive({
            axes: { prebuilt: ["0", "1"] },
            prop: ({ prebuilt }) =>
              Effect.sync(() => {
                const result = spawnSync("bun", [script], {
                  cwd: root,
                  encoding: "utf8",
                  env: { ...env, PROOFSEAM_LEAN_PREBUILT: prebuilt },
                });
                assert.strictEqual(result.status, 1, result.stderr);
                assert.include(
                  result.stderr,
                  restored ? "pbt differs from Lake link output" : "sentinel"
                );
                if (restored) assert.notInclude(result.stdout, "old-program");
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    }),
  60_000
);

it("lean:check enforces Lake workspace lock, sets GIT_OPTIONAL_LOCKS=0, and releases lock on failure", async () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "lean-lock-check-"));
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
    fs.symlinkSync(
      path.join(REPO_ROOT, "tsconfig.json"),
      path.join(root, "tsconfig.json")
    );
    fs.symlinkSync(
      path.join(REPO_ROOT, "packages/core"),
      path.join(root, "packages/core")
    );
    for (const file of [
      script,
      "packages/ops/src/lean-check-static.ts",
      "lean/lean-toolchain",
      "lean/lakefile.toml",
    ]) {
      fs.copyFileSync(path.join(REPO_ROOT, file), path.join(root, file));
    }
    for (const name of ["proofseam", "plausiblecheck"]) {
      fs.writeFileSync(
        path.join(lean, name === "proofseam" ? "" : "pbt", `${name}.lean`),
        "import Std\n"
      );
      fs.writeFileSync(path.join(lib, `${name}.olean`), "");
    }
    const envLog = path.join(root, "lake-git-env");
    fs.writeFileSync(
      path.join(bin, "lake"),
      `#!/bin/sh\nprintf '%s' "\${GIT_OPTIONAL_LOCKS:-unset}" > "${envLog}"\nexit 19\n`,
      { mode: 0o755 }
    );
    for (const name of ["rustc", "leanchecker", "lean"]) {
      fs.writeFileSync(path.join(bin, name), "#!/bin/sh\nexit 0\n", {
        mode: 0o755,
      });
    }
    const contended = await withLakeWorkspaceLockPromise({
      workspaceDir: lean,
      timeoutMs: 1_000,
      pollMs: 10,
      run: () =>
        Promise.resolve(
          spawnSync("bun", [script], {
            cwd: root,
            encoding: "utf8",
            env: {
              ...process.env,
              ELAN_HOME: build,
              PROOFSEAM_LAKE_LOCK_TIMEOUT_MS: "80",
            },
          })
        ),
    });
    assert.notStrictEqual(contended.status, 0);
    assert.isFalse(fs.existsSync(envLog));

    const released = spawnSync("bun", [script], {
      cwd: root,
      encoding: "utf8",
      env: {
        ...process.env,
        ELAN_HOME: build,
        PROOFSEAM_LAKE_LOCK_TIMEOUT_MS: "2000",
      },
    });
    assert.strictEqual(released.status, 19);
    assert.strictEqual(fs.readFileSync(envLog, "utf8"), "0");
    const unlocked = await withLakeWorkspaceLockPromise({
      workspaceDir: lean,
      timeoutMs: 0,
      pollMs: 10,
      run: () => Promise.resolve("reacquired"),
    });
    assert.strictEqual(unlocked, "reacquired");
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});
