import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { resolveStagedExec } from "../../staged-exec.ts";
import { hostOps } from "../../staged-harness.fake.ts";
import * as V from "../../verifier/sandbox.ts";
import * as W from "../runtime.ts";
import { LAKE, stagingOps } from "./support.fake.ts";

const { write } = hostOps;
const { readUtf8, run, setup, withHome } = stagingOps;

const report = `#!/bin/sh
/usr/bin/env | /usr/bin/sort
if /usr/bin/true; then echo started; fi
if [ -r "$1/.git/config" ] || [ -s "$1/.git" ] && [ -f "$1/.git" ]; then echo metadata; fi
if [ -f "$1/.git/config" ]; then echo directory; fi
`;

export const testComparesWitnessWithVerifier = () =>
  Effect.gen(function* () {
    const result = yield* exhaustive({
      axes: { folder: ["", "one/two"], file: [true, false] },
      prop: ({ folder, file }) =>
        withHome((root) =>
          Effect.gen(function* () {
            const { rt, stage, bin } = yield* setup(root);
            const cmd = path.join(bin, "report");
            write(cmd, report);
            const dir = path.join(stage, folder);
            write(path.join(dir, file ? ".git" : ".git/config"), "data");
            const exe = yield* Effect.fromResult(resolveStagedExec(cmd));
            const env = { ...rt.env, LEAN_PATH: stage };
            const spec = {
              stageDir: stage,
              elanHome: env.ELAN_HOME,
              command: cmd,
              args: [dir],
              env,
            };
            const mac = V.buildSandboxInvocation({
              ...spec,
              platform: "darwin",
              sandboxBin: "/usr/bin/sandbox-exec",
              tmpDir: stage,
            });
            const lakeExe = yield* Effect.fromResult(
              resolveStagedExec(rt.q("lake"))
            );
            const macWitness = W.buildSb({
              exe,
              args: [dir],
              st: stage,
              rt,
              env,
              platform: "darwin",
              sandboxBin: "/usr/bin/sandbox-exec",
            });
            const macWithDriver = W.buildSb({
              exe,
              args: [dir],
              st: stage,
              rt,
              env,
              driver: lakeExe,
              platform: "darwin",
              sandboxBin: "/usr/bin/sandbox-exec",
            });
            const macProfile = macWitness?.call[1][1] ?? "";
            const macDriverProfile = macWithDriver?.call[1][1] ?? "";
            assert.include(
              macProfile,
              `(allow process-exec (literal "${cmd}"))`
            );
            assert.include(
              macDriverProfile,
              `(allow process-exec (literal "${cmd}") (literal "${lakeExe.path}"))`
            );
            assert.include(
              macProfile,
              '(deny file-read* (regex #"/[.]git(/|$)"))'
            );
            assert.include(
              mac.args[1] ?? "",
              `(allow process-exec ${W.macExecutables([cmd])})`
            );
            if (process.platform !== "linux") return;
            yield* Effect.fromResult(
              V.resolveExecutableIdentity({ command: cmd })
            );
            const pinned = V.buildSandboxInvocation({
              ...spec,
              platform: "linux",
              sandboxBin: "/usr/bin/bwrap",
            });
            const env0 = { ...env, UNLISTED: "absent" };
            const sb = W.buildSb({
              exe,
              args: [dir],
              st: stage,
              rt,
              env: env0,
            });
            assert.deepStrictEqual(sb?.env, pinned.env);
            const expected = {
              ...env,
              HOME: stage,
              TMPDIR: stage,
            };
            const keys = [
              "ELAN_HOME",
              "ELAN_TOOLCHAIN",
              "HOME",
              "LEAN_PATH",
              "LEAN_SYSROOT",
              "PATH",
              "TMPDIR",
            ] as const;
            const args = ["--clearenv"];
            for (const key of keys) args.push("--setenv", key, expected[key]);
            assert.deepStrictEqual(sb?.call[1].slice(0, args.length), args);
            const s = yield* CPS.ChildProcessSpawner;
            const verifier = yield* V.execRaw({
              s,
              c0: pinned.command,
              a0: pinned.args,
              o: { env: pinned.env },
            });
            const witness = yield* W.runSb({
              ctx: [rt, cmd, undefined, 20000, LAKE],
              ca: [cmd, [dir]],
              wD: stage,
              env0,
              phase: "probe",
            });
            assert.include(verifier.out, file ? "metadata" : "directory");
            assert.include(verifier.out, "started");
            assert.include(witness, "started");
            assert.notInclude(witness, "metadata");
            assert.notInclude(witness, "directory");
            assert.notInclude(witness, "UNLISTED");
            for (const [key, value] of Rec.toEntries(expected)) {
              assert.include(witness, `${key}=${value}\n`);
              if (key !== "TMPDIR")
                assert.include(verifier.out, `${key}=${value}\n`);
            }
          }).pipe(Effect.provide(NodeServices.layer))
        ),
    });
    assert.strictEqual(result.runs, 4);
  });

export const testHidesUnlistableLakeDirs = () =>
  Effect.gen(function* () {
    const result = yield* exhaustive({
      axes: {
        mode: [0o000, 0o111, 0o755],
        needed: [false, true],
        metadata: [".git", ".git/config"],
      },
      prop: ({ mode, needed, metadata }) =>
        withHome((root) =>
          Effect.gen(function* () {
            if (process.platform !== "linux") return;
            const ready = yield* setup(root);
            const lake = path.join(ready.stage, ".lake");
            const dir = path.join(lake, "dep");
            write(path.join(dir, metadata), "metadata");
            write(path.join(dir, "Dep.olean"), "data");
            write(path.join(lake, "visible"), "other");
            const cmd = path.join(ready.bin, "check");
            write(
              cmd,
              `#!/bin/sh
cd .lake || exit 1
cat visible || exit 2
if [ -s dep/.git/config ] || { [ -f dep/.git ] && [ -s dep/.git ]; }; then
  echo metadata
fi
if [ -f dep/Dep.olean ]; then
  cat dep/Dep.olean
elif [ "$1" = required ]; then
  echo "missing Dep.olean" >&2
  exit 3
fi
`
            );
            yield* Effect.fromResult(resolveStagedExec(cmd));
            fs.chmodSync(dir, mode);
            try {
              const out = yield* Effect.result(
                run(ready, cmd, [needed ? "required" : "optional"])
              );
              if (needed && mode !== 0o755) {
                assert.isTrue(Result.isFailure(out));
                if (Result.isFailure(out))
                  assert.include(out.failure.message, "missing Dep.olean");
              } else {
                assert.isTrue(
                  Result.isSuccess(out),
                  Result.isFailure(out) ? out.failure.message : ""
                );
                if (Result.isSuccess(out))
                  assert.strictEqual(
                    Str.trim(out.success),
                    mode === 0o755 ? "otherdata" : "other"
                  );
              }
            } finally {
              fs.chmodSync(dir, 0o755);
            }
          })
        ),
    });
    assert.strictEqual(result.runs, 12);
  });

export const testRefusesUnlistableSearchPaths = () =>
  Effect.gen(function* () {
    const result = yield* exhaustive({
      axes: {
        target: ["entry", "parent", "unrelated"] as const,
        mode: [0o000, 0o111, 0o755] as const,
      },
      prop: ({ target, mode }) =>
        withHome((root) =>
          Effect.gen(function* () {
            if (process.platform !== "linux") return;
            const ready = yield* setup(root);
            const p1 = path.join(ready.stage, "p1");
            const p1Lib = path.join(p1, "lib");
            const p1Private = path.join(p1, "private");
            const p2Lib = path.join(ready.stage, "p2", "lib");
            write(path.join(p1Lib, "Mod.olean"), "first");
            write(path.join(p2Lib, "Mod.olean"), "second");
            write(path.join(p1Private, "secret"), "secret");
            const cmd = path.join(ready.bin, "lookup");
            write(
              cmd,
              `#!/bin/sh
if [ -r "${p1Private}/secret" ]; then echo leaked; fi
OLDIFS=$IFS
IFS=:
for d in $LEAN_PATH; do
  if [ -f "$d/Mod.olean" ]; then
    cat "$d/Mod.olean"
    exit 0
  fi
done
IFS=$OLDIFS
exit 3
`
            );
            yield* Effect.fromResult(resolveStagedExec(cmd));
            const env0 = {
              ...ready.rt.env,
              LEAN_PATH: `${p1Lib}${path.delimiter}${p2Lib}`,
            };
            const locked = {
              entry: p1Lib,
              parent: p1,
              unrelated: p1Private,
            }[target];
            fs.chmodSync(locked, mode);
            try {
              const out = yield* Effect.result(
                W.runSb({
                  ctx: [ready.rt, cmd, undefined, 20_000, LAKE],
                  ca: [cmd, []],
                  wD: ready.stage,
                  env0,
                  phase: "probe",
                })
              );
              if (target !== "unrelated" && mode !== 0o755) {
                assert.isTrue(
                  Result.isFailure(out),
                  `${target} ${mode.toString(8)}`
                );
              } else {
                assert.isTrue(
                  Result.isSuccess(out),
                  Result.isFailure(out) ? out.failure.message : ""
                );
                if (Result.isSuccess(out)) {
                  const text = Str.trim(out.success);
                  assert.include(text, "first");
                  assert.notInclude(text, "second");
                  if (target === "unrelated" && mode !== 0o755)
                    assert.notInclude(text, "leaked");
                }
              }
            } finally {
              fs.chmodSync(locked, 0o755);
            }
          })
        ),
    });
    assert.strictEqual(result.runs, 9);
  });

export const testRefusesGitMetadataAndControlChars = () =>
  Effect.gen(function* () {
    const symlinkVerdict = yield* exhaustive({
      axes: {
        folder: ["", "one/two"] as const,
        target: ["file", "dir", "missing"] as const,
      },
      prop: ({ folder, target }) =>
        withHome((root) =>
          Effect.gen(function* () {
            const { rt, stage, bin } = yield* setup(root);
            const exe = yield* Effect.fromResult(
              resolveStagedExec(path.join(bin, "lean"))
            );
            const dir = path.join(stage, folder);
            fs.mkdirSync(dir, { recursive: true });
            const targetPath = path.join(root, `git-${target}`);
            if (target === "file") write(targetPath, "data");
            else if (target === "dir") fs.mkdirSync(targetPath);
            fs.symlinkSync(targetPath, path.join(dir, ".git"));
            const out = Result.try(() =>
              W.buildSb({
                exe,
                args: [],
                st: stage,
                rt,
                env: rt.env,
                platform: "linux",
                sandboxBin: "/usr/bin/bwrap",
              })
            );
            assert.isTrue(Result.isFailure(out), `${folder} ${target}`);
            if (Result.isFailure(out))
              assert.match(
                String(out.failure),
                /Unsupported Git metadata entry/u
              );
          })
        ),
    });
    assert.strictEqual(symlinkVerdict.runs, 6);
    const envVerdict = yield* exhaustive({
      axes: {
        key: ["LEAN_PATH", "ELAN_TOOLCHAIN"] as const,
        bad: ["\0", "\r", "\n"] as const,
      },
      prop: ({ key, bad }) =>
        withHome((root) =>
          Effect.gen(function* () {
            const { rt, stage, bin } = yield* setup(root);
            const exe = yield* Effect.fromResult(
              resolveStagedExec(path.join(bin, "lean"))
            );
            const out = Result.try(() =>
              W.buildSb({
                exe,
                args: [],
                st: stage,
                rt,
                env: { ...rt.env, [key]: `val${bad}ue` },
                platform: "linux",
                sandboxBin: "/usr/bin/bwrap",
              })
            );
            assert.isTrue(Result.isFailure(out), key);
            if (Result.isFailure(out))
              assert.match(String(out.failure), /Invalid environment value/u);
          })
        ),
    });
    assert.strictEqual(envVerdict.runs, 6);
  });

export const testCompilesHashedDriverSource = () =>
  Effect.gen(function* () {
    const driverSource = readUtf8(
      fileURLToPath(new URL("../driver.lean", import.meta.url))
    );
    const result = yield* exhaustive({
      axes: { jobs: [1, 2] as const },
      prop: ({ jobs }) =>
        withHome((root) =>
          Effect.gen(function* () {
            const ready = yield* setup(root);
            const compiledPath = path.join(root, "compiled-path");
            const compiledSource = path.join(root, "compiled-source");
            write(
              path.join(ready.bin, "lean"),
              `#!/bin/sh
for arg in "$@"; do last="$arg"; done
printf '%s' "$last" > "${compiledPath}"
cat "$last" > "${compiledSource}"
`
            );
            const rt: W.Rt = { ...ready.rt, jobs };
            const driver = yield* W.ensureBin(rt);
            const usedPath = readUtf8(compiledPath);
            const usedSource = readUtf8(compiledSource);
            assert.isTrue(
              Str.startsWith(`${rt.bC}${path.sep}`)(usedPath),
              usedPath
            );
            assert.strictEqual(path.basename(usedPath), "driver.lean");
            assert.strictEqual(usedSource, driverSource);
            const digest = Str.slice(
              0,
              16
            )(
              createHash("sha256")
                .update(`${rt.sr}\0${usedSource}`)
                .digest("hex")
            );
            assert.strictEqual(path.basename(driver), `drv-${digest}`);
          })
        ),
    });
    assert.strictEqual(result.runs, 2);
  });
