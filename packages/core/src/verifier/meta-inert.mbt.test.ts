import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { reusingCompile } from "./lean-services.fake.ts";
import { replaceOnce, resolveDepPolicy } from "./olean-deps.ts";
import { LEAN, TIMEOUT, withFixture } from "./olean-harness.fake.ts";

const exec = promisify(execFile);
const PROBE = `def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, loaded) ← withImporting <| (importModulesCore (mods.toArray.map fun m => { module := m.toName, importAll := true })).run
  unsafe enableInitializersExecution
  let env ← finalizeAudit (withoutLibraryCode loaded) mods (loadExts := true)
  let ran := match unsafe env.evalConst Nat {} \`Dep.secret (checkMeta := false) with
    | .ok n => s!"ran {n}"
    | .error _ => "inert"
  IO.println ran
def auditMain (args : List String) : IO Unit := do
`;
const DEPS = ["coded", "codedModule"] as const;
const KINDS = ["plain", "meta"] as const;

it.live(
  "leaves the audit environment no compiled code of a meta library to run",
  () =>
    withFixture({
      deps: DEPS,
      run: (root) =>
        Effect.gen(function* () {
          const outputs = new Map<string, string>(
            yield* Effect.forEach(
              KINDS,
              (kind) =>
                Effect.gen(function* () {
                  const dir = path.join(root, kind);
                  fs.mkdirSync(dir);
                  const { drvSrc } = resolveDepPolicy({
                    leanPaths: ["/ext"],
                    leanDeps: [{ root: "Dep", meta: kind === "meta" }],
                  });
                  fs.writeFileSync(
                    path.join(dir, "Probe.lean"),
                    replaceOnce({
                      source: drvSrc,
                      find: "def main (args : List String) : IO Unit := do\n",
                      replace: PROBE,
                    })
                  );
                  const sysroot = path.dirname(path.dirname(LEAN));
                  const dirEnv = {
                    PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
                    LEAN_PATH: dir,
                    LEAN_SYSROOT: sysroot,
                  };
                  const run = (
                    command: string,
                    args: ReadonlyArray<string>,
                    leanPath = dir
                  ) =>
                    Effect.tryPromise({
                      try: () =>
                        exec(command, [...args], {
                          cwd: dir,
                          env: {
                            ...dirEnv,
                            LEAN_PATH: leanPath,
                          },
                        }),
                      catch: (e) =>
                        typeof e === "object" && e !== null && "stderr" in e
                          ? Str.trim(String(e.stderr))
                          : String(e),
                    });
                  const compile = (
                    command: string,
                    args: ReadonlyArray<string>
                  ) =>
                    reusingCompile({
                      command,
                      args,
                      cwd: dir,
                      env: dirEnv,
                      extendEnv: false,
                      run: run(command, args),
                    });
                  const inDir = (name: string) => path.join(dir, name);
                  yield* compile(LEAN, [
                    "-c",
                    inDir("probe.c"),
                    inDir("Probe.lean"),
                  ]);
                  yield* compile(path.join(path.dirname(LEAN), "leanc"), [
                    "-O0",
                    inDir("probe.c"),
                    "-o",
                    inDir("probe"),
                    "-lleanshared",
                    `-Wl,-rpath,${path.join(sysroot, "lib/lean")}`,
                  ]);
                  return yield* Effect.forEach(
                    DEPS,
                    (dep) =>
                      Effect.map(
                        run(
                          path.join(dir, "probe"),
                          ["Dep"],
                          path.join(root, "deps", dep)
                        ),
                        ({ stdout }) =>
                          [`${kind} ${dep}`, Str.trim(stdout)] as const
                      ),
                    { concurrency: 2 }
                  );
                }),
              { concurrency: 2 }
            ).pipe(Effect.map(Arr.flatten))
          );
          const verdict = yield* exhaustive({
            axes: { kind: KINDS, dep: DEPS },
            prop: ({ kind, dep }) =>
              Effect.sync(() => {
                const label = `${kind} ${dep}`;
                assert.strictEqual(
                  outputs.get(label),
                  kind === "meta" ? "inert" : "ran 41",
                  label
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
