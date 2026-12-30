import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schedule from "effect/Schedule";
import * as Sem from "effect/Semaphore";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { resolveStagedExec, stageArgs } from "../staged-exec.ts";
import {
  FAULT_KEYS,
  FAULTS,
  hostOps,
  LEGS,
  ORIGINAL,
  reentrant,
  REFUSALS,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  withRoot,
} from "../staged-harness.fake.ts";
import * as V from "../verifier/sandbox.ts";
import type { LakeInfo } from "./core.ts";
import * as W from "./runtime.ts";

const { write, swapOnceStarted, assertDetached, withLeg } = hostOps;
const UNSANDBOXED = /OS sandbox unavailable|Lean failed/u;

const TOOLCHAIN = "toolchains/leanprover--lean4---v4.36.0";
const probe = (tag: string) => `#!/bin/sh
: > ran
echo x 2>/dev/null > "\${0%/*}/new"
echo ${tag}
`;
const FAKE_LEANC = `#!/bin/sh
cp "\${0%/*}/driver" "$4"
chmod 755 "$4"
`;

const setup = (root: string) =>
  Effect.gen(function* () {
    const elan = path.join(root, "elan");
    const bin = path.join(elan, TOOLCHAIN, "bin");
    write(path.join(bin, "lean"), probe(ORIGINAL));
    write(path.join(bin, "lake"), probe(ORIGINAL));
    write(path.join(bin, "leanc"), FAKE_LEANC);
    write(path.join(bin, "driver"), probe(ORIGINAL));
    const env = W.mkEnv({ src: { ELAN_HOME: elan, TMPDIR: root } });
    const rt: W.Rt = {
      ...env,
      sem: yield* Sem.make(2),
      jobs: 1,
      mem: { kind: "watchdog", maxMiB: 1024 },
    };
    const stage = path.join(rt.rC, "stage");
    fs.mkdirSync(stage);
    return { bin, rt, stage };
  });
type Setup = Effect.Success<ReturnType<typeof setup>>;

const withHome = <A, E, R>(use: (root: string) => Effect.Effect<A, E, R>) =>
  withRoot((root) =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        const previous = process.env["HOME"];
        process.env["HOME"] = path.join(root, "home");
        return previous;
      }),
      () => use(root),
      (previous) =>
        Effect.sync(() => {
          if (previous === undefined) delete process.env["HOME"];
          else process.env["HOME"] = previous;
        })
    )
  );

const LAKE: LakeInfo = { deps: [], extra: [], opts: [], query: false };
const run = (
  { rt, stage }: Setup,
  cmd: string,
  args: ReadonlyArray<string> = []
) =>
  W.runSb({
    ctx: [rt, cmd, undefined, 20_000, LAKE],
    ca: [cmd, args],
    wD: stage,
    env0: rt.env,
    phase: "probe",
  });

it.live(
  "refuses swapped lean, lake, and driver executables before the sandbox starts",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: FAULT_KEYS,
          tool: ["lean", "lake", "driver"] as const,
          leg: LEGS,
        },
        prop: ({ fault, tool, leg }) =>
          withHome((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
                const ready = yield* setup(root);
                const driver = yield* W.ensureBin(ready.rt);
                const command = tool === "driver" ? driver : ready.rt.q(tool);
                const ran = path.join(ready.stage, "ran");
                const label = `${tool} ${fault}`;
                fs.rmSync(path.join(path.dirname(command), "new"), {
                  force: true,
                });
                const { apply, code } = FAULTS[fault];
                apply(command);
                const out = yield* Effect.result(
                  code === "missing"
                    ? run(ready, command)
                    : Effect.andThen(W.ensureBin(ready.rt), run(ready, command))
                );
                if (leg === "staged" || code !== undefined)
                  assert.strictEqual(
                    fs.existsSync(ran),
                    code === undefined,
                    label
                  );
                if (code === undefined) {
                  if (Result.isSuccess(out))
                    assert.strictEqual(Str.trim(out.success), ORIGINAL);
                  else {
                    assert.notStrictEqual(leg, "staged", out.failure.message);
                    assert.match(out.failure.message, UNSANDBOXED, label);
                  }
                  assert.isFalse(
                    fs.existsSync(path.join(path.dirname(command), "new"))
                  );
                } else {
                  assert.isTrue(Result.isFailure(out), label);
                  if (Result.isFailure(out))
                    assert.match(out.failure.message, REFUSALS[code], label);
                }
              })
            )
          ),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length * 3 * LEGS.length);
    }),
  120_000
);

it.live(
  "keeps the verified driver mounted when the host copy is swapped mid-run",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          swap: SWAP_KEYS,
          tool: ["lean", "driver"] as const,
          leg: LEGS,
        },
        prop: ({ swap, tool, leg }) =>
          withHome((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
                const elan = path.join(root, "elan", TOOLCHAIN, "bin");
                const ready = yield* setup(root);
                write(path.join(elan, "driver"), reentrant(ORIGINAL));
                write(path.join(elan, "lean"), reentrant(ORIGINAL));
                write(path.join(elan, "leanc"), FAKE_LEANC);
                const env = W.mkEnv({
                  src: { ELAN_HOME: path.join(root, "elan"), TMPDIR: root },
                });
                const driver = yield* W.ensureBin({
                  ...ready.rt,
                  ...env,
                  q: (n) => (n === "lean" ? "/usr/bin/true" : env.q(n)),
                });
                const command = tool === "driver" ? driver : env.q("lean");
                const tamper = () =>
                  SWAPS[swap](command, `#!/bin/sh\necho ${TAMPERED}\n`);
                if (leg !== "staged") {
                  tamper();
                  const refused = yield* Effect.result(run(ready, command));
                  assert.isTrue(Result.isFailure(refused));
                  if (Result.isFailure(refused))
                    assert.match(refused.failure.message, REFUSALS.changed);
                  return;
                }
                const swapping = yield* Effect.forkChild(
                  swapOnceStarted(ready.stage, tamper)
                );
                const out = yield* run(ready, command, [ready.stage]);
                yield* Fiber.join(swapping);
                assert.strictEqual(Str.trim(out), ORIGINAL, `${swap} ${tool}`);
              })
            )
          ),
      });
      assert.strictEqual(verdict.runs, SWAP_KEYS.length * 2 * LEGS.length);
    }),
  120_000
);

it.live(
  "propagates a lake identity refusal, tolerates a lake failure, and refuses staged commands",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          lake: ["swapped", "failing", "exposed"] as const,
          leg: LEGS,
        },
        prop: ({ lake, leg }) =>
          withHome((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
                const { bin, rt, stage } = yield* setup(root);
                const dep = path.join(root, "dep");
                const project = path.join(root, "project");
                fs.mkdirSync(dep);
                fs.mkdirSync(project);
                const tool = path.join(bin, "lake");
                write(tool, "#!/bin/sh\nexit 3\n");
                const env = W.mkEnv({
                  src: { ELAN_HOME: path.join(root, "elan"), TMPDIR: root },
                });
                if (lake === "swapped") write(tool, "#!/bin/sh\nexit 4\n");
                const exposed = path.join(stage, "tool");
                if (lake === "exposed") {
                  write(exposed, probe(ORIGINAL));
                  const out = yield* Effect.result(
                    run({ bin, rt, stage }, exposed)
                  );
                  assert.isTrue(Result.isFailure(out));
                  if (Result.isFailure(out))
                    assert.match(
                      out.failure.message,
                      /no verified private identity/u
                    );
                  yield* Effect.fromResult(resolveStagedExec(exposed));
                }
                const deps =
                  lake === "exposed"
                    ? Effect.asVoid(run({ bin, rt, stage }, exposed))
                    : W.resolveDeps({
                        ctx: [
                          { ...rt, ...env },
                          "/usr/bin/true",
                          project,
                          20_000,
                          { ...LAKE, extra: [dep], query: true },
                        ],
                        lD: stage,
                      }).pipe(
                        Effect.map((found) =>
                          assert.deepStrictEqual(found, [dep])
                        )
                      );
                const out = yield* Effect.result(deps);
                if (lake === "failing") {
                  assert.isTrue(Result.isSuccess(out));
                  return;
                }
                assert.isTrue(Result.isFailure(out), lake);
                if (Result.isFailure(out))
                  assert.match(
                    out.failure.message,
                    lake === "swapped"
                      ? REFUSALS.changed
                      : /inside the writable stage/u
                  );
              })
            )
          ),
      });
      assert.strictEqual(verdict.runs, 3 * LEGS.length);
    }),
  60_000
);

it.live(
  "splits only the readable root that holds the executable on every host",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { holder: [0, 1, 2] as const, fd: [3] as const },
        prop: ({ holder, fd }) =>
          withRoot((root) =>
            Effect.sync(() => {
              const roots = Arr.map(["a", "b", "c"], (n) => path.join(root, n));
              for (const dir of roots) write(path.join(dir, "bin/tool"), "x");
              const target = path.join(roots[holder] ?? "", "bin/tool");
              const args = W.bindReadable({ roots, command: target });
              const whole = Arr.filter(roots, (_, n) => n !== holder);
              assert.deepStrictEqual(
                [...args],
                Arr.flatMap(whole, (dir) => ["--ro-bind", dir, dir])
              );
              assertDetached([...args, ...stageArgs({ fd, target })], {
                target,
                fd,
              });
            })
          ),
      });
      assert.strictEqual(verdict.runs, 3);
    }),
  60_000
);

const CACHE_CHURN = `const fs = require("node:fs");
const base = process.argv[1];
const isDir = process.argv[2] === "build";
const counter = process.argv[3];
const targets = Array.from({ length: 4 }, (_, n) =>
  base + (isDir ? "/b-churn-" + n : "/drv-churn-" + n + ".lock")
);
for (;;) {
  for (const t of targets) {
    if (isDir) fs.mkdirSync(t);
    else fs.writeFileSync(t, "");
  }
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 1);
  for (const t of targets) fs.rmSync(t, { recursive: true, force: true });
  fs.appendFileSync(counter, "\\n");
}`;

const churnCycles = (counter: string) =>
  fs.existsSync(counter) ? fs.statSync(counter).size : 0;

const startCacheChurn = (
  base: string,
  kind: "lock" | "build",
  counter: string
) =>
  Effect.gen(function* () {
    yield* ChildProcess.make(
      process.execPath,
      ["-e", CACHE_CHURN, base, kind, counter],
      {
        stdin: "ignore",
        stdout: "ignore",
        stderr: "ignore",
        forceKillAfter: "150 millis",
      }
    );
    return yield* Effect.sync(() => churnCycles(counter)).pipe(
      Effect.repeat({
        until: (count) => count >= 1,
        schedule: Schedule.spaced(5),
      })
    );
  });

it.live(
  "omits driver cache siblings from Linux bwrap mounts under concurrent build churn",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { kind: ["lock", "build"] as const, leg: LEGS },
        prop: ({ kind, leg }) =>
          withHome((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
                const ready = yield* setup(root);
                write(
                  path.join(ready.bin, "driver"),
                  '#!/bin/sh\nif [ -e "${0%/*}/sibling" ]; then echo leaked; else echo hidden; fi\n'
                );
                const driver = yield* W.ensureBin(ready.rt);
                write(path.join(ready.rt.bC, "sibling"), "x", 0o644);
                const counter = path.join(root, "churn-cycles");
                const before = yield* startCacheChurn(
                  ready.rt.bC,
                  kind,
                  counter
                );
                assert.isAtLeast(before, 1, `${kind} ${leg}`);
                const macSandbox =
                  leg === "direct" && fs.existsSync("/usr/bin/sandbox-exec");
                if (leg === "staged" || macSandbox) {
                  const expected = leg === "staged" ? "hidden" : "leaked";
                  for (const _ of Arr.range(1, 8)) {
                    const out = yield* run(ready, driver);
                    assert.strictEqual(
                      Str.trim(out),
                      expected,
                      `${kind} ${leg}`
                    );
                  }
                  const after = yield* Effect.sync(() =>
                    churnCycles(counter)
                  ).pipe(
                    Effect.repeat({
                      until: (count) => count > before,
                      schedule: Schedule.spaced(5),
                    })
                  );
                  assert.isAbove(after, before, `${kind} ${leg}`);
                  return;
                }
                const out = yield* Effect.result(run(ready, driver));
                assert.isTrue(Result.isFailure(out), `${kind} ${leg}`);
                if (Result.isFailure(out))
                  assert.match(
                    out.failure.message,
                    UNSANDBOXED,
                    `${kind} ${leg}`
                  );
              }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
            )
          ),
      });
      assert.strictEqual(verdict.runs, 2 * LEGS.length);
    }),
  60_000
);

it.live(
  "runs the verified driver through lake resolveDeps without exposing driver cache siblings",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { state: ["intact", "swapped"] as const, leg: LEGS },
        prop: ({ state, leg }) =>
          withHome((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
                const ready = yield* setup(root);
                const project = path.join(root, "project");
                const projectOut = path.join(project, ".lake/build/lib/lean");
                const pkgA = path.join(root, "pkgA");
                const pkgAOut = path.join(pkgA, ".lake/build/lib/lean");
                const queriedDir = path.join(pkgA, "queried");
                const leakedDir = path.join(pkgA, "leaked");
                const sysLib = path.join(ready.rt.sr, "lib/lean");
                for (const dir of [
                  projectOut,
                  pkgAOut,
                  queriedDir,
                  leakedDir,
                  sysLib,
                ])
                  fs.mkdirSync(dir, { recursive: true });
                write(
                  path.join(ready.bin, "lake"),
                  '#!/bin/sh\nshift\nshift\nexec "$@"\n'
                );
                write(
                  path.join(ready.bin, "driver"),
                  `#!/bin/sh
if [ "$1" = lp ]; then
  if [ -e "\${0%/*}/sibling" ]; then
    echo "PSW_LP:$2:${leakedDir}:${projectOut}:${sysLib}"
  else
    echo "PSW_LP:$2:${queriedDir}:${projectOut}:${sysLib}"
  fi
  exit 0
fi
exit 1
`
                );
                const env = W.mkEnv({
                  src: { ELAN_HOME: path.join(root, "elan"), TMPDIR: root },
                });
                const rt: W.Rt = { ...ready.rt, ...env };
                const driver = yield* W.ensureBin(rt);
                write(path.join(rt.bC, "sibling"), "x", 0o644);
                if (state === "swapped")
                  write(driver, "#!/bin/sh\necho tampered\n");
                const li: LakeInfo = {
                  deps: [pkgAOut],
                  extra: [],
                  opts: [],
                  query: true,
                  own: {
                    root: project,
                    out: projectOut,
                    lake: path.join(project, ".lake"),
                    pkgDir: path.join(project, ".lake", "packages"),
                    pkgs: [{ root: pkgA, out: pkgAOut }],
                  },
                };
                const query = W.resolveDeps({
                  ctx: [rt, driver, project, 20_000, li],
                  lD: ready.stage,
                });
                if (state === "swapped") {
                  const refused = yield* Effect.result(query);
                  assert.isTrue(Result.isFailure(refused), `${state} ${leg}`);
                  if (Result.isFailure(refused))
                    assert.match(
                      refused.failure.message,
                      REFUSALS.changed,
                      `${state} ${leg}`
                    );
                  return;
                }
                const macSandbox =
                  leg === "direct" && fs.existsSync("/usr/bin/sandbox-exec");
                if (leg === "staged") {
                  const counter = path.join(root, "lake-churn-cycles");
                  const before = yield* startCacheChurn(
                    rt.bC,
                    "build",
                    counter
                  );
                  assert.isAtLeast(before, 1, `${state} ${leg}`);
                  for (const _ of Arr.range(1, 4)) {
                    const found = yield* query;
                    assert.deepStrictEqual(
                      found,
                      [queriedDir],
                      `${state} ${leg}`
                    );
                  }
                  const after = yield* Effect.sync(() =>
                    churnCycles(counter)
                  ).pipe(
                    Effect.repeat({
                      until: (count) => count > before,
                      schedule: Schedule.spaced(5),
                    })
                  );
                  assert.isAbove(after, before, `${state} ${leg}`);
                  return;
                }
                const found = yield* query;
                assert.deepStrictEqual(
                  found,
                  [macSandbox ? leakedDir : pkgAOut],
                  `${state} ${leg}`
                );
              }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
            )
          ),
      });
      assert.strictEqual(verdict.runs, 2 * LEGS.length);
    }),
  60_000
);

const report = `#!/bin/sh
/usr/bin/env | /usr/bin/sort
if /usr/bin/true; then echo started; fi
if [ -r "$1/.git/config" ] || [ -s "$1/.git" ] && [ -f "$1/.git" ]; then echo metadata; fi
if [ -f "$1/.git/config" ]; then echo directory; fi
`;

it.live(
  "compares witness environment, process and workspace visibility with verifier staging",
  () =>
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
    }),
  60000
);

it.live(
  "keeps checked query driver bytes through Lake startup",
  () =>
    Effect.gen(function* () {
      const result = yield* exhaustive({
        axes: { swap: SWAP_KEYS },
        prop: ({ swap }) =>
          withHome((root) =>
            Effect.gen(function* () {
              if (process.platform !== "linux") return;
              const { rt, stage, bin } = yield* setup(root);
              const project = path.join(root, "project");
              const dep = path.join(root, "dep");
              fs.mkdirSync(project);
              fs.mkdirSync(dep);
              const marker = path.join(stage, "started");
              write(
                path.join(bin, "lake"),
                `#!/bin/sh
: > "${marker}"
while [ ! -e "${stage}/swapped" ]; do sleep 0.02; done
shift 2
exec "$@"
`
              );
              write(
                path.join(bin, "driver"),
                `#!/bin/sh
echo "PSW_LP:$2:${dep}:${project}"
`
              );
              yield* Effect.fromResult(resolveStagedExec(rt.q("lake")));
              const driver = yield* W.ensureBin(rt);
              const swapping = yield* Effect.forkChild(
                swapOnceStarted(stage, () =>
                  SWAPS[swap](driver, "#!/bin/sh\nexit 1\n")
                )
              );
              const found = yield* W.resolveDeps({
                ctx: [
                  rt,
                  driver,
                  project,
                  20000,
                  {
                    ...LAKE,
                    query: true,
                    own: {
                      root: project,
                      out: project,
                      lake: path.join(project, ".lake"),
                      pkgDir: path.join(project, ".lake/packages"),
                      pkgs: [{ root: dep, out: dep }],
                    },
                  },
                ],
                lD: stage,
              });
              assert.deepStrictEqual(found, [dep], swap);
              yield* Fiber.join(swapping);
            })
          ),
      });
      assert.strictEqual(result.runs, SWAP_KEYS.length);
    }),
  60000
);

it.live(
  "hides unlistable Lake directories and reports missing required inputs",
  () =>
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
    }),
  60000
);

it.live(
  "removes scoped query copies after success or partial writes and preserves existing files",
  () =>
    Effect.gen(function* () {
      const result = yield* exhaustive({
        axes: { partial: [true, false], exists: [true, false] },
        prop: ({ partial, exists }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const file = path.join(root, "query");
              if (exists) write(file, "original");
              const bytes = Buffer.from("driver");
              const out = yield* Effect.result(
                Effect.scoped(
                  Effect.gen(function* () {
                    const copy = yield* W.queryCopy({
                      path: file,
                      bytes,
                      write: (fd, data) => {
                        if (partial) {
                          fs.writeSync(fd, data, 0, 1);
                          throw new Error("incomplete write");
                        }
                        fs.writeFileSync(fd, data);
                      },
                    });
                    assert.strictEqual(fs.readFileSync(copy, "utf8"), "driver");
                    assert.strictEqual(fs.statSync(copy).mode & 0o777, 0o500);
                  })
                )
              );
              assert.strictEqual(Result.isFailure(out), partial || exists);
              assert.strictEqual(fs.existsSync(file), exists);
              if (exists)
                assert.strictEqual(fs.readFileSync(file, "utf8"), "original");
            })
          ),
      });
      assert.strictEqual(result.runs, 4);
    })
);

it.live(
  "refuses unlistable module search paths and parents while hiding unrelated directories",
  () =>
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
              const locked =
                target === "entry"
                  ? p1Lib
                  : target === "parent"
                    ? p1
                    : p1Private;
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
    }),
  60_000
);

it.live(
  "refuses unsupported Git metadata entries and control characters in sandbox environment",
  () =>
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
    }),
  60_000
);

it.live(
  "compiles the hashed driver source from a private staging copy",
  () =>
    Effect.gen(function* () {
      const driverSource = fs.readFileSync(
        fileURLToPath(new URL("./driver.lean", import.meta.url)),
        "utf8"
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
              const usedPath = fs.readFileSync(compiledPath, "utf8");
              const usedSource = fs.readFileSync(compiledSource, "utf8");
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
    }),
  60_000
);
