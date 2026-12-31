import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schedule from "effect/Schedule";
import * as Schema from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Semaphore from "effect/Semaphore";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { DRIVER_CACHES, execRaw, makeGetDrv, resolveSb } from "./sandbox.ts";

const EMULATOR = `#!/bin/sh
staged=""
target=""
while [ "$1" != "--" ]; do
  if [ "$1" = "--ro-bind-data" ]; then
    staged="$0.staged.$$"
    target="$3"
    cat <&"$2" > "$staged" || exit 97
    chmod 555 "$staged"
  fi
  shift
done
shift
if [ -n "$staged" ] && [ "$1" = "$target" ]; then
  shift
  exec "$staged" "$@"
fi
exec "$@"
`;
const UNSUPPORTED = `#!/bin/sh
for arg in "$@"; do
  if [ "$arg" = "--ro-bind-data" ]; then exit 1; fi
done
exit 0
`;
const FAKE_LEAN = `#!/bin/sh
while [ "$1" != "-c" ]; do shift; done
: > "$2"
`;
const FAKE_LEANC = `#!/bin/sh
printf '#!/bin/sh\\necho DRIVER\\n' > "$4"
chmod 755 "$4"
`;
const BWRAP = "/usr/bin/bwrap";

const body = (tag: string) => `#!/bin/sh\necho ${tag}\n`;
const ORIGINAL = body("ORIGINAL");
const TAMPERED = body("TAMPERED");

const write = (file: string, text: string, mode = 0o755) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
  fs.chmodSync(file, mode);
};
const renameOver = (file: string, text: string) => {
  write(`${file}.next`, text);
  fs.renameSync(`${file}.next`, file);
};
const linkOver = (file: string, text: string) => {
  write(`${file}.target`, text);
  fs.rmSync(file);
  fs.symlinkSync(`${file}.target`, file);
};

const withRoot = <A, E, R>(f: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "exec-toctou-"))
          )
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      ),
      f
    )
  );

const layout = (root: string) => {
  const emulator = path.join(root, "sandbox", "emulator");
  const tool = path.join(root, "tools", "tool");
  const stageDir = path.join(root, "stage");
  write(emulator, EMULATOR);
  write(tool, ORIGINAL);
  fs.mkdirSync(stageDir);
  return { emulator, tool, stageDir };
};

const invoke = (i: {
  readonly root: string;
  readonly sandboxBin: string;
  readonly command: string;
  readonly platform?: "linux" | "darwin";
}) =>
  V.buildSandboxInvocation({
    platform: i.platform ?? "linux",
    sandboxBin: i.sandboxBin,
    stageDir: path.join(i.root, "stage"),
    tmpDir: path.join(i.root, "stage"),
    elanHome: path.join(i.root, "absent-elan"),
    command: i.command,
    args: [],
  });

const launch = (
  inv: ReturnType<typeof V.buildSandboxInvocation>,
  beforeSpawn: () => void = () => {}
) =>
  Effect.gen(function* () {
    const real = yield* CPS.ChildProcessSpawner;
    let spawns = 0;
    const s = CPS.make((command) =>
      Effect.suspend(() => {
        spawns += 1;
        beforeSpawn();
        return real.spawn(command);
      })
    );
    const result = yield* Effect.result(
      execRaw({ s, c0: inv.command, a0: inv.args, o: { env: inv.env } })
    );
    return { result, spawns };
  });
type Launched = Effect.Success<ReturnType<typeof launch>>;

const assertRan = (
  { result, spawns }: Launched,
  tag: string,
  label: string
) => {
  assert.isTrue(Result.isSuccess(result), `${label} ${JSON.stringify(result)}`);
  if (Result.isFailure(result)) return;
  assert.strictEqual(Str.trim(result.success.out), tag, label);
  assert.deepStrictEqual(
    result.success.status,
    { _tag: "Exited", code: CPS.ExitCode(0) },
    label
  );
  assert.strictEqual(spawns, 1, label);
};
const assertRefused = (
  { result, spawns }: Launched,
  message: RegExp,
  label: string
) => {
  assert.isTrue(Result.isFailure(result), label);
  if (Result.isSuccess(result)) return;
  assert.isTrue(Schema.is(V.VerifierError)(result.failure), label);
  assert.match(result.failure.message, message, label);
  assert.strictEqual(spawns, 0, label);
};

const probeBwrap = Effect.gen(function* () {
  if (process.platform !== "linux")
    return {
      usable: false,
      reason: `platform is ${process.platform}, live bwrap requires linux`,
    };
  const res = yield* Effect.result(
    resolveSb({
      s: yield* CPS.ChildProcessSpawner,
      c: { projectDir: "/", workspaceDir: "/", sandboxCommand: BWRAP },
    })
  );
  if (Result.isSuccess(res) && res.success[0])
    return { usable: true, reason: "" };
  return {
    usable: false,
    reason: Result.isFailure(res)
      ? res.failure.message
      : "sandbox preflight returned disabled",
  };
});
const engines = Effect.map(probeBwrap, (probe) =>
  probe.usable ? (["emulator", "bwrap"] as const) : (["emulator"] as const)
);

const FAULTS = {
  intact: { apply: () => {}, refusal: undefined },
  "identical-replacement": {
    apply: (f: string) => renameOver(f, ORIGINAL),
    refusal: undefined,
  },
  "rename-swap": {
    apply: (f: string) => renameOver(f, TAMPERED),
    refusal: /changed after verification/,
  },
  "in-place-same-size": {
    apply: (f: string) => fs.writeFileSync(f, TAMPERED),
    refusal: /changed after verification/,
  },
  truncated: {
    apply: (f: string) => fs.truncateSync(f, 10),
    refusal: /changed after verification/,
  },
  appended: {
    apply: (f: string) => fs.appendFileSync(f, "echo EXTRA\n"),
    refusal: /changed after verification/,
  },
  "symlink-to-identical": {
    apply: (f: string) => linkOver(f, ORIGINAL),
    refusal: /ELOOP|symbolic link/i,
  },
  directory: {
    apply: (f: string) => {
      fs.rmSync(f);
      fs.mkdirSync(f);
    },
    refusal: /not an executable file/,
  },
  "non-executable": {
    apply: (f: string) => fs.chmodSync(f, 0o644),
    refusal: /not an executable file/,
  },
  unreadable: {
    apply: (f: string) => fs.chmodSync(f, 0o000),
    refusal: /EACCES|permission denied|not an executable file/i,
  },
  missing: { apply: (f: string) => fs.rmSync(f), refusal: /ENOENT|no such/i },
  "inside-shared-stage": {
    apply: () => {},
    refusal: /no verified private identity/,
  },
  unverified: { apply: () => {}, refusal: /no verified private identity/ },
} as const;
type Fault = keyof typeof FAULTS;
const FAULT_KEYS: ReadonlyArray<Fault> = [
  "intact",
  "identical-replacement",
  "rename-swap",
  "in-place-same-size",
  "truncated",
  "appended",
  "symlink-to-identical",
  "directory",
  "non-executable",
  "unreadable",
  "missing",
  "inside-shared-stage",
  "unverified",
];

it.live(
  "refuses before spawn every executable that differs from its verified identity",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { engine: yield* engines, fault: FAULT_KEYS },
        prop: ({ engine, fault }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const { emulator, tool: outside, stageDir } = layout(root);
              const label = `${engine} ${fault}`;
              const tool =
                fault === "inside-shared-stage"
                  ? path.join(stageDir, "tool")
                  : outside;
              write(tool, ORIGINAL);
              if (fault !== "unverified")
                assert.isTrue(
                  Result.isSuccess(
                    V.resolveExecutableIdentity({ command: tool })
                  )
                );
              const inv = invoke({
                root,
                sandboxBin: engine === "bwrap" ? BWRAP : emulator,
                command: tool,
              });
              const { apply, refusal } = FAULTS[fault];
              apply(tool);
              const launched = yield* launch(inv);
              if (refusal === undefined) assertRan(launched, "ORIGINAL", label);
              else assertRefused(launched, refusal, label);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const LATE_SWAPS = {
  rename: renameOver,
  "in-place": (file: string, text: string) => fs.writeFileSync(file, text),
  symlink: linkOver,
} as const;

it.live(
  "executes the verified bytes when the host file is swapped after verification",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          engine: yield* engines,
          swap: ["rename", "in-place", "symlink"] as const,
        },
        prop: ({ engine, swap }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const { emulator, tool } = layout(root);
              V.resolveExecutableIdentity({ command: tool });
              const inv = invoke({
                root,
                sandboxBin: engine === "bwrap" ? BWRAP : emulator,
                command: tool,
              });
              const launched = yield* launch(inv, () =>
                LATE_SWAPS[swap](tool, TAMPERED)
              );
              assertRan(launched, "ORIGINAL", `${engine} ${swap}`);
              assert.strictEqual(fs.readFileSync(tool, "utf8"), TAMPERED);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const REENTRANT = `#!/bin/sh
if [ "$1" = again ]; then echo ORIGINAL; exit 0; fi
: > "$1/started"
while [ ! -e "$1/swapped" ]; do sleep 0.02; done
exec "$0" again
`;

it.live(
  "keeps the staged executable mounted when its host path is replaced after sandbox entry",
  () =>
    Effect.gen(function* () {
      const probe = yield* probeBwrap;
      const completedStatic = new Set<string>();
      const completedLive = new Set<string>();
      const expectedPairs = Arr.flatMap(
        ["rename", "in-place", "symlink", "parent"] as const,
        (swap) =>
          Arr.map(
            [false, true] as const,
            (nested) => `${swap} ${String(nested)}`
          )
      );
      const verdict = yield* exhaustive({
        axes: {
          swap: ["rename", "in-place", "symlink", "parent"] as const,
          nested: [false, true] as const,
        },
        prop: ({ swap, nested }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const label = `${swap} ${String(nested)}`;
              const { stageDir } = layout(root);
              const elan = path.join(root, "elan");
              const bin = path.join(elan, nested ? "toolchains/x/bin" : "bin");
              const tool = path.join(bin, "tool");
              const link = path.join(elan, "link");
              write(tool, REENTRANT);
              write(path.join(elan, "lib", "data"), "data");
              fs.symlinkSync("lib", link);
              V.resolveExecutableIdentity({ command: tool });
              const inv = V.buildSandboxInvocation({
                platform: "linux",
                sandboxBin: BWRAP,
                stageDir,
                writableStage: true,
                driverDir: bin,
                elanHome: elan,
                command: tool,
                args: [stageDir],
              });
              const covering = Arr.filter(
                inv.args,
                (arg, i) =>
                  /^--(?:ro-)?bind(?:-try)?$/u.test(arg) &&
                  Str.startsWith(`${inv.args[i + 2] ?? ""}/`)(tool)
              );
              assert.deepStrictEqual(covering, [], tool);
              assert.include(inv.args, link);
              const separator = inv.args.indexOf("--");
              assert.deepStrictEqual(
                inv.args.slice(separator - 5, separator),
                ["--ro-bind-data", "3", tool, "--remount-ro", "/"],
                tool
              );
              completedStatic.add(label);
              if (probe.usable) {
                yield* Effect.forkScoped(
                  Effect.gen(function* () {
                    yield* Effect.sync(() =>
                      fs.existsSync(path.join(stageDir, "started"))
                    ).pipe(
                      Effect.repeat({
                        until: (started) => started,
                        schedule: Schedule.spaced(5),
                      })
                    );
                    if (swap === "parent") {
                      fs.renameSync(bin, `${bin}.old`);
                      write(tool, TAMPERED);
                    } else LATE_SWAPS[swap](tool, TAMPERED);
                    fs.writeFileSync(path.join(stageDir, "swapped"), "");
                  })
                );
                assertRan(yield* launch(inv), "ORIGINAL", label);
                completedLive.add(label);
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...completedStatic], expectedPairs);
      if (process.platform === "linux") {
        assert.isTrue(
          probe.usable,
          `live bwrap swap checks require usable ${BWRAP}: ${probe.reason}`
        );
        assert.sameMembers([...completedLive], expectedPairs);
      } else {
        assert.isFalse(probe.usable);
        assert.include(probe.reason, process.platform);
        assert.deepStrictEqual([...completedLive], []);
      }
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const VERSIONS = ["A", "B", "C"] as const;
type Version = (typeof VERSIONS)[number];
type Op =
  | { readonly _tag: "write"; readonly version: Version }
  | { readonly _tag: "resolve" }
  | { readonly _tag: "build" }
  | { readonly _tag: "run"; readonly late: Version };

it.live(
  "follows the pinned identity model across interleaved writes, resolutions, and runs",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x70c_70b,
        runs: 24,
        gen: (t): ReadonlyArray<Op> =>
          Arr.makeBy(10, (): Op => {
            const tag =
              t.pick(["write", "resolve", "build", "run", "run"] as const) ??
              "run";
            const version = t.pick(VERSIONS) ?? "A";
            if (tag === "write") return { _tag: tag, version };
            return tag === "run" ? { _tag: tag, late: version } : { _tag: tag };
          }),
        prop: (ops) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const { emulator, tool } = layout(root);
              write(tool, body("A"));
              const build = () =>
                invoke({ root, sandboxBin: emulator, command: tool });
              let host: Version = "A";
              let pin: Version | undefined = undefined;
              let built: Version | undefined = undefined;
              let inv = build();
              for (const op of ops) {
                if (op._tag === "write") {
                  renameOver(tool, body(op.version));
                  host = op.version;
                } else if (op._tag === "resolve") {
                  V.resolveExecutableIdentity({ command: tool });
                  pin = host;
                } else if (op._tag === "build") {
                  inv = build();
                  built = pin;
                } else {
                  const launched = yield* launch(inv, () =>
                    renameOver(tool, body(op.late))
                  );
                  if (built === undefined) {
                    seen.add("unverified");
                    assertRefused(
                      launched,
                      /no verified private identity/,
                      "unverified"
                    );
                  } else if (built === host) {
                    seen.add(op.late === host ? "stable" : "late-swap");
                    assertRan(launched, built, "matched");
                    host = op.late;
                  } else {
                    seen.add("mismatch");
                    assertRefused(
                      launched,
                      /changed after verification/,
                      "mismatch"
                    );
                  }
                }
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers(
        [...seen],
        ["unverified", "stable", "late-swap", "mismatch"]
      );
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live(
  "refuses a cached compiled driver that was swapped after compilation",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          shared: [false, true] as const,
          tamper: [false, true] as const,
        },
        prop: ({ shared, tamper }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const { emulator } = layout(root);
              const lean = path.join(root, "bin", "lean");
              write(lean, FAKE_LEAN);
              write(path.join(root, "bin", "leanc"), FAKE_LEANC);
              fs.mkdirSync(path.join(root, "lib", "lean"), { recursive: true });
              const token = yield* Effect.acquireRelease(
                Effect.sync(() => V.makeLeanDriverCache()),
                (cache) => Effect.sync(() => cache.dispose())
              );
              const getDriver = makeGetDrv({
                sem: yield* Semaphore.make(1),
                scope: yield* Scope.Scope,
                drvSrc: "",
                shared: shared ? DRIVER_CACHES.get(token) : undefined,
              });
              const request = {
                s: yield* CPS.ChildProcessSpawner,
                fs: yield* FS.FileSystem,
                lean,
                env: { PATH: "/usr/bin:/bin", LEAN_SYSROOT: root },
                sandbox: [true, emulator, "linux"] as const,
              };
              const label = `shared=${String(shared)} tamper=${String(tamper)}`;
              const [, driver] = yield* getDriver(request);
              assert.notStrictEqual(driver, "", label);
              const run = (command: string) =>
                launch(invoke({ root, sandboxBin: emulator, command }));
              assertRan(yield* run(driver), "DRIVER", label);
              if (tamper) renameOver(driver, TAMPERED);
              const [, cached] = yield* getDriver(request);
              assert.strictEqual(cached, driver, label);
              const again = yield* run(cached);
              if (tamper)
                assertRefused(again, /changed after verification/, label);
              else assertRan(again, "DRIVER", label);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live(
  "fails closed when staging is unavailable and leaves the darwin invocation unstaged",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          engine: yield* engines,
          mode: ["strict", "auto"] as const,
          supported: [false, true] as const,
        },
        prop: ({ engine, mode, supported }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const { emulator, tool } = layout(root);
              const label = `${engine} ${mode} ${String(supported)}`;
              const legacy = path.join(root, "sandbox", "legacy");
              write(legacy, UNSUPPORTED);
              if (process.platform === "linux") {
                const resolved = yield* Effect.result(
                  resolveSb({
                    s: yield* CPS.ChildProcessSpawner,
                    c: {
                      projectDir: root,
                      workspaceDir: root,
                      sandboxMode: mode,
                      sandboxCommand: supported ? emulator : legacy,
                    },
                  })
                );
                if (supported || mode === "auto") {
                  assert.isTrue(Result.isSuccess(resolved), label);
                  if (Result.isSuccess(resolved))
                    assert.strictEqual(resolved.success[0], supported, label);
                } else {
                  assert.isTrue(Result.isFailure(resolved), label);
                  if (Result.isFailure(resolved))
                    assert.strictEqual(
                      resolved.failure.code,
                      "sandbox-unavailable",
                      label
                    );
                }
              }

              const mac = invoke({
                root,
                sandboxBin: emulator,
                command: tool,
                platform: "darwin",
              });
              assert.notInclude(mac.args, "--ro-bind-data", label);
              assert.deepStrictEqual(Arr.takeRight(mac.args, 2), ["--", tool]);
              assertRan(yield* launch(mac), "ORIGINAL", label);

              V.resolveExecutableIdentity({ command: tool });
              const inv = invoke({
                root,
                sandboxBin: engine === "bwrap" ? BWRAP : emulator,
                command: tool,
              });
              const detached = yield* launch({ ...inv, args: [...inv.args] });
              assert.isTrue(Result.isSuccess(detached.result), label);
              if (Result.isSuccess(detached.result)) {
                const { out, status } = detached.result.success;
                assert.strictEqual(out, "", label);
                assert.notDeepEqual(
                  status,
                  { _tag: "Exited", code: CPS.ExitCode(0) },
                  label
                );
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
