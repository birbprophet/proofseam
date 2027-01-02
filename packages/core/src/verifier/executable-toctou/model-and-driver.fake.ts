import * as fs from "node:fs";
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
import * as Scope from "effect/Scope";
import * as Semaphore from "effect/Semaphore";

import { exhaustive } from "../../exhaustive.fake.ts";
import { DRIVER_CACHES, makeGetDrv, resolveSb } from "../sandbox.ts";
import {
  body,
  BWRAP,
  engines,
  executableToctouOps,
  FAKE_LEAN,
  FAKE_LEANC,
  invoke,
  layout,
  type Op,
  TAMPERED,
  UNSUPPORTED,
  type Version,
  VERSIONS,
  withRoot,
} from "./fixtures.fake.ts";

const { assertRan, assertRefused, launch, renameOver, write } =
  executableToctouOps;

export const registerModelAndDriverTests = () => {
  it.live(
    "follows the pinned identity model across interleaved writes, resolutions, and runs",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        let completedRuns = 0;
        let expectedUnverified = 0;
        let expectedStable = 0;
        let expectedLateSwap = 0;
        let expectedMismatch = 0;
        let completedUnverified = 0;
        let completedStable = 0;
        let completedLateSwap = 0;
        let completedMismatch = 0;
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
              return tag === "run"
                ? { _tag: tag, late: version }
                : { _tag: tag };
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
                      expectedUnverified += 1;
                      assertRefused(
                        launched,
                        /no verified private identity/,
                        "unverified"
                      );
                      completedUnverified += 1;
                      seen.add("unverified");
                    } else if (built === host) {
                      const kind = op.late === host ? "stable" : "late-swap";
                      if (kind === "stable") expectedStable += 1;
                      else expectedLateSwap += 1;
                      assertRan(launched, built, "matched");
                      host = op.late;
                      if (kind === "stable") completedStable += 1;
                      else completedLateSwap += 1;
                      seen.add(kind);
                    } else {
                      expectedMismatch += 1;
                      assertRefused(
                        launched,
                        /changed after verification/,
                        "mismatch"
                      );
                      completedMismatch += 1;
                      seen.add("mismatch");
                    }
                  }
                }
                completedRuns += 1;
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completedRuns, 24);
        assert.isAtLeast(expectedUnverified, 1);
        assert.isAtLeast(expectedStable, 1);
        assert.isAtLeast(expectedLateSwap, 1);
        assert.isAtLeast(expectedMismatch, 1);
        assert.strictEqual(completedUnverified, expectedUnverified);
        assert.strictEqual(completedStable, expectedStable);
        assert.strictEqual(completedLateSwap, expectedLateSwap);
        assert.strictEqual(completedMismatch, expectedMismatch);
        assert.sameMembers(
          [...seen],
          ["unverified", "stable", "late-swap", "mismatch"]
        );
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.live(
    "refuses a cached compiled driver that was swapped after compilation",
    () =>
      Effect.gen(function* () {
        const completedTampered = new Set<string>();
        const completedIntact = new Set<string>();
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
                fs.mkdirSync(path.join(root, "lib", "lean"), {
                  recursive: true,
                });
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
                if (tamper) {
                  assertRefused(again, /changed after verification/, label);
                  completedTampered.add(label);
                } else {
                  assertRan(again, "DRIVER", label);
                  completedIntact.add(label);
                }
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers(
          [...completedTampered],
          ["shared=false tamper=true", "shared=true tamper=true"]
        );
        assert.sameMembers(
          [...completedIntact],
          ["shared=false tamper=false", "shared=true tamper=false"]
        );
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.live(
    "fails closed when staging is unavailable and leaves the darwin invocation unstaged",
    () =>
      Effect.gen(function* () {
        const engineList = yield* engines;
        const modes = ["strict", "auto"] as const;
        const flags = [false, true] as const;
        const completedLinuxAllowed = new Set<string>();
        const completedLinuxRefused = new Set<string>();
        const completedDarwin = new Set<string>();
        const completedDetached = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            engine: engineList,
            mode: modes,
            supported: flags,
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
                    if (Result.isSuccess(resolved)) {
                      assert.strictEqual(resolved.success[0], supported, label);
                      completedLinuxAllowed.add(label);
                    }
                  } else {
                    assert.isTrue(Result.isFailure(resolved), label);
                    if (Result.isFailure(resolved)) {
                      assert.strictEqual(
                        resolved.failure.code,
                        "sandbox-unavailable",
                        label
                      );
                      completedLinuxRefused.add(label);
                    }
                  }
                }

                const mac = invoke({
                  root,
                  sandboxBin: emulator,
                  command: tool,
                  platform: "darwin",
                });
                assert.notInclude(mac.args, "--ro-bind-data", label);
                assert.deepStrictEqual(Arr.takeRight(mac.args, 2), [
                  "--",
                  tool,
                ]);
                assertRan(yield* launch(mac), "ORIGINAL", label);
                completedDarwin.add(label);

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
                  completedDetached.add(label);
                }
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const allLabels = Arr.flatMap(engineList, (engine) =>
          Arr.flatMap(modes, (mode) =>
            Arr.map(
              flags,
              (supported) => `${engine} ${mode} ${String(supported)}`
            )
          )
        );
        assert.sameMembers([...completedDarwin], allLabels);
        assert.sameMembers([...completedDetached], allLabels);
        if (process.platform === "linux") {
          assert.sameMembers(
            [...completedLinuxAllowed],
            Arr.flatMap(engineList, (engine) =>
              Arr.flatMap(modes, (mode) =>
                Arr.map(
                  Arr.filter(
                    flags,
                    (supported) => supported || mode === "auto"
                  ),
                  (supported) => `${engine} ${mode} ${String(supported)}`
                )
              )
            )
          );
          assert.sameMembers(
            [...completedLinuxRefused],
            Arr.map(engineList, (engine) => `${engine} strict false`)
          );
        } else {
          assert.deepStrictEqual([...completedLinuxAllowed], []);
          assert.deepStrictEqual([...completedLinuxRefused], []);
        }
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
