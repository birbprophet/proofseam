import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { resolveStagedExec, stageArgs } from "../../staged-exec.ts";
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
} from "../../staged-harness.fake.ts";
import * as W from "../runtime.ts";
import {
  FAKE_LEANC,
  LAKE,
  stagingOps,
  TOOLCHAIN,
  UNSANDBOXED,
} from "./support.fake.ts";

const { assertDetached, swapOnceStarted, withLeg, write } = hostOps;
const { probe, run, setup, withHome } = stagingOps;

export const testRefusesSwappedBeforeSandbox = () =>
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
  });

export const testKeepsVerifiedDriverMounted = () =>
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
  });

export const testLakeIdentityAndFailure = () =>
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
  });

export const testSplitsReadableRoot = () =>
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
  });
