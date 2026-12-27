import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import { ChildProcess } from "effect/process";
import * as Result from "effect/Result";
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
}`;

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
                if (leg !== "staged") return;
                const ready = yield* setup(root);
                write(
                  path.join(ready.bin, "driver"),
                  '#!/bin/sh\nif [ -e "${0%/*}/sibling" ]; then echo leaked; else echo hidden; fi\n'
                );
                const driver = yield* W.ensureBin(ready.rt);
                write(path.join(ready.rt.bC, "sibling"), "x", 0o644);
                yield* ChildProcess.make(
                  process.execPath,
                  ["-e", CACHE_CHURN, ready.rt.bC, kind],
                  {
                    stdin: "ignore",
                    stdout: "ignore",
                    stderr: "ignore",
                    forceKillAfter: "150 millis",
                  }
                );
                for (const _ of Arr.range(1, 8)) {
                  const out = yield* run(ready, driver);
                  assert.strictEqual(Str.trim(out), "hidden", kind);
                }
              }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
            )
          ),
      });
      assert.strictEqual(verdict.runs, 2 * LEGS.length);
    }),
  60_000
);
