import { Buffer } from "node:buffer";
import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Result from "effect/Result";
import * as Schedule from "effect/Schedule";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { resolveStagedExec } from "../../staged-exec.ts";
import {
  hostOps,
  LEGS,
  REFUSALS,
  SWAP_KEYS,
  SWAPS,
  withRoot,
} from "../../staged-harness.fake.ts";
import type { LakeInfo } from "../core.ts";
import * as W from "../runtime.ts";
import { LAKE, stagingOps, UNSANDBOXED } from "./support.fake.ts";

const { swapOnceStarted, withLeg, write } = hostOps;
const { churnCycles, readUtf8, run, setup, startCacheChurn, withHome } =
  stagingOps;

export const testOmitsDriverCacheSiblings = () =>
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
              const before = yield* startCacheChurn(ready.rt.bC, kind, counter);
              assert.isAtLeast(before, 1, `${kind} ${leg}`);
              const macSandbox =
                leg === "direct" && fs.existsSync("/usr/bin/sandbox-exec");
              if (leg === "staged" || macSandbox) {
                const expected = leg === "staged" ? "hidden" : "leaked";
                for (const _ of Arr.range(1, 8)) {
                  const out = yield* run(ready, driver);
                  assert.strictEqual(Str.trim(out), expected, `${kind} ${leg}`);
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
  });

export const testLakeResolveDepsHidesSiblings = () =>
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
                const before = yield* startCacheChurn(rt.bC, "build", counter);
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
  });

export const testKeepsCheckedQueryDriverBytes = () =>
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
  });

export const testRemovesScopedQueryCopies = () =>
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
                  assert.strictEqual(readUtf8(copy), "driver");
                  assert.strictEqual(fs.statSync(copy).mode & 0o777, 0o500);
                })
              )
            );
            assert.strictEqual(Result.isFailure(out), partial || exists);
            assert.strictEqual(fs.existsSync(file), exists);
            if (exists) assert.strictEqual(readUtf8(file), "original");
          })
        ),
    });
    assert.strictEqual(result.runs, 4);
  });
