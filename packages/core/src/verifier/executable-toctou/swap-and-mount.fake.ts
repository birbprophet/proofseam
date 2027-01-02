import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schedule from "effect/Schedule";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  BWRAP,
  engines,
  executableToctouOps,
  FAULT_KEYS,
  FAULTS,
  invoke,
  LATE_SWAPS,
  layout,
  ORIGINAL,
  probeBwrap,
  REENTRANT,
  TAMPERED,
  withRoot,
} from "./fixtures.fake.ts";

const { assertRan, assertRefused, launch, write } = executableToctouOps;

export const registerSwapAndMountTests = () => {
  it.live(
    "refuses before spawn every executable that differs from its verified identity",
    () =>
      Effect.gen(function* () {
        const engineList = yield* engines;
        const completedAccepted = new Set<string>();
        const completedRefused = new Set<string>();
        const verdict = yield* exhaustive({
          axes: { engine: engineList, fault: FAULT_KEYS },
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
                if (refusal === undefined) {
                  assertRan(launched, "ORIGINAL", label);
                  completedAccepted.add(label);
                } else {
                  assertRefused(launched, refusal, label);
                  completedRefused.add(label);
                }
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers(
          [...completedAccepted],
          Arr.flatMap(engineList, (engine) =>
            Arr.map(
              Arr.filter(
                FAULT_KEYS,
                (fault) => FAULTS[fault].refusal === undefined
              ),
              (fault) => `${engine} ${fault}`
            )
          )
        );
        assert.sameMembers(
          [...completedRefused],
          Arr.flatMap(engineList, (engine) =>
            Arr.map(
              Arr.filter(
                FAULT_KEYS,
                (fault) => FAULTS[fault].refusal !== undefined
              ),
              (fault) => `${engine} ${fault}`
            )
          )
        );
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.live(
    "executes the verified bytes when the host file is swapped after verification",
    () =>
      Effect.gen(function* () {
        const engineList = yield* engines;
        const swaps = ["rename", "in-place", "symlink"] as const;
        const completed = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            engine: engineList,
            swap: swaps,
          },
          prop: ({ engine, swap }) =>
            withRoot((root) =>
              Effect.gen(function* () {
                const label = `${engine} ${swap}`;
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
                assertRan(launched, "ORIGINAL", label);
                assert.deepStrictEqual(
                  fs.readFileSync(tool),
                  Buffer.from(TAMPERED)
                );
                completed.add(label);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers(
          [...completed],
          Arr.flatMap(engineList, (engine) =>
            Arr.map(swaps, (swap) => `${engine} ${swap}`)
          )
        );
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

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
                const bin = path.join(
                  elan,
                  nested ? "toolchains/x/bin" : "bin"
                );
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
    { timeout: 60_000 }
  );
};
