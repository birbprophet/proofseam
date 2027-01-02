import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  LEGS,
  ORIGINAL,
  reentrant,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  withRoot,
} from "../../staged-harness.fake.ts";
import {
  ProcExecError,
  relaunchUnstarted,
  runProcAsync,
  runProcSafe,
  stageProc,
  UnstartedError,
} from "../proc.ts";
import {
  deepSibling,
  LOOKUPS,
  lostSibling,
  marker,
  procStagingOps,
  settled,
  swapOnceStarted,
  UNSTARTED,
  withLeg,
  write,
} from "./fixtures.fake.ts";

const { crowd } = procStagingOps;

it.live(
  "separates a failed oversized setup from a command that exits with the same code",
  () =>
    Effect.gen(function* () {
      const setups = ["complete", "broken"] as const;
      const codes = [1, 7] as const;
      const pairs = Arr.flatMap(setups, (setup) =>
        Arr.map(codes, (code) => [setup, code] as const)
      );
      const runs = new Map<
        string,
        {
          readonly out: Result.Result<
            {
              readonly code: number;
              readonly stdout: string;
              readonly stderr: string;
            },
            ProcExecError
          >;
          readonly exists: boolean;
        }
      >();
      yield* withRoot((root) =>
        Effect.gen(function* () {
          crowd(root, 3500);
          const deepDir = path.dirname(deepSibling(root));
          for (const leg of LEGS) {
            const legRuns = yield* withLeg(
              leg,
              Effect.forEach(
                pairs,
                ([setup, code]) =>
                  Effect.gen(function* () {
                    const broken = setup === "broken" && leg === "staged";
                    const tag = `${setup}-${String(code)}-${leg}`;
                    const cwd = path.join(root, `work-${tag}`);
                    fs.mkdirSync(cwd);
                    const cmd = broken
                      ? path.join(deepDir, `tool-${tag}`)
                      : path.join(root, `bin-${tag}`, "tool");
                    write(cmd, `#!/bin/sh\n: > ran\nexit ${String(code)}\n`);
                    const out = yield* Effect.result(
                      runProcAsync({ cmd, args: [], cwd, timeoutMs: 20_000 })
                    );
                    return [
                      `${setup} ${String(code)} ${leg}`,
                      { out, exists: fs.existsSync(path.join(cwd, "ran")) },
                    ] as const;
                  }),
                { concurrency: 4 }
              )
            );
            for (const [key, value] of legRuns) runs.set(key, value);
          }
        })
      );
      const completedRan = new Set<string>();
      const completedRefused = new Set<string>();
      const verdict = yield* exhaustive({
        axes: {
          setup: setups,
          code: codes,
          leg: LEGS,
        },
        prop: ({ setup, code, leg }) =>
          Effect.sync(() => {
            const label = `${setup} ${String(code)} ${leg}`;
            const entry = runs.get(label);
            assert.isDefined(entry, label);
            const broken = setup === "broken" && leg === "staged";
            const ran = !broken && leg !== "refused";
            assert.strictEqual(entry.exists, ran);
            if (ran) {
              assert.deepStrictEqual(
                entry.out,
                Result.succeed({ code, stdout: "", stderr: "" })
              );
              completedRan.add(label);
              return;
            }
            assert(Result.isFailure(entry.out));
            assert.instanceOf(entry.out.failure, ProcExecError);
            assert.match(
              entry.out.failure.message,
              broken
                ? /cannot fill its staged view: .*stopped before.*: bwrap: /u
                : /failed to spawn: .*bwrap/u
            );
            completedRefused.add(label);
          }),
      });
      assert.strictEqual(verdict.runs, 4 * LEGS.length);
      const allLabels = Arr.flatMap(setups, (setup) =>
        Arr.flatMap(codes, (code) =>
          Arr.map(LEGS, (leg) => ({
            label: `${setup} ${String(code)} ${leg}`,
            ran: !(setup === "broken" && leg === "staged") && leg !== "refused",
          }))
        )
      );
      assert.sameMembers(
        [...completedRan],
        Arr.map(
          Arr.filter(allLabels, (c) => c.ran),
          (c) => c.label
        )
      );
      assert.sameMembers(
        [...completedRefused],
        Arr.map(
          Arr.filter(allLabels, (c) => !c.ran),
          (c) => c.label
        )
      );
    }),
  60_000
);

it.live(
  "launches again only a command that bwrap never started",
  () =>
    Effect.gen(function* () {
      const lostCounts = [0, 1, 2, 8, 9, 20] as const;
      const outcomes = ["succeeds", "fails"] as const;
      const completedSucceeded = new Set<string>();
      const completedFailed = new Set<string>();
      const relaunched = yield* exhaustive({
        axes: {
          lost: lostCounts,
          last: outcomes,
        },
        prop: ({ lost, last }) =>
          Effect.gen(function* () {
            const key = `${String(lost)}:${last}`;
            let launches = 0;
            const out = yield* Effect.result(
              relaunchUnstarted(
                Effect.suspend(
                  (): Effect.Effect<number, ProcExecError | UnstartedError> => {
                    launches += 1;
                    if (launches <= lost)
                      return Effect.fail(
                        UnstartedError.make({ message: "vanished" })
                      );
                    return last === "succeeds"
                      ? Effect.succeed(launches)
                      : Effect.fail(ProcExecError.make({ message: "refused" }));
                  }
                )
              )
            );
            assert.strictEqual(launches, Math.min(lost, 8) + 1);
            if (lost <= 8 && last === "succeeds") {
              assert.deepStrictEqual(out, Result.succeed(lost + 1));
              completedSucceeded.add(key);
              return;
            }
            assert(Result.isFailure(out));
            assert.instanceOf(out.failure, ProcExecError);
            assert.strictEqual(
              out.failure.message,
              lost > 8 ? "vanished" : "refused"
            );
            completedFailed.add(key);
          }),
      });
      assert.strictEqual(relaunched.runs, 12);
      const retryCells = Arr.flatMap(lostCounts, (lost) =>
        Arr.map(outcomes, (last) => ({
          key: `${String(lost)}:${last}`,
          ok: lost <= 8 && last === "succeeds",
        }))
      );
      assert.sameMembers(
        [...completedSucceeded],
        Arr.map(
          Arr.filter(retryCells, (c) => c.ok),
          (c) => c.key
        )
      );
      assert.sameMembers(
        [...completedFailed],
        Arr.map(
          Arr.filter(retryCells, (c) => !c.ok),
          (c) => c.key
        )
      );
      const kinds = ["absent", "forged"] as const;
      const completedUnstartedRefused = new Set<string>();
      const completedUnstartedRan = new Set<string>();
      const verdict = yield* exhaustive({
        axes: { kind: kinds, leg: LEGS },
        prop: ({ kind, leg }) =>
          withRoot((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
                const key = `${kind}:${leg}`;
                const { script, code } = UNSTARTED[kind];
                const cmd = path.join(root, "bin", "tool");
                const cwd = path.join(root, "work");
                fs.mkdirSync(cwd);
                write(cmd, script);
                const out = yield* Effect.result(
                  runProcAsync({ cmd, args: [], cwd })
                );
                if (code === undefined || leg === "refused") {
                  assert.isTrue(Result.isFailure(out));
                  if (Result.isSuccess(out)) return;
                  assert.instanceOf(out.failure, ProcExecError);
                  assert.match(
                    out.failure.message,
                    leg === "staged"
                      ? /failed to spawn: .*bwrap did not confirm its exit: bwrap: execvp/u
                      : /failed to spawn: /u
                  );
                  completedUnstartedRefused.add(key);
                  return;
                }
                assert.strictEqual(settled(out).code, code);
                assert.strictEqual(
                  new TextDecoder("utf-8", { fatal: true }).decode(
                    fs.readFileSync(path.join(cwd, "ran"))
                  ),
                  "ran\n"
                );
                completedUnstartedRan.add(key);
              })
            )
          ),
      });
      assert.strictEqual(verdict.runs, 2 * LEGS.length);
      const unstartedCells = Arr.flatMap(kinds, (kind) =>
        Arr.map(LEGS, (leg) => ({
          key: `${kind}:${leg}`,
          refused: UNSTARTED[kind].code === undefined || leg === "refused",
        }))
      );
      assert.sameMembers(
        [...completedUnstartedRefused],
        Arr.map(
          Arr.filter(unstartedCells, (c) => c.refused),
          (c) => c.key
        )
      );
      assert.sameMembers(
        [...completedUnstartedRan],
        Arr.map(
          Arr.filter(unstartedCells, (c) => !c.refused),
          (c) => c.key
        )
      );
    }),
  60_000
);

it.live(
  "never runs a command whose oversized view was not completely filled",
  () =>
    Effect.gen(function* () {
      const sentModes = ["nothing", "everything"] as const;
      const entries = yield* withRoot((root) =>
        Effect.gen(function* () {
          crowd(root, 3500);
          const tool = path.join(root, "bin", "tool");
          write(tool, marker(ORIGINAL));
          return yield* Effect.forEach(
            sentModes,
            (sent) =>
              Effect.gen(function* () {
                const cwd = path.join(root, `work-${sent}`);
                fs.mkdirSync(cwd);
                const stage = settled(
                  stageProc({ input: { cmd: tool, args: [], cwd }, env: {} })
                );
                const contents = [
                  sent === "nothing" ? "" : stage.bytes,
                  stage.data,
                  "",
                  "",
                ];
                const start = Effect.suspend(() => {
                  const fds: Array<number> = [];
                  return Effect.sync(() => {
                    for (const [n, content] of contents.entries()) {
                      const file = path.join(root, `fd-${sent}-${String(n)}`);
                      fs.writeFileSync(file, content);
                      fds.push(fs.openSync(file, n >= 2 ? "w" : "r"));
                    }
                    return spawnSync("/usr/bin/bwrap", [...stage.args], {
                      cwd,
                      encoding: "utf8",
                      timeout: 20_000,
                      stdio: ["ignore", "pipe", "pipe", ...fds],
                    });
                  }).pipe(
                    Effect.ensuring(
                      Effect.sync(() => {
                        for (const fd of fds) fs.closeSync(fd);
                      })
                    )
                  );
                });
                const out = yield* start.pipe(
                  Effect.repeat({
                    times: 8,
                    while: ({ stderr }) => lostSibling(stderr) !== undefined,
                  })
                );
                return [
                  sent,
                  {
                    linkCount: stage.links.length,
                    out,
                    ran: fs.existsSync(path.join(cwd, "ran")),
                  },
                ] as const;
              }),
            { concurrency: 2 }
          );
        })
      );
      const observed = new Map(entries);
      const verdict = yield* exhaustive({
        axes: { sent: sentModes },
        prop: ({ sent }) =>
          Effect.sync(() => {
            const entry = observed.get(sent);
            assert.isDefined(entry, sent);
            assert.isAbove(entry.linkCount, 3000);
            if (process.platform === "linux") {
              assert.isUndefined(entry.out.error, String(entry.out.error));
              assert.isNull(entry.out.signal);
              assert.strictEqual(entry.out.status, 1, entry.out.stderr);
              assert.match(entry.out.stderr, /\/\.proofseam-fill\/done/u);
            } else assert.match(String(entry.out.error), /ENOENT/u);
            assert.isFalse(entry.ran);
          }),
      });
      assert.strictEqual(verdict.runs, 2);
    }),
  60_000
);

it.live(
  "keeps the verified bytes mounted however the command was named",
  () =>
    Effect.gen(function* () {
      const lookups = ["absolute", "relative", "searched", "linked"] as const;
      const pairs = Arr.flatMap(SWAP_KEYS, (swap) =>
        Arr.map(lookups, (lookup) => [swap, lookup] as const)
      );
      const runs = new Map<
        string,
        {
          readonly code: number;
          readonly stdout: string;
          readonly started: boolean;
        }
      >();
      for (const leg of LEGS) {
        const legRuns = yield* withLeg(
          leg,
          Effect.forEach(
            pairs,
            ([swap, lookup]) =>
              withRoot((root) =>
                Effect.gen(function* () {
                  const tool = path.join(root, "bin", "tool");
                  const cwd = path.join(root, "work");
                  fs.mkdirSync(cwd);
                  write(tool, reentrant(ORIGINAL));
                  write(path.join(root, "decoy", "tool"), "decoy", 0o644);
                  fs.symlinkSync("bin/tool", path.join(root, "alias"));
                  const input = {
                    ...LOOKUPS[lookup](root),
                    args: [cwd],
                    cwd,
                    timeoutMs: 20_000,
                  };
                  if (leg === "refused") {
                    const out = yield* runProcSafe(input);
                    return [
                      `${swap} ${lookup} ${leg}`,
                      {
                        code: out.code,
                        stdout: out.stdout,
                        started: fs.existsSync(path.join(cwd, "started")),
                      },
                    ] as const;
                  }
                  const swapping = yield* Effect.forkChild(
                    swapOnceStarted(cwd, () =>
                      SWAPS[swap](tool, `#!/bin/sh\necho ${TAMPERED}\n`)
                    )
                  );
                  const out = yield* runProcAsync(input);
                  yield* Fiber.join(swapping);
                  return [
                    `${swap} ${lookup} ${leg}`,
                    { code: out.code, stdout: out.stdout, started: true },
                  ] as const;
                })
              ),
            { concurrency: 4 }
          )
        );
        for (const [key, value] of legRuns) runs.set(key, value);
      }
      const completedRefused = new Set<string>();
      const completedRan = new Set<string>();
      const verdict = yield* exhaustive({
        axes: {
          swap: SWAP_KEYS,
          lookup: lookups,
          leg: LEGS,
        },
        prop: ({ swap, lookup, leg }) =>
          Effect.sync(() => {
            const label = `${swap} ${lookup} ${leg}`;
            const entry = runs.get(label);
            assert.isDefined(entry, label);
            if (leg === "refused") {
              assert.strictEqual(entry.code, 1);
              assert.isFalse(entry.started);
              completedRefused.add(label);
              return;
            }
            assert.strictEqual(
              Str.trim(entry.stdout),
              leg === "staged" ? ORIGINAL : TAMPERED,
              label
            );
            assert.strictEqual(entry.code, 0);
            completedRan.add(label);
          }),
      });
      assert.strictEqual(verdict.runs, SWAP_KEYS.length * 4 * LEGS.length);
      const mountLabels = (refused: boolean) =>
        Arr.flatMap(SWAP_KEYS, (swap) =>
          Arr.flatMap(lookups, (lookup) =>
            Arr.map(
              Arr.filter(LEGS, (leg) => (leg === "refused") === refused),
              (leg) => `${swap} ${lookup} ${leg}`
            )
          )
        );
      assert.sameMembers([...completedRefused], mountLabels(true));
      assert.sameMembers([...completedRan], mountLabels(false));
    }),
  60_000
);
