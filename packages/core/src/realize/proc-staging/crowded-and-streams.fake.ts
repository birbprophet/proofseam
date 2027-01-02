import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  flatPlan,
  LEGS,
  ORIGINAL,
  unpack,
  withRoot,
} from "../../staged-harness.fake.ts";
import {
  type ProcInput,
  runProcAsync,
  runProcSafe,
  stagePlan,
  stageProc,
} from "../proc.ts";
import {
  assertDetached,
  BWRAP_CAP,
  FILL_GATE,
  linkedPaths,
  procStagingOps,
  REPORT,
  settled,
  ungated,
  withFileCopySource,
  withLeg,
  write,
} from "./fixtures.fake.ts";

const { after, crowd, upTo, withRoots } = procStagingOps;

it.live(
  "moves the links of an oversized directory out of the bwrap arguments and keeps every other mount",
  () =>
    Effect.gen(function* () {
      const siblingCounts = [300, 3500, 4200] as const;
      const mentionedCounts = [0, 7] as const;
      const batches = yield* Effect.forEach(
        siblingCounts,
        (siblings) =>
          withRoot((root) =>
            Effect.sync(() => {
              crowd(root, siblings);
              const target = path.join(root, "bin", "tool");
              const cwd = path.join(root, "work");
              write(target, ORIGINAL);
              fs.mkdirSync(cwd);
              const expected = Arr.makeBy(siblings, (n) =>
                path.join(root, `cold-${String(n + 1)}`)
              );
              return Arr.map(mentionedCounts, (mentioned) => {
                const names = upTo(mentioned, (n) =>
                  path.join(root, `cold-${String(n + 1)}`)
                );
                const input = { cmd: target, args: names, cwd };
                const stage = settled(stageProc({ input, env: {} }));
                const args = unpack(stage);
                const plan = stagePlan({
                  input,
                  env: {},
                  path: target,
                  target,
                });
                const key = `${String(siblings)} ${String(mentioned)}`;
                return [
                  key,
                  { root, target, expected, names, stage, args, plan },
                ] as const;
              });
            })
          ),
        { concurrency: 3 }
      );
      const observed = new Map(Arr.flatten(batches));
      const verdict = yield* exhaustive({
        axes: {
          siblings: siblingCounts,
          mentioned: mentionedCounts,
        },
        prop: ({ siblings, mentioned }) =>
          Effect.sync(() => {
            const key = `${String(siblings)} ${String(mentioned)}`;
            const entry = observed.get(key);
            assert.isDefined(entry, key);
            const { root, target, expected, names, stage, args, plan } = entry;
            assert.isAtMost(1 + args.length + 2, BWRAP_CAP);
            const spilled = 1 + flatPlan(plan).length + 2 > BWRAP_CAP;
            assert.isTrue(spilled || siblings < 3000);
            assert.strictEqual(stage.links.length > 0, spilled);
            const linked = linkedPaths(stage);
            const hot = [
              ...names,
              ...(mentioned > 0 ? [path.join(root, "cold-1")] : []),
            ];
            const seen = Arr.filter(
              [...linked, ...after(args, "--bind-try")],
              Str.startsWith(`${root}/cold-`)
            );
            assert.sameMembers(seen, expected);
            for (const name of hot) assert.notInclude(linked, name);
            const at = args.indexOf("--ro-bind-data");
            const rest = args.slice(at + 3);
            assert.deepStrictEqual(
              rest.slice(0, spilled ? 5 : 2),
              spilled
                ? [...FILL_GATE, "--remount-ro", "/"]
                : ["--remount-ro", "/"]
            );
            assertDetached(ungated(args), { target, fd: 3 });
          }),
      });
      assert.strictEqual(verdict.runs, 6);
    }),
  60_000
);

it.live(
  "re-resolves trace commands per run and pins provenance-checked tools",
  () =>
    Effect.gen(function* () {
      const orders = [0, 1, 2] as const;
      const starts = [0, 1, 2] as const;
      const combos = Arr.flatMap(orders, (order) =>
        Arr.map(starts, (start) => [order, start] as const)
      );
      const collected: Array<
        readonly [
          string,
          ReadonlyArray<
            Result.Result<
              Effect.Success<ReturnType<typeof R.runTraceDiffCommands>>,
              Effect.Error<ReturnType<typeof R.runTraceDiffCommands>>
            >
          >,
        ]
      > = [];
      for (const leg of LEGS) {
        const legRuns = yield* withLeg(
          leg,
          Effect.forEach(
            combos,
            ([order, start]) =>
              withRoot((root) =>
                Effect.gen(function* () {
                  const entry = path.join(root, "bin", "impl");
                  const traces: Array<
                    Result.Result<
                      Effect.Success<ReturnType<typeof R.runTraceDiffCommands>>,
                      Effect.Error<ReturnType<typeof R.runTraceDiffCommands>>
                    >
                  > = [];
                  for (const step of Arr.range(0, 2)) {
                    const value = (start + step * order) % 3;
                    write(
                      entry,
                      `#!/bin/sh\necho '{"tick":${String(value)},"state":{}}'\n`
                    );
                    const side = { command: entry };
                    traces.push(
                      yield* Effect.result(
                        R.runTraceDiffCommands({
                          seamId: "seam",
                          cwd: root,
                          reference: side,
                          port: side,
                        })
                      )
                    );
                  }
                  return [
                    `${String(order)} ${String(start)} ${leg}`,
                    traces,
                  ] as const;
                })
              ),
            {
              concurrency:
                process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 4 : 8,
            }
          )
        );
        for (const item of legRuns) collected.push(item);
      }
      const observed = new Map(collected);
      const completedRefused = new Set<string>();
      const completedRan = new Set<string>();
      const verdict = yield* exhaustive({
        axes: {
          order: orders,
          start: starts,
          leg: LEGS,
        },
        prop: ({ order, start, leg }) =>
          Effect.sync(() => {
            const key = `${String(order)} ${String(start)} ${leg}`;
            const traces = observed.get(key);
            assert.isDefined(traces, key);
            assert.strictEqual(traces.length, 3, key);
            for (const trace of traces) {
              if (leg === "refused") {
                assert.isTrue(Result.isFailure(trace), key);
                if (Result.isFailure(trace))
                  assert.match(
                    trace.failure.message,
                    /failed to spawn: .*bwrap/u,
                    key
                  );
              } else
                assert.strictEqual(settled(trace).receipt.ticksChecked, 1, key);
            }
            if (leg === "refused") completedRefused.add(key);
            else completedRan.add(key);
          }),
      });
      assert.strictEqual(verdict.runs, 9 * LEGS.length);
      const traceKeys = (refused: boolean) =>
        Arr.flatMap(orders, (order) =>
          Arr.flatMap(starts, (start) =>
            Arr.map(
              Arr.filter(LEGS, (leg) => (leg === "refused") === refused),
              (leg) => `${String(order)} ${String(start)} ${leg}`
            )
          )
        );
      assert.sameMembers([...completedRefused], traceKeys(true));
      assert.sameMembers([...completedRan], traceKeys(false));
    }),
  60_000
);

it.live(
  "preserves argv, streams, exit codes, and workspace access in crowded and small directories",
  () =>
    Effect.gen(function* () {
      const siblingCounts = [2, 300] as const;
      const linkedFlags = [false, true] as const;
      const pairs = Arr.flatMap(siblingCounts, (siblings) =>
        Arr.map(linkedFlags, (linked) => [siblings, linked] as const)
      );
      const collected: Array<
        readonly [
          string,
          (
            | {
                readonly refused: true;
                readonly code: number;
                readonly made: boolean;
              }
            | {
                readonly refused: false;
                readonly cmd: string;
                readonly cwd: string;
                readonly out: {
                  readonly code: number;
                  readonly stdout: string;
                  readonly stderr: string;
                };
                readonly madeText: string;
                readonly fresh: boolean;
                readonly echoed: {
                  readonly code: number;
                  readonly stdout: string;
                  readonly stderr: string;
                };
                readonly slows: ReadonlyArray<{
                  readonly timedOut?: boolean | undefined;
                  readonly stderr: string;
                }>;
                readonly late: boolean;
              }
          ),
        ]
      > = [];
      yield* withFileCopySource({
        source: "/bin/bash",
        prefix: "ps-bash-",
        use: (linkBash) =>
          withRoots(pairs, (entries) =>
            Effect.gen(function* () {
              yield* Effect.forEach(
                entries,
                ([[siblings], root]) =>
                  Effect.sync(() => {
                    for (const n of Arr.range(1, siblings))
                      write(
                        path.join(root, `cold-${String(n)}`, "data"),
                        "cold\n"
                      );
                  }),
                { concurrency: 4, discard: true }
              );
              for (const leg of LEGS) {
                const legRuns = yield* withLeg(
                  leg,
                  Effect.forEach(
                    entries,
                    ([[siblings, linked], root]) =>
                      Effect.gen(function* () {
                        const key = `${String(siblings)} ${String(linked)} ${leg}`;
                        fs.rmSync(path.join(root, "fresh"), { force: true });
                        const shell = path.join(root, `shell-${leg}`);
                        const alias = path.join(root, `alias-${leg}`);
                        const cwd = path.join(root, `work-${leg}`);
                        if (leg === "staged") linkBash(shell);
                        else write(shell, '#!/bin/sh\nshift\neval "$1"\n');
                        fs.chmodSync(shell, 0o755);
                        fs.symlinkSync(shell, alias);
                        fs.mkdirSync(cwd);
                        const cmd = linked ? alias : shell;
                        const report = { cmd, args: ["-c", REPORT], cwd };
                        if (leg === "refused") {
                          const refusedOut = yield* runProcSafe(report);
                          return [
                            key,
                            {
                              refused: true as const,
                              code: refusedOut.code,
                              made: fs.existsSync(path.join(cwd, "made")),
                            },
                          ] as const;
                        }
                        const late: ProcInput = {
                          cmd,
                          args: ["-c", "sleep 30; : > late"],
                          cwd,
                          timeoutMs: 300,
                        };
                        const attempt = runProcSafe(late);
                        const { out, echoed, slowA, slowB } = yield* Effect.all(
                          {
                            out: runProcAsync(report),
                            echoed: runProcAsync({
                              cmd,
                              args: ["-c", "cat; echo err >&2"],
                              cwd,
                              input: "typed",
                            }),
                            slowA: attempt,
                            slowB: attempt,
                          },
                          { concurrency: 4 }
                        );
                        const madeText = new TextDecoder("utf-8", {
                          fatal: true,
                        }).decode(fs.readFileSync(path.join(cwd, "made")));
                        const fresh = fs.existsSync(path.join(root, "fresh"));
                        return [
                          key,
                          {
                            refused: false as const,
                            cmd,
                            cwd,
                            out,
                            madeText,
                            fresh,
                            echoed,
                            slows: [slowA, slowB],
                            late: fs.existsSync(path.join(cwd, "late")),
                          },
                        ] as const;
                      }),
                    { concurrency: 4 }
                  )
                );
                for (const item of legRuns) collected.push(item);
              }
            })
          ),
      });
      const observed = new Map(collected);
      const completedRefused = new Set<string>();
      const completedRan = new Set<string>();
      const verdict = yield* exhaustive({
        axes: {
          siblings: siblingCounts,
          linked: linkedFlags,
          leg: LEGS,
        },
        prop: ({ siblings, linked, leg }) =>
          Effect.sync(() => {
            const key = `${String(siblings)} ${String(linked)} ${leg}`;
            const entry = observed.get(key);
            assert.isDefined(entry, key);
            if (leg === "refused") {
              assert.isTrue(entry.refused, key);
              assert.strictEqual(entry.code, 1, key);
              assert.isFalse(entry.made, key);
              completedRefused.add(key);
              return;
            }
            assert.isFalse(entry.refused, key);
            assert.deepStrictEqual(Str.split("\n")(entry.out.stdout), [
              entry.cmd,
              entry.cwd,
              "cold",
              leg === "staged" ? "sealed" : "open",
              "dev",
              "",
            ]);
            assert.strictEqual(entry.out.code, 7, key);
            assert.strictEqual(entry.madeText, "made\n", key);
            assert.strictEqual(entry.fresh, leg === "direct", key);
            assert.deepStrictEqual(entry.echoed, {
              code: 0,
              stdout: "typed",
              stderr: "err\n",
            });
            for (const slow of entry.slows) {
              assert.isTrue(slow.timedOut, key);
              assert.match(slow.stderr, /timed out after 300ms/u, key);
            }
            assert.isFalse(entry.late, key);
            completedRan.add(key);
          }),
      });
      assert.strictEqual(verdict.runs, 4 * LEGS.length);
      const streamKeys = (refused: boolean) =>
        Arr.flatMap(siblingCounts, (siblings) =>
          Arr.flatMap(linkedFlags, (linked) =>
            Arr.map(
              Arr.filter(LEGS, (leg) => (leg === "refused") === refused),
              (leg) => `${String(siblings)} ${String(linked)} ${leg}`
            )
          )
        );
      assert.sameMembers([...completedRefused], streamKeys(true));
      assert.sameMembers([...completedRan], streamKeys(false));
    }),
  60_000
);
