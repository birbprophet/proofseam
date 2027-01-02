import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  LEGS,
  ORIGINAL,
  SWAPS,
  TAMPERED,
  withRoot,
} from "../../staged-harness.fake.ts";
import {
  launchProc,
  ProcExecError,
  type ProcInput,
  readStatus,
  runProcAsync,
  runProcSafe,
} from "../proc.ts";
import {
  CROWDED,
  FIELD_KEYS,
  FIELDS,
  FORKED,
  LEXEMES,
  ONCE,
  procStagingOps,
  ranTimes,
  SHIM_KEYS,
  SHIMS,
  STAGED,
  STATUSES,
  swapOnceStarted,
  withFileCopySource,
  withLeg,
  write,
} from "./fixtures.fake.ts";

const { crowd, spawnedWith, withRoots } = procStagingOps;

it.live(
  "runs a command at most once and only believes a complete bwrap report",
  () =>
    Effect.gen(function* () {
      for (const [name, [text, status]] of Rec.toEntries(STATUSES))
        assert.deepStrictEqual(readStatus(text), status, name);
      const fields = yield* exhaustive({
        axes: {
          first: FIELD_KEYS,
          second: FIELD_KEYS,
          line: ["fork", "exit"] as const,
        },
        prop: ({ first, second, line }) =>
          Effect.sync(() => {
            const record = `{ ${FIELDS[first]}, ${FIELDS[second]} }\n`;
            const legitimate =
              line === "fork" &&
              first !== second &&
              Arr.every([first, second], (key) =>
                Arr.contains(["child", "namespace"], key)
              );
            assert.strictEqual(
              readStatus(line === "fork" ? record : `${FORKED}${record}`),
              legitimate ? "forked" : "malformed"
            );
          }),
      });
      assert.strictEqual(fields.runs, FIELD_KEYS.length ** 2 * 2);
      const numbers = yield* exhaustive({
        axes: {
          lexeme: Rec.keys(LEXEMES),
          field: ["child-pid", "mnt-namespace", "exit-code"] as const,
          gap: ["", " "] as const,
        },
        prop: ({ lexeme, field, gap }) =>
          Effect.sync(() => {
            const value = LEXEMES[lexeme];
            const record = `"${field}"${gap}:${gap}${lexeme}${gap}}\n`;
            const texts = {
              "child-pid": `{${record}`,
              "mnt-namespace": `{"child-pid":7,${record}`,
              "exit-code": `{"child-pid":7}\n{${record}`,
            };
            const fits =
              value !== undefined &&
              (field !== "child-pid" || value >= 1) &&
              (field !== "exit-code" || value <= 255);
            const read =
              field === "exit-code" ? { code: value ?? -1 } : "forked";
            assert.deepStrictEqual(
              readStatus(texts[field]),
              fits ? read : "malformed"
            );
          }),
      });
      assert.strictEqual(numbers.runs, Rec.keys(LEXEMES).length * 6);
      const shimRuns = new Map<
        string,
        | {
            readonly out: Result.Result<
              {
                readonly code: number;
                readonly stdout: string;
                readonly stderr: string;
              },
              ProcExecError
            >;
            readonly launches: number;
            readonly ran: string;
            readonly releasedFirst: number;
            readonly releasedLast: number;
          }
        | undefined
      >();
      yield* Effect.forEach(
        [2, 3500] as const,
        (siblings) =>
          withRoot((root) =>
            Effect.gen(function* () {
              if (STAGED.length === 0) {
                for (const shim of SHIM_KEYS)
                  shimRuns.set(`${shim}:${String(siblings)}`, undefined);
                return;
              }
              crowd(root, siblings);
              const results = yield* Effect.forEach(
                SHIM_KEYS,
                (shim, idx) =>
                  Effect.gen(function* () {
                    const { script } = SHIMS[shim];
                    const cmd = path.join(root, `bin-${String(idx)}`, "tool");
                    const cwd = path.join(root, `work-${String(idx)}`);
                    fs.mkdirSync(cwd);
                    write(cmd, ONCE);
                    const { out, launches, released } = yield* spawnedWith(
                      launchProc({ cmd, args: [], cwd }),
                      (launch) => (launch === 1 ? script : undefined)
                    );
                    return [
                      `${shim}:${String(siblings)}`,
                      {
                        out,
                        launches,
                        ran: ranTimes(cwd),
                        releasedFirst: released[0] ?? 0,
                        releasedLast: released[released.length - 1] ?? 0,
                      },
                    ] as const;
                  }),
                { concurrency: 7 }
              );
              for (const [k, v] of results) shimRuns.set(k, v);
            })
          ),
        { concurrency: 2, discard: true }
      );
      if (process.platform === "linux") assert.isNotEmpty(STAGED);
      const onceBytes = new TextEncoder().encode(ONCE).byteLength;
      const expectedShims = Arr.flatMap(
        [
          "exits silently",
          "exits after fork",
          "garbles its fork",
          "stays alive unreported",
          "forks with an exit",
          "forks twice at once",
          "claims an exit it never had",
          "loses the exit",
          "truncates the exit",
          "garbles the exit",
          "reports an underflowed exit",
          "underflows the exit",
          "repeats the exit",
          "misreports the exit",
        ],
        (shim) =>
          Arr.map(
            [2, 3500] as const,
            (siblings) => `${shim}:${String(siblings)}`
          )
      );
      let shimCompleted = 0;
      const completedShims = new Set<string>();
      const verdict = yield* exhaustive({
        axes: { shim: SHIM_KEYS, siblings: [2, 3500] as const },
        prop: ({ shim, siblings }) =>
          Effect.sync(() => {
            if (STAGED.length > 0) {
              const key = `${shim}:${String(siblings)}`;
              const entry = shimRuns.get(key);
              assert.isDefined(entry, key);
              const { out, launches, ran, releasedFirst, releasedLast } = entry;
              const { again } = SHIMS[shim];
              assert.strictEqual(launches, again ? 2 : 1);
              if (again) {
                assert.deepStrictEqual(
                  out,
                  Result.succeed({
                    code: 0,
                    stdout: `${ORIGINAL}\n`,
                    stderr: "",
                  })
                );
                assert.strictEqual(ran, "ran\n");
                assert.strictEqual(releasedFirst, 0, key);
                assert.strictEqual(releasedLast, onceBytes, key);
              } else {
                assert.isTrue(Result.isFailure(out));
                if (Result.isFailure(out))
                  assert.instanceOf(out.failure, ProcExecError);
                const started = Str.endsWith("the exit")(shim);
                assert.strictEqual(ran, started ? "ran\n" : "");
                assert.strictEqual(releasedFirst, started ? onceBytes : 0, key);
                assert.strictEqual(releasedLast, started ? onceBytes : 0, key);
              }
              shimCompleted += 1;
              completedShims.add(key);
            }
          }),
      });
      assert.strictEqual(verdict.runs, SHIM_KEYS.length * 2);
      assert.strictEqual(
        shimCompleted,
        process.platform === "linux" ? expectedShims.length : 0
      );
      assert.sameMembers(
        [...completedShims],
        process.platform === "linux" ? expectedShims : []
      );
    }),
  60_000
);

it.live(
  "runs the verified bytes in one sealed view beside more siblings than bwrap accepts arguments for",
  () =>
    Effect.gen(function* () {
      const siblingCounts = [3600, 9100] as const;
      const swaps = ["rename", "parent"] as const;
      const pairs = Arr.flatMap(siblingCounts, (siblings) =>
        Arr.map(swaps, (swap) => [siblings, swap] as const)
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
                readonly shell: string;
                readonly out: {
                  readonly code: number;
                  readonly stdout: string;
                  readonly stderr: string;
                };
                readonly made: boolean;
                readonly fresh: boolean;
                readonly slow?: {
                  readonly timedOut: boolean | undefined;
                  readonly late: boolean;
                };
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
                    crowd(root, siblings);
                  }),
                { concurrency: 4, discard: true }
              );
              for (const leg of LEGS) {
                const legRuns = yield* withLeg(
                  leg,
                  Effect.forEach(
                    entries,
                    ([[siblings, swap], root]) =>
                      Effect.gen(function* () {
                        const key = `${String(siblings)} ${swap} ${leg}`;
                        fs.rmSync(path.join(root, "fresh"), {
                          recursive: true,
                          force: true,
                        });
                        fs.rmSync(path.join(root, "cold-0"), { force: true });
                        const shell = path.join(root, `bin-${leg}`, "shell");
                        const cwd = path.join(root, `work-${leg}`);
                        fs.mkdirSync(cwd);
                        const install = (file: string) => {
                          if (leg === "staged") linkBash(file);
                          else write(file, '#!/bin/sh\nshift\neval "$1"\n');
                        };
                        install(shell);
                        const input: ProcInput = {
                          cmd: shell,
                          args: ["-c", CROWDED],
                          cwd,
                          input: "typed\n",
                          timeoutMs: 20_000,
                        };
                        if (leg === "refused") {
                          const refusedOut = yield* runProcSafe(input);
                          return [
                            key,
                            {
                              refused: true as const,
                              code: refusedOut.code,
                              made: fs.existsSync(path.join(cwd, "made")),
                            },
                          ] as const;
                        }
                        const mainRun = Effect.gen(function* () {
                          const swapping = yield* Effect.forkChild(
                            swapOnceStarted(cwd, () => {
                              if (leg === "staged")
                                SWAPS[swap](
                                  shell,
                                  `#!/bin/sh\necho ${TAMPERED}\n`
                                );
                            })
                          );
                          const res = yield* runProcAsync(input);
                          yield* Fiber.join(swapping);
                          return res;
                        });
                        if (swap === "parent") {
                          const out = yield* mainRun;
                          const made = fs.existsSync(path.join(cwd, "made"));
                          const fresh = fs.existsSync(path.join(root, "fresh"));
                          return [
                            key,
                            {
                              refused: false as const,
                              shell,
                              out,
                              made,
                              fresh,
                            },
                          ] as const;
                        }
                        install(`${shell}2`);
                        const { out, slow } = yield* Effect.all(
                          {
                            out: mainRun,
                            slow: runProcSafe({
                              cmd: `${shell}2`,
                              args: ["-c", "sleep 30; : > late"],
                              cwd,
                              timeoutMs: 300,
                            }),
                          },
                          { concurrency: 2 }
                        );
                        const made = fs.existsSync(path.join(cwd, "made"));
                        const fresh = fs.existsSync(path.join(root, "fresh"));
                        return [
                          key,
                          {
                            refused: false as const,
                            shell,
                            out,
                            made,
                            fresh,
                            slow: {
                              timedOut: slow.timedOut,
                              late: fs.existsSync(path.join(cwd, "late")),
                            },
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
      const completedRun = new Set<string>();
      const completedTimeout = new Set<string>();
      const expectedRefused = Arr.flatMap(LEGS, (leg) =>
        leg === "refused"
          ? Arr.map(
              pairs,
              ([siblings, swap]) => `${String(siblings)} ${swap} ${leg}`
            )
          : []
      );
      const expectedRun = Arr.flatMap(LEGS, (leg) =>
        leg === "refused"
          ? []
          : Arr.map(
              pairs,
              ([siblings, swap]) => `${String(siblings)} ${swap} ${leg}`
            )
      );
      const expectedTimeout = Arr.flatMap(LEGS, (leg) =>
        leg === "refused"
          ? []
          : Arr.map(
              siblingCounts,
              (siblings) => `${String(siblings)} rename ${leg}`
            )
      );
      const verdict = yield* exhaustive({
        axes: {
          siblings: siblingCounts,
          swap: swaps,
          leg: LEGS,
        },
        prop: ({ siblings, swap, leg }) =>
          Effect.sync(() => {
            const key = `${String(siblings)} ${swap} ${leg}`;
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
            const state = leg === "staged" ? "sealed" : "open";
            assert.deepStrictEqual(entry.out, {
              code: 7,
              stdout: `${entry.shell}\n${String(siblings)}\n2718\n${state}\n${state}\ntyped\nagain\n`,
              stderr: "err\n",
            });
            assert.isTrue(entry.made, key);
            assert.strictEqual(entry.fresh, leg === "direct", key);
            completedRun.add(key);
            if (swap !== "parent") {
              assert.isDefined(entry.slow, key);
              assert.isTrue(entry.slow.timedOut, key);
              assert.isFalse(entry.slow.late, key);
              completedTimeout.add(key);
            }
          }),
      });
      assert.strictEqual(verdict.runs, 4 * LEGS.length);
      assert.sameMembers([...completedRefused], expectedRefused);
      assert.sameMembers([...completedRun], expectedRun);
      assert.isNotEmpty(expectedTimeout);
      assert.sameMembers([...completedTimeout], expectedTimeout);
    }),
  60_000
);
