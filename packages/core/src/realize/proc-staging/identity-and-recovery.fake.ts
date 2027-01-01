import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { ChildProcess } from "effect/process";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { resolveStagedExec } from "../../staged-exec.ts";
import {
  FAULT_KEYS,
  FAULTS,
  ORIGINAL,
  REFUSALS,
  withRoot,
} from "../../staged-harness.fake.ts";
import { launchProc, ProcExecError, type ProcInput } from "../proc.ts";
import {
  CHURN,
  FORK_ONLY,
  LAUNCH_CAP,
  lostSibling,
  ONCE,
  procStagingOps,
  ranTimes,
  STAGED,
  write,
} from "./fixtures.fake.ts";

const { spawnedWith } = procStagingOps;

it.live(
  "holds one executable identity through every launch of an invocation",
  () =>
    Effect.gen(function* () {
      const identities = ["default", "pinned", "fresh"] as const;
      const rebinds = [false, true] as const;
      const cases = Arr.flatMap(FAULT_KEYS, (fault) =>
        Arr.flatMap(identities, (identity) =>
          Arr.map(rebinds, (rebound) => [fault, identity, rebound] as const)
        )
      );
      const runs = new Map(
        yield* Effect.forEach(
          cases,
          ([fault, identity, rebound]) =>
            withRoot((root) =>
              Effect.gen(function* () {
                const key = `${fault}:${identity}:${String(rebound)}`;
                if (STAGED.length === 0) return [key, undefined] as const;
                const cmd = path.join(root, "bin", "tool");
                const cwd = path.join(root, "work");
                fs.mkdirSync(cwd);
                write(cmd, ONCE);
                const { out, launches } = yield* spawnedWith(
                  launchProc({
                    cmd,
                    args: [],
                    cwd,
                    ...(identity === "default" ? {} : { identity }),
                  }),
                  (launch) => {
                    if (launch > 1) return undefined;
                    FAULTS[fault].apply(cmd);
                    if (rebound) resolveStagedExec(cmd);
                    return FORK_ONLY;
                  }
                );
                return [key, { out, launches, ran: ranTimes(cwd) }] as const;
              })
            ),
          {
            concurrency:
              process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 4 : 8,
          }
        )
      );
      if (process.platform === "linux") assert.isNotEmpty(STAGED);
      let completed = 0;
      const completedKeys = new Set<string>();
      const expectedKeys = Arr.flatMap(
        [
          "intact",
          "identical-replacement",
          "rename-swap",
          "in-place-same-size",
          "symlink-to-identical",
          "directory",
          "non-executable",
          "missing",
        ],
        (fault) =>
          Arr.flatMap(["default", "pinned", "fresh"], (identity) =>
            Arr.map(
              [false, true],
              (rebound) => `${fault}:${identity}:${String(rebound)}`
            )
          )
      );
      const verdict = yield* exhaustive({
        axes: {
          fault: FAULT_KEYS,
          identity: identities,
          rebound: rebinds,
        },
        prop: ({ fault, identity, rebound }) =>
          Effect.sync(() => {
            if (STAGED.length > 0) {
              const key = `${fault}:${identity}:${String(rebound)}`;
              const entry = runs.get(key);
              assert.isDefined(entry, key);
              const { out, launches, ran } = entry;
              const same =
                fault === "intact" || fault === "identical-replacement";
              assert.strictEqual(launches, same ? 2 : 1);
              assert.strictEqual(ran, same ? "ran\n" : "");
              assert.strictEqual(Result.isSuccess(out), same);
              if (Result.isFailure(out)) {
                assert.instanceOf(out.failure, ProcExecError);
                if (FAULTS[fault].code === "changed")
                  assert.match(
                    out.failure.message,
                    fault === "symlink-to-identical"
                      ? /cannot be read without following links/u
                      : REFUSALS.changed
                  );
              }
              completed += 1;
              completedKeys.add(key);
            }
          }),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length * 6);
      assert.strictEqual(
        completed,
        process.platform === "linux" ? expectedKeys.length : 0
      );
      assert.sameMembers(
        [...completedKeys],
        process.platform === "linux" ? expectedKeys : []
      );
    }),
  60_000
);

it.live(
  "recovers when bwrap loses a sibling that another process deletes during setup",
  () =>
    Effect.gen(function* () {
      const identities = ["default", "pinned", "fresh"] as const;
      const entries = yield* Effect.forEach(
        identities,
        (identity) =>
          withRoot((root) =>
            Effect.gen(function* () {
              if (STAGED.length === 0)
                return [identity, { staged: false as const }] as const;
              const cmd = path.join(root, "bin", "tool");
              const cwd = path.join(root, "work");
              fs.mkdirSync(cwd);
              write(cmd, ONCE);
              yield* ChildProcess.make(process.execPath, ["-e", CHURN, root], {
                stdin: "ignore",
                stdout: "ignore",
                stderr: "ignore",
                forceKillAfter: "150 millis",
              });
              const input: ProcInput = {
                cmd,
                args: [],
                cwd,
                ...(identity === "default" ? {} : { identity }),
              };
              let runs = 0;
              let lost = 0;
              const outs: Array<
                Result.Result<
                  {
                    readonly code: number;
                    readonly stdout: string;
                    readonly stderr: string;
                  },
                  ProcExecError
                >
              > = [];
              while (lost === 0 && runs < LAUNCH_CAP) {
                const { out, printed } = yield* spawnedWith(
                  launchProc(input),
                  () => undefined
                );
                runs += 1;
                lost += Arr.filter(printed.slice(0, -1), (text) =>
                  [`${root}/lane-0`, `${root}/lane-1`].includes(
                    lostSibling(text) ?? ""
                  )
                ).length;
                outs.push(out);
              }
              return [
                identity,
                {
                  staged: true as const,
                  runs,
                  lost,
                  outs,
                  ran: ranTimes(cwd),
                },
              ] as const;
            }).pipe(Effect.scoped, Effect.provide(NodeServices.layer))
          ),
        { concurrency: 3 }
      );
      const observed = new Map<
        (typeof identities)[number],
        | { readonly staged: false }
        | {
            readonly staged: true;
            readonly runs: number;
            readonly lost: number;
            readonly outs: ReadonlyArray<
              Result.Result<
                {
                  readonly code: number;
                  readonly stdout: string;
                  readonly stderr: string;
                },
                ProcExecError
              >
            >;
            readonly ran: string;
          }
      >(entries);
      if (process.platform === "linux") assert.isNotEmpty(STAGED);
      let recoveryCompleted = 0;
      const recoveryKeys = new Set<string>();
      const verdict = yield* exhaustive({
        axes: { identity: identities },
        prop: ({ identity }) =>
          Effect.sync(() => {
            const entry = observed.get(identity);
            assert.isDefined(entry, identity);
            if (entry.staged) {
              for (const out of entry.outs)
                assert.deepStrictEqual(
                  out,
                  Result.succeed({
                    code: 0,
                    stdout: `${ORIGINAL}\n`,
                    stderr: "",
                  })
                );
              assert.strictEqual(entry.ran, Str.repeat(entry.runs)("ran\n"));
              assert.isAtLeast(entry.lost, 1);
              recoveryCompleted += 1;
              recoveryKeys.add(identity);
            }
          }),
      });
      assert.strictEqual(verdict.runs, 3);
      assert.strictEqual(
        recoveryCompleted,
        process.platform === "linux" ? identities.length : 0
      );
      assert.sameMembers(
        [...recoveryKeys],
        process.platform === "linux" ? [...identities] : []
      );
    }),
  120_000
);
