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
  flatPlan,
  LEGS,
  ORIGINAL,
  REFUSALS,
  unpack,
  withRoot,
} from "../../staged-harness.fake.ts";
import {
  fillView,
  ProcExecError,
  runProcSafe,
  stagePlan,
  stageProc,
} from "../proc.ts";
import { resolveExecutable } from "../rust-guard.ts";
import {
  assertDetached,
  BROKEN,
  BROKEN_KEYS,
  FRESH,
  HEADER,
  linkedPaths,
  marker,
  PINNED,
  procStagingOps,
  settled,
  TARGETS,
  ungated,
  withLeg,
  write,
} from "./fixtures.fake.ts";

const { after } = procStagingOps;

it.live(
  "plans the same private view on every host without starting a process",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          target: [
            "/usr/bin/tool",
            "/tmp/tool",
            "/tmp/work/bin/tool",
            "/absent/bin/tool",
          ] as const,
          linked: [false, true] as const,
        },
        prop: ({ target, linked }) =>
          Effect.sync(() => {
            const cmd = linked ? "./alias" : target;
            const args = flatPlan(
              stagePlan({
                input: { cmd, args: ["-x", "--", "y"], cwd: "/absent/cwd" },
                env: {},
                path: linked ? "/absent/cwd/alias" : target,
                target,
              })
            );
            const { open, scratch, sealed } = TARGETS[target];
            assert.deepStrictEqual(after(args, "--tmpfs"), [...scratch]);
            assert.deepStrictEqual(
              after(args, "--remount-ro"),
              open === undefined ? [...sealed] : ["/"]
            );
            const text = Arr.join(args, " ");
            if (open === undefined) assertDetached(args, { target, fd: 3 });
            else assert.include(text, ` ${open} --perms 0555 `);
            assert.include(text, " --dev-bind-try /dev /dev ");
            assert.deepStrictEqual(args.slice(args.indexOf("--chdir")), [
              "--chdir",
              "/absent/cwd",
              ...(linked ? ["--argv0", cmd] : []),
              "--",
              target,
              "-x",
              "--",
              "y",
            ]);
          }),
      });
      assert.strictEqual(verdict.runs, 8);
      yield* withRoot((root) =>
        Effect.sync(() => {
          for (const n of Arr.range(1, 300))
            write(path.join(root, `cold-${String(n)}`, "data"), "cold\n");
          const cwd = path.join(root, "work");
          fs.mkdirSync(cwd);
          write(path.join(root, "bin", "tool"), ORIGINAL);
          write(path.join(root, "decoy", "tool"), "decoy", 0o644);
          const stage = settled(
            stageProc({
              input: { cmd: "tool", args: [`--in=${root}/cold-7/data`], cwd },
              env: { PATH: `${root}/none:${root}/decoy:../bin` },
            })
          );
          const args = unpack(stage);
          const target = path.join(root, "bin", "tool");
          assertDetached(ungated(args), { target, fd: 3 });
          const below = (flag: string) =>
            Arr.filter(after(args, flag), Str.startsWith(`${root}/`));
          assert.sameMembers(below("--bind-try"), [
            cwd,
            `${root}/cold-7`,
            `${root}/decoy`,
          ]);
          assert.lengthOf(
            Arr.filter(linkedPaths(stage), (dest) => dest === `${root}/cold-9`),
            1
          );
        })
      );
    }),
  60_000
);

it.live(
  "pins the tool that toolchain resolution returned until it is resolved again",
  () =>
    Effect.gen(function* () {
      const completedRebound = new Set<number>();
      const completedRefused = new Set<number>();
      const verdict = yield* exhaustive({
        axes: { revisions: [1, 2, 3] as const, again: [false, true] as const },
        prop: ({ revisions, again }) =>
          withRoot((root) =>
            Effect.sync(() => {
              const native = path.join(root, "native");
              const install = (n: number) => {
                fs.writeFileSync(native, Buffer.concat([HEADER, Buffer.of(n)]));
                fs.chmodSync(native, 0o755);
              };
              const plan = () =>
                stageProc({
                  input: { cmd: native, args: [], cwd: root },
                  env: {},
                });
              install(0);
              assert.strictEqual(resolveExecutable(native), native);
              assert.strictEqual(settled(plan()).bytes[4], 0);
              install(revisions);
              if (again) {
                assert.strictEqual(resolveExecutable(native), native);
                assert.strictEqual(settled(plan()).bytes[4], revisions);
                completedRebound.add(revisions);
                return;
              }
              const refused = plan();
              assert.isTrue(Result.isFailure(refused));
              if (Result.isFailure(refused)) {
                assert.strictEqual(refused.failure.code, "changed");
                completedRefused.add(revisions);
              }
            })
          ),
      });
      assert.strictEqual(verdict.runs, 6);
      assert.sameMembers([...completedRebound], [1, 2, 3]);
      assert.sameMembers([...completedRefused], [1, 2, 3]);
    }),
  60_000
);

it.live(
  "reports a setup without a usable view as a staging error and stops its runner",
  () =>
    Effect.gen(function* () {
      const results = new Map(
        yield* Effect.forEach(
          BROKEN_KEYS,
          (broken) =>
            Effect.gen(function* () {
              const { script, limitMs } = BROKEN[broken];
              const res = yield* Effect.scoped(
                Effect.gen(function* () {
                  const h = yield* ChildProcess.make(
                    "/bin/sh",
                    ["-c", script],
                    {
                      stdin: "ignore",
                      forceKillAfter: "150 millis",
                      additionalFds: { fd5: { type: "output" } },
                    }
                  );
                  const filled = yield* Effect.result(
                    fillView({ cmd: "tool", h, links: [], limitMs }).pipe(
                      Effect.timeout(10_000)
                    )
                  );
                  return { out: filled, pid: Number(h.pid) };
                })
              );
              return [broken, res] as const;
            }),
          { concurrency: 4 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { broken: BROKEN_KEYS },
        prop: ({ broken }) =>
          Effect.sync(() => {
            const { reason } = BROKEN[broken];
            const entry = results.get(broken);
            assert.isDefined(entry, broken);
            const { out, pid } = entry;
            assert.throws(() => process.kill(pid, 0), /ESRCH/u);
            assert(Result.isFailure(out), broken);
            assert.instanceOf(out.failure, ProcExecError);
            assert.match(
              out.failure.message,
              /^Command failed to spawn: tool: cannot fill its staged view: /u
            );
            assert.match(out.failure.message, reason);
            assert.notMatch(out.failure.message, /timed out/u);
          }),
      });
      assert.strictEqual(verdict.runs, BROKEN_KEYS.length);
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live(
  "runs a command only when its bytes match the identity the caller asked for",
  () =>
    Effect.gen(function* () {
      const identities = ["default", "pinned", "fresh"] as const;
      const primes = ["resolved", "launched"] as const;
      const combos = Arr.flatMap(FAULT_KEYS, (fault) =>
        Arr.flatMap(identities, (identity) =>
          Arr.map(primes, (primed) => [fault, identity, primed] as const)
        )
      );
      const collected: Array<
        readonly [
          string,
          {
            readonly out: Effect.Success<ReturnType<typeof runProcSafe>>;
            readonly ran: boolean;
          },
        ]
      > = [];
      for (const leg of LEGS) {
        const legRuns = yield* withLeg(
          leg,
          Effect.forEach(
            combos,
            ([fault, identity, primed]) =>
              withRoot((root) =>
                Effect.gen(function* () {
                  const label = `${fault} ${identity} ${primed} ${leg}`;
                  const tool = path.join(root, "bin", "tool");
                  const cwd = path.join(root, "work");
                  fs.mkdirSync(cwd);
                  write(tool, marker(ORIGINAL));
                  const base = { cmd: tool, args: [], cwd };
                  if (primed === "resolved") resolveStagedExec(tool);
                  else yield* runProcSafe(base);
                  fs.rmSync(path.join(cwd, "ran"), { force: true });
                  FAULTS[fault].apply(tool);
                  const out = yield* runProcSafe({
                    ...base,
                    ...(identity === "default" ? {} : { identity }),
                  });
                  return [
                    label,
                    { out, ran: fs.existsSync(path.join(cwd, "ran")) },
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
      const completedRefusalStderr = new Set<string>();
      const completedSpawnRefusalStderr = new Set<string>();
      const expectedRefusalStderr = Arr.flatMap(LEGS, (leg) =>
        leg === "direct"
          ? []
          : Arr.flatMap(combos, ([fault, identity, primed]) => {
              const admitted = (identity === "fresh" ? FRESH : PINNED)[fault];
              return admitted === undefined && FAULTS[fault].code !== undefined
                ? [`${fault} ${identity} ${primed} ${leg}`]
                : [];
            })
      );
      const expectedSpawnRefusalStderr = Arr.flatMap(LEGS, (leg) =>
        leg !== "refused"
          ? []
          : Arr.flatMap(combos, ([fault, identity, primed]) => {
              const admitted = (identity === "fresh" ? FRESH : PINNED)[fault];
              return admitted !== undefined || FAULTS[fault].code === undefined
                ? [`${fault} ${identity} ${primed} ${leg}`]
                : [];
            })
      );
      const verdict = yield* exhaustive({
        axes: {
          fault: FAULT_KEYS,
          identity: identities,
          primed: primes,
          leg: LEGS,
        },
        prop: ({ fault, identity, primed, leg }) =>
          Effect.sync(() => {
            const label = `${fault} ${identity} ${primed} ${leg}`;
            const entry = observed.get(label);
            assert.isDefined(entry, label);
            const admitted = (
              identity === "fresh" || leg === "direct" ? FRESH : PINNED
            )[fault];
            const expected = leg === "refused" ? undefined : admitted;
            assert.strictEqual(entry.ran, expected !== undefined, label);
            assert.strictEqual(entry.out.code, expected === undefined ? 1 : 0);
            assert.strictEqual(
              Str.trim(entry.out.stdout),
              expected ?? "",
              label
            );
            const { code } = FAULTS[fault];
            if (leg !== "direct") {
              if (admitted === undefined && code !== undefined) {
                assert.match(entry.out.stderr, REFUSALS[code], label);
                completedRefusalStderr.add(label);
              } else if (expected === undefined) {
                assert.match(
                  entry.out.stderr,
                  /failed to spawn: .*bwrap/u,
                  label
                );
                completedSpawnRefusalStderr.add(label);
              }
            }
          }),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length * 6 * LEGS.length);
      assert.isNotEmpty(expectedRefusalStderr);
      assert.sameMembers([...completedRefusalStderr], expectedRefusalStderr);
      assert.sameMembers(
        [...completedSpawnRefusalStderr],
        expectedSpawnRefusalStderr
      );
    }),
  60_000
);
