import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { type PackedStage, resolveStagedExec } from "../staged-exec.ts";
import {
  FAULT_KEYS,
  FAULTS,
  flatPlan,
  hostOps,
  LEGS,
  ORIGINAL,
  reentrant,
  REFUSALS,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  unpack,
  withRoot,
} from "../staged-harness.fake.ts";
import {
  fillView,
  launchProc,
  ProcExecError,
  type ProcInput,
  readStatus,
  relaunchUnstarted,
  runProcAsync,
  runProcSafe,
  stagePlan,
  stageProc,
  UnstartedError,
} from "./proc.ts";
import { resolveExecutable } from "./rust-guard.ts";

const { write, swapOnceStarted, assertDetached, withLeg } = hostOps;

const withFileCopySource = <A, E, R>(i: {
  readonly source: string;
  readonly prefix: string;
  readonly use: (linkInto: (dest: string) => void) => Effect.Effect<A, E, R>;
}): Effect.Effect<A, E, R> =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const dir = fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), i.prefix))
      );
      const copy = path.join(dir, path.basename(i.source));
      fs.copyFileSync(i.source, copy);
      fs.chmodSync(copy, 0o755);
      return { dir, copy };
    }),
    ({ copy }) =>
      i.use((dest) => {
        fs.mkdirSync(path.dirname(dest), { recursive: true });
        fs.rmSync(dest, { force: true });
        fs.linkSync(copy, dest);
      }),
    ({ dir }) =>
      Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const marker = (tag: string) => `#!/bin/sh\n: > ran\necho ${tag}\n`;

const FRESH = {
  intact: ORIGINAL,
  "identical-replacement": ORIGINAL,
  "rename-swap": ORIGINAL,
  "in-place-same-size": TAMPERED,
  "symlink-to-identical": ORIGINAL,
  directory: undefined,
  "non-executable": undefined,
  missing: undefined,
} as const;

const PINNED = {
  ...FRESH,
  "rename-swap": undefined,
  "in-place-same-size": undefined,
  "symlink-to-identical": undefined,
} as const;

const LOOKUPS = {
  absolute: (root: string) => ({ cmd: path.join(root, "bin", "tool") }),
  relative: () => ({ cmd: "../bin/tool" }),
  searched: (root: string) => ({
    cmd: "tool",
    env: { PATH: `${root}/none:${root}/decoy:../bin:/usr/bin:/bin` },
  }),
  linked: (root: string) => ({ cmd: path.join(root, "alias") }),
} as const;

const REPORT = `printf '%s\\n' "$0"
pwd -P
cat ../cold-1/data
echo made > made
if echo x 2>/dev/null > ../fresh; then echo open; else echo sealed; fi
if echo x 2>/dev/null > /dev/null; then echo dev; fi
exit 7`;

const settled = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));

const HEADER = new Uint8Array([0x7f, 0x45, 0x4c, 0x46]);

const TARGETS = {
  "/usr/bin/tool": { open: "--bind /usr /usr", scratch: [], sealed: [] },
  "/tmp/tool": { open: undefined, scratch: ["/tmp"], sealed: ["/"] },
  "/tmp/work/bin/tool": {
    open: undefined,
    scratch: ["/tmp", "/tmp/work"],
    sealed: ["/", "/tmp/work"],
  },
  "/absent/bin/tool": { open: undefined, scratch: [], sealed: ["/"] },
} as const;

const after = (args: ReadonlyArray<string>, flag: string) =>
  Arr.flatMap(Arr.fromIterable(args.entries()), ([at, arg]) =>
    arg === flag ? [args[at + 1] ?? ""] : []
  );

const FILL_GATE = ["--chmod", "0500", "/.proofseam-fill/done"];

const ungated = (args: ReadonlyArray<string>) => {
  const at = args.indexOf("--ro-bind-data") + 3;
  const gated =
    Arr.join(args.slice(at, at + 3), " ") === Arr.join(FILL_GATE, " ");
  return gated ? [...args.slice(0, at), ...args.slice(at + 3)] : args;
};

const linkedPaths = (stage: PackedStage) => {
  const args = unpack(stage);
  return [
    ...Arr.map(stage.links, (op) => op[2] ?? ""),
    ...Arr.flatMap(Arr.fromIterable(args.entries()), ([at, arg]) =>
      arg === "--symlink" ? [args[at + 2] ?? ""] : []
    ),
  ];
};

const BWRAP_CAP = 9000;

const upTo = <A>(n: number, make: (at: number) => A) =>
  Arr.take(Arr.makeBy(n, make), n);

const crowd = (root: string, siblings: number) => {
  if (siblings <= 0) return;
  const seed = path.join(root, "cold-1");
  fs.writeFileSync(seed, "1\n");
  for (let n = 2; n <= siblings; n += 1) {
    const target = path.join(root, `cold-${String(n)}`);
    if (n === 2718) fs.writeFileSync(target, "2718\n");
    else fs.linkSync(seed, target);
  }
};

const CROWDED = `printf '%s\\n' "$0"
set -- ../cold-*
echo "$#"
read -r first < ../cold-2718
echo "$first"
if mkdir ../fresh 2>/dev/null; then echo open; else echo sealed; fi
if ln -s x ../cold-0 2>/dev/null; then echo open; else echo sealed; fi
echo made > made
: > started
while [ ! -e swapped ]; do sleep 0.02; done
cat
echo err >&2
"$0" -c 'echo again'
exit 7`;

const withRoots = <T, A, E, R>(
  items: ReadonlyArray<T>,
  use: (entries: ReadonlyArray<readonly [T, string]>) => Effect.Effect<A, E, R>
): Effect.Effect<A, E, R> => {
  const step = (
    at: number,
    acc: ReadonlyArray<readonly [T, string]>
  ): Effect.Effect<A, E, R> => {
    const item = items[at];
    return item === undefined
      ? use(acc)
      : withRoot((root) => step(at + 1, [...acc, [item, root] as const]));
  };
  return step(0, []);
};

const reports = (pid: string, then: string) =>
  `echo '{"child-pid": '${pid}'}' >&5; exec 5>&-; ${then}`;

const LIVE = "exec sleep 30";

const UNUSED = 5_000;

const LATE = { reason: /did not make its view ready in time/u, limitMs: 300 };

const BROKEN = {
  silent: {
    script: `exec 5>&-; ${LIVE}`,
    reason: /did not report/u,
    limitMs: UNUSED,
  },
  exited: { script: "exit 0", reason: /did not report/u, limitMs: UNUSED },
  garbled: {
    script: `echo nonsense >&5; exec 5>&-; ${LIVE}`,
    reason: /JSON/u,
    limitMs: UNUSED,
  },
  vanished: {
    script: reports("$$", "sleep 0.1; exit 7"),
    reason: /stopped before its view was ready/u,
    limitMs: UNUSED,
  },
  zero: {
    script: reports("0", LIVE),
    reason: /child-pid/u,
    limitMs: UNUSED,
  },
  negative: {
    script: reports("-1", LIVE),
    reason: /child-pid/u,
    limitMs: UNUSED,
  },
  held: { script: LIVE, ...LATE },
  partial: { script: `printf '{"child-pid":' >&5; ${LIVE}`, ...LATE },
  stalled: { script: reports("$$", LIVE), ...LATE },
} as const;

const BROKEN_KEYS = [
  "silent",
  "exited",
  "garbled",
  "vanished",
  "zero",
  "negative",
  "held",
  "partial",
  "stalled",
] as const satisfies ReadonlyArray<keyof typeof BROKEN>;

const MOUNT_LOSS =
  /^bwrap: Can't bind mount \/oldroot(?<lost>\S+) on \/newroot\k<lost>: (?:Unable to mount source on destination: No such file or directory|Unable to find "\/newroot\k<lost> \(deleted\)" in mount table)\n$/u;

const lostSibling = (stderr: string) =>
  MOUNT_LOSS.exec(stderr)?.groups?.["lost"];

const PATH_LIMIT = 4095;

const deepSibling = (root: string) => {
  let dir = root;
  while (PATH_LIMIT - dir.length > 280) {
    dir = path.join(dir, Str.repeat(200)("d"));
    fs.mkdirSync(dir);
  }
  const room = PATH_LIMIT - 1 - dir.length;
  const pad = path.join(dir, Str.repeat(room - 40)("p"));
  fs.mkdirSync(pad);
  fs.writeFileSync(path.join(pad, Str.repeat(36)("s")), "");
  return path.join(pad, "tool");
};

const UNSTARTED = {
  absent: { script: "#!/absent/interpreter\n", code: undefined },
  forged: {
    script: `#!/bin/sh
echo ran >> ran
echo "bwrap: Can't bind mount /oldroot/tmp/x on /newroot/tmp/x: No such file or directory" >&2
exit 1
`,
    code: 1,
  },
} as const;

const FORKED = '{ "child-pid": 7, "mnt-namespace": 4026532183 }\n';

const STATUSES = {
  silent: ["", "silent"],
  forked: [FORKED, "forked"],
  exited: [`${FORKED}{ "exit-code": 7 }\n`, { code: 7 }],
  zero: [`${FORKED}{ "exit-code": 0 }\n`, { code: 0 }],
  "cut fork": ['{ "child-pid": 7 }', "malformed"],
  "cut exit": [`${FORKED}{ "exit-code": 7 }`, "malformed"],
  "cut key": [`${FORKED}{ "exit-code"`, "malformed"],
  "no value": [`${FORKED}{ "exit-code": }\n`, "malformed"],
  text: [`${FORKED}{ "exit-code": "0" }\n`, "malformed"],
  fraction: [`${FORKED}{ "exit-code": 0.5 }\n`, "malformed"],
  negative: [`${FORKED}{ "exit-code": -1 }\n`, "malformed"],
  large: [`${FORKED}{ "exit-code": 256 }\n`, "malformed"],
  orphan: ['{ "exit-code": 0 }\n', "malformed"],
  repeated: [`${FORKED}${FORKED}`, "malformed"],
  trailing: [`${FORKED}{ "exit-code": 0 }\n{}\n`, "malformed"],
  blank: ["\n", "malformed"],
  namespaces: [
    '{ "child-pid": 7, "cgroup-namespace": 1, "ipc-namespace": 2, "mnt-namespace": 3, "net-namespace": 4, "pid-namespace": 5, "uts-namespace": 6 }\n',
    "forked",
  ],
} as const;

const FIELDS = {
  child: '"child-pid": 7',
  exit: '"exit-code": 0',
  "other exit": '"exit-code": 1',
  "escaped exit": '"exit\\u002dcode": 0',
  namespace: '"mnt-namespace": 3',
  unknown: '"started": 1',
} as const;

const FIELD_KEYS = [
  "child",
  "exit",
  "other exit",
  "escaped exit",
  "namespace",
  "unknown",
] as const satisfies ReadonlyArray<keyof typeof FIELDS>;

const LEXEMES = {
  "0": 0,
  "1": 1,
  "255": 255,
  "256": 256,
  "9007199254740991": 9007199254740991,
  "9007199254740992": undefined,
  "9007199254740993": undefined,
  "1e-400": undefined,
  "1E-400": undefined,
  "255.00000000000000001": undefined,
  "0.99999999999999999": undefined,
  "0.0": undefined,
  "7.0": undefined,
  "1e0": undefined,
  "1e+0": undefined,
  "10e-1": undefined,
  "-0": undefined,
  "-0.0": undefined,
  "-1": undefined,
  "+1": undefined,
  "01": undefined,
  '"1"': undefined,
  "[1]": undefined,
  null: undefined,
} as const;

const spawnedWith = <A, E>(
  use: Effect.Effect<A, E, ChildProcessSpawner.ChildProcessSpawner>,
  script: (launch: number) => string | undefined
) =>
  Effect.gen(function* () {
    const real = yield* ChildProcessSpawner.ChildProcessSpawner;
    const printed: Array<string> = [];
    const launched = () =>
      Arr.filter(printed, (text) => lostSibling(text) === undefined).length;
    const out = yield* Effect.result(use).pipe(
      Effect.provideService(
        ChildProcessSpawner.ChildProcessSpawner,
        ChildProcessSpawner.make((cmd) => {
          const at = printed.push("") - 1;
          const shim = script(launched());
          return real
            .spawn(
              shim === undefined || cmd._tag !== "StandardCommand"
                ? cmd
                : ChildProcess.make(
                    "/bin/sh",
                    ["-c", shim, cmd.command, ...cmd.args],
                    cmd.options
                  )
            )
            .pipe(
              Effect.map((h) =>
                ChildProcessSpawner.makeHandle({
                  ...h,
                  stderr: Stream.tap(h.stderr, (part) =>
                    Effect.sync(() => {
                      printed[at] += Buffer.from(part).toString("utf8");
                    })
                  ),
                })
              )
            );
        })
      )
    );
    return { out, launches: launched(), printed };
  }).pipe(Effect.provide(NodeServices.layer));

const FORK_ONLY = `echo '{ "child-pid": '$$' }' >&6; exit 1`;

const rewritten = (rest: string) =>
  `exec 7>&1; "$0" "$@" 6>&1 1>&7 | { exec 5>&-; read -r line; echo "$line" >&6; if read -r line; then ${rest}; fi; } & exec 5>&-; wait`;

const SHIMS = {
  "exits silently": { script: "exit 1", again: true },
  "exits after fork": { script: FORK_ONLY, again: true },
  "garbles its fork": {
    script: `printf '{ "child-pid":' >&6; exit 1`,
    again: false,
  },
  "stays alive unreported": {
    script: "exec 5>&- 6>&- 2>&-; exec sleep 30",
    again: false,
  },
  "forks with an exit": {
    script: `echo '{ "child-pid": '$$', "exit-code": 0 }' >&6; exit 1`,
    again: false,
  },
  "forks twice at once": {
    script: `echo '{ "child-pid": 1, "child-pid": '$$' }' >&6; exit 1`,
    again: false,
  },
  "claims an exit it never had": {
    script: `echo '{ "exit-code": 0 }' >&6; exit 0`,
    again: false,
  },
  "loses the exit": { script: rewritten(":"), again: false },
  "truncates the exit": {
    script: rewritten(`printf '{ "exit-code": 0' >&6`),
    again: false,
  },
  "garbles the exit": {
    script: rewritten(`echo '{ "exit-code": }' >&6`),
    again: false,
  },
  "reports an underflowed exit": {
    script: `printf '{"child-pid":7}\\n{"exit-code":1e-400}\\n' >&6; exit 0`,
    again: false,
  },
  "underflows the exit": {
    script: rewritten(`echo '{"exit-code":1e-400}' >&6`),
    again: false,
  },
  "repeats the exit": {
    script: rewritten(`echo '{ "exit-code": 1, "exit-code": 0 }' >&6`),
    again: false,
  },
  "misreports the exit": {
    script: rewritten(`echo '{ "exit-code": 5 }' >&6`),
    again: false,
  },
} as const;

const SHIM_KEYS = [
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
] as const satisfies ReadonlyArray<keyof typeof SHIMS>;

const ONCE = `#!/bin/sh\necho ran >> ran\necho ${ORIGINAL}\n`;

const ranTimes = (cwd: string) => {
  const file = path.join(cwd, "ran");
  return fs.existsSync(file) ? fs.readFileSync(file, "utf8") : "";
};

const STAGED = Arr.filter(LEGS, (leg) => leg === "staged");

const CHURN = `const fs = require("node:fs");
const dirs = Array.from({ length: 2 }, (_, n) => process.argv[1] + "/lane-" + n);
for (;;) {
  for (const dir of dirs) fs.mkdirSync(dir);
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 1);
  for (const dir of dirs) fs.rmdirSync(dir);
}`;

const LAUNCH_CAP = 1000;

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
                return;
              }
              const refused = plan();
              assert.isTrue(Result.isFailure(refused));
              if (Result.isFailure(refused))
                assert.strictEqual(refused.failure.code, "changed");
            })
          ),
      });
      assert.strictEqual(verdict.runs, 6);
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
            assert.isTrue(Result.isFailure(out), broken);
            if (Result.isSuccess(out)) return;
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
            if (leg === "direct") return;
            if (admitted === undefined && code !== undefined)
              assert.match(entry.out.stderr, REFUSALS[code], label);
            else if (expected === undefined)
              assert.match(
                entry.out.stderr,
                /failed to spawn: .*bwrap/u,
                label
              );
          }),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length * 6 * LEGS.length);
    }),
  60_000
);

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
          }),
      });
      assert.strictEqual(verdict.runs, 9 * LEGS.length);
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
                        const madeText = fs.readFileSync(
                          path.join(cwd, "made"),
                          "utf8"
                        );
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
          }),
      });
      assert.strictEqual(verdict.runs, 4 * LEGS.length);
    }),
  60_000
);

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
              return;
            }
            assert.isTrue(Result.isFailure(entry.out));
            if (Result.isSuccess(entry.out)) return;
            assert.instanceOf(entry.out.failure, ProcExecError);
            assert.match(
              entry.out.failure.message,
              broken
                ? /cannot fill its staged view: .*stopped before.*: bwrap: /u
                : /failed to spawn: .*bwrap/u
            );
          }),
      });
      assert.strictEqual(verdict.runs, 4 * LEGS.length);
    }),
  60_000
);

it.live(
  "launches again only a command that bwrap never started",
  () =>
    Effect.gen(function* () {
      const relaunched = yield* exhaustive({
        axes: {
          lost: [0, 1, 2, 8, 9, 20] as const,
          last: ["succeeds", "fails"] as const,
        },
        prop: ({ lost, last }) =>
          Effect.gen(function* () {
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
              return;
            }
            assert.isTrue(Result.isFailure(out));
            if (Result.isSuccess(out)) return;
            assert.instanceOf(out.failure, ProcExecError);
            assert.strictEqual(
              out.failure.message,
              lost > 8 ? "vanished" : "refused"
            );
          }),
      });
      assert.strictEqual(relaunched.runs, 12);
      const verdict = yield* exhaustive({
        axes: { kind: ["absent", "forged"] as const, leg: LEGS },
        prop: ({ kind, leg }) =>
          withRoot((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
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
                  return;
                }
                assert.strictEqual(settled(out).code, code);
                assert.strictEqual(
                  fs.readFileSync(path.join(cwd, "ran"), "utf8"),
                  "ran\n"
                );
              })
            )
          ),
      });
      assert.strictEqual(verdict.runs, 2 * LEGS.length);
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
              return;
            }
            assert.strictEqual(
              Str.trim(entry.stdout),
              leg === "staged" ? ORIGINAL : TAMPERED,
              label
            );
            assert.strictEqual(entry.code, 0);
          }),
      });
      assert.strictEqual(verdict.runs, SWAP_KEYS.length * 4 * LEGS.length);
    }),
  60_000
);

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
                    const { out, launches } = yield* spawnedWith(
                      launchProc({ cmd, args: [], cwd }),
                      (launch) => (launch === 1 ? script : undefined)
                    );
                    return [
                      `${shim}:${String(siblings)}`,
                      { out, launches, ran: ranTimes(cwd) },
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
              const { out, launches, ran } = entry;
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
              } else {
                assert.isTrue(Result.isFailure(out));
                if (Result.isFailure(out))
                  assert.instanceOf(out.failure, ProcExecError);
                const started = Str.endsWith("the exit")(shim);
                assert.strictEqual(ran, started ? "ran\n" : "");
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
            if (swap === "parent") return;
            assert.isDefined(entry.slow, key);
            assert.isTrue(entry.slow.timedOut, key);
            assert.isFalse(entry.slow.late, key);
          }),
      });
      assert.strictEqual(verdict.runs, 4 * LEGS.length);
    }),
  60_000
);
