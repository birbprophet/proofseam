import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Result from "effect/Result";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import type { PackedStage } from "../../staged-exec.ts";
import {
  hostOps,
  LEGS,
  ORIGINAL,
  TAMPERED,
  unpack,
  withRoot,
} from "../../staged-harness.fake.ts";

export const { write, swapOnceStarted, assertDetached, withLeg } = hostOps;

export const withFileCopySource = <A, E, R>(i: {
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

export const marker = (tag: string) => `#!/bin/sh\n: > ran\necho ${tag}\n`;

export const FRESH = {
  intact: ORIGINAL,
  "identical-replacement": ORIGINAL,
  "rename-swap": ORIGINAL,
  "in-place-same-size": TAMPERED,
  "symlink-to-identical": ORIGINAL,
  directory: undefined,
  "non-executable": undefined,
  missing: undefined,
} as const;

export const PINNED = {
  ...FRESH,
  "rename-swap": undefined,
  "in-place-same-size": undefined,
  "symlink-to-identical": undefined,
} as const;

export const LOOKUPS = {
  absolute: (root: string) => ({ cmd: path.join(root, "bin", "tool") }),
  relative: () => ({ cmd: "../bin/tool" }),
  searched: (root: string) => ({
    cmd: "tool",
    env: { PATH: `${root}/none:${root}/decoy:../bin:/usr/bin:/bin` },
  }),
  linked: (root: string) => ({ cmd: path.join(root, "alias") }),
} as const;

export const REPORT = `printf '%s\\n' "$0"
pwd -P
cat ../cold-1/data
echo made > made
if echo x 2>/dev/null > ../fresh; then echo open; else echo sealed; fi
if echo x 2>/dev/null > /dev/null; then echo dev; fi
exit 7`;

export const settled = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));

export const HEADER = new Uint8Array([0x7f, 0x45, 0x4c, 0x46]);

export const TARGETS = {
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

export const FILL_GATE = ["--chmod", "0500", "/.proofseam-fill/done"];

export const ungated = (args: ReadonlyArray<string>) => {
  const at = args.indexOf("--ro-bind-data") + 3;
  const gated =
    Arr.join(args.slice(at, at + 3), " ") === Arr.join(FILL_GATE, " ");
  return gated ? [...args.slice(0, at), ...args.slice(at + 3)] : args;
};

export const linkedPaths = (stage: PackedStage) => {
  const args = unpack(stage);
  return [
    ...Arr.map(stage.links, (op) => op[2] ?? ""),
    ...Arr.flatMap(Arr.fromIterable(args.entries()), ([at, arg]) =>
      arg === "--symlink" ? [args[at + 2] ?? ""] : []
    ),
  ];
};

export const BWRAP_CAP = 9000;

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

export const CROWDED = `printf '%s\\n' "$0"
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

export const BROKEN = {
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

export const BROKEN_KEYS = [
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

export const lostSibling = (stderr: string) =>
  MOUNT_LOSS.exec(stderr)?.groups?.["lost"];

const PATH_LIMIT = 4095;

export const deepSibling = (root: string) => {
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

export const UNSTARTED = {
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

export const FORKED = '{ "child-pid": 7, "mnt-namespace": 4026532183 }\n';

export const STATUSES = {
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

export const FIELDS = {
  child: '"child-pid": 7',
  exit: '"exit-code": 0',
  "other exit": '"exit-code": 1',
  "escaped exit": '"exit\\u002dcode": 0',
  namespace: '"mnt-namespace": 3',
  unknown: '"started": 1',
} as const;

export const FIELD_KEYS = [
  "child",
  "exit",
  "other exit",
  "escaped exit",
  "namespace",
  "unknown",
] as const satisfies ReadonlyArray<keyof typeof FIELDS>;

export const LEXEMES = {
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

const observeFd3 = (
  options: ChildProcess.CommandOptions,
  onBytes: (n: number) => void
): ChildProcess.CommandOptions => {
  const fd3 = options.additionalFds?.["fd3"];
  if (
    fd3 === undefined ||
    typeof fd3 === "number" ||
    fd3.type !== "input" ||
    fd3.stream === undefined
  )
    return options;
  return {
    ...options,
    additionalFds: {
      ...options.additionalFds,
      fd3: {
        ...fd3,
        stream: Stream.tap(fd3.stream, (part) =>
          Effect.sync(() => {
            onBytes(part.byteLength);
          })
        ),
      },
    },
  };
};

const withObservedFd3 = (
  cmd: ChildProcess.Command,
  shim: string | undefined,
  onBytes: (n: number) => void
): ChildProcess.Command => {
  if (cmd._tag !== "StandardCommand") return cmd;
  const options = observeFd3(cmd.options, onBytes);
  return shim === undefined
    ? ChildProcess.make(cmd.command, [...cmd.args], options)
    : ChildProcess.make(
        "/bin/sh",
        ["-c", shim, cmd.command, ...cmd.args],
        options
      );
};

const spawnedWith = <A, E>(
  use: Effect.Effect<A, E, ChildProcessSpawner.ChildProcessSpawner>,
  script: (launch: number) => string | undefined
) =>
  Effect.gen(function* () {
    const real = yield* ChildProcessSpawner.ChildProcessSpawner;
    const printed: Array<string> = [];
    const released: Array<number> = [];
    const launched = () =>
      Arr.filter(printed, (text) => lostSibling(text) === undefined).length;
    const out = yield* Effect.result(use).pipe(
      Effect.provideService(
        ChildProcessSpawner.ChildProcessSpawner,
        ChildProcessSpawner.make((cmd) => {
          const at = printed.push("") - 1;
          released.push(0);
          const next = withObservedFd3(cmd, script(launched()), (n) => {
            released[at] = (released[at] ?? 0) + n;
          });
          return real.spawn(next).pipe(
            Effect.map((h) =>
              ChildProcessSpawner.makeHandle({
                ...h,
                stderr: Stream.tap(h.stderr, (part) =>
                  Effect.sync(() => {
                    printed[at] += new TextDecoder("utf-8", {
                      fatal: true,
                    }).decode(part);
                  })
                ),
              })
            )
          );
        })
      )
    );
    const kept = Arr.filter(
      Arr.fromIterable(printed.entries()),
      ([, text]) => lostSibling(text) === undefined
    );
    return {
      out,
      launches: kept.length,
      printed,
      released: Arr.map(kept, ([at]) => released[at] ?? 0),
    };
  }).pipe(Effect.provide(NodeServices.layer));

export const FORK_ONLY = `echo '{ "child-pid": '$$' }' >&6; exit 1`;

const rewritten = (rest: string) =>
  `exec 7>&1; "$0" "$@" 6>&1 1>&7 | { exec 5>&-; read -r line; echo "$line" >&6; if read -r line; then ${rest}; fi; } & exec 5>&-; wait`;

export const SHIMS = {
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

export const SHIM_KEYS = [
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

export const ONCE = `#!/bin/sh\necho ran >> ran\necho ${ORIGINAL}\n`;

export const ranTimes = (cwd: string) => {
  const file = path.join(cwd, "ran");
  return fs.existsSync(file)
    ? new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file))
    : "";
};

export const STAGED = Arr.filter(LEGS, (leg) => leg === "staged");

export const CHURN = `const fs = require("node:fs");
const dirs = Array.from({ length: 2 }, (_, n) => process.argv[1] + "/lane-" + n);
for (;;) {
  for (const dir of dirs) fs.mkdirSync(dir);
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 1);
  for (const dir of dirs) fs.rmdirSync(dir);
}`;

export const LAUNCH_CAP = 1000;

export const procStagingOps = {
  after,
  crowd,
  reports,
  spawnedWith,
  upTo,
  withRoots,
};
