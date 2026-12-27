import { accessSync, constants, readdirSync, statSync } from "node:fs";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import { ChildProcess } from "effect/process";
import type * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { readUtf8Strict } from "./strict-utf8.ts";

type Spawner = CPS.ChildProcessSpawner["Service"];
type Env = Readonly<Record<string, string>>;
type Args = ReadonlyArray<string>;
export type MemGuard =
  | {
      readonly kind: "systemd";
      readonly bin: string;
      readonly maxMiB: number;
      readonly env: Env;
    }
  | { readonly kind: "watchdog"; readonly maxMiB: number };
export type RunOutcome = "ok" | "killed" | "failed";
export type RunOk = (
  cmd: string,
  args: Args,
  env: Env
) => Effect.Effect<RunOutcome>;
export interface ProbeHost {
  readonly platform: NodeJS.Platform;
  readonly env: Readonly<Record<string, string | undefined>>;
  readonly probeBin: string;
  readonly isExec: (path: string) => boolean;
}
export interface MemProbe {
  readonly run: RunOk;
  readonly host: ProbeHost;
  readonly maxMiB: number;
}
export interface GuardedCommand {
  readonly guard: MemGuard;
  readonly cmd: string;
  readonly args: Args;
  readonly env: Env;
}
export interface TreeWatch {
  readonly spawner: Spawner;
  readonly platform: NodeJS.Platform;
  readonly pid: number;
  readonly maxMiB: number;
}
interface ProcTree {
  readonly rows: ReadonlyArray<ProcRow>;
  readonly root: number;
}
export type ProcRow = readonly [number, number, number];

export const PROBE_MIB = 32;
const MEM_CAP_TAG = "memory cap";
const WATCH_MS = 250;
const PROBE_JS = `Buffer.alloc(${String(PROBE_MIB * 4)} * 1048576, 1)`;
const SCOPE_KEYS = ["XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"] as const;
const SYSTEMD_RUN = ["/usr/bin/systemd-run", "/bin/systemd-run"] as const;

const scopeArgs = (maxMiB: number, cmd: string, args: Args) => [
  "--user",
  "--scope",
  "--quiet",
  "--collect",
  "-p",
  `MemoryMax=${String(maxMiB)}M`,
  "-p",
  "MemorySwapMax=0",
  "-p",
  "OOMPolicy=kill",
  "--",
  cmd,
  ...args,
];
const isExecFile = (p: string) =>
  statSync(p, { throwIfNoEntry: false })?.isFile() === true &&
  Result.isSuccess(Result.try(() => accessSync(p, constants.X_OK)));

export const nodeProbeHost = (env: NodeJS.ProcessEnv): ProbeHost => ({
  platform: process.platform,
  env,
  probeBin: process.execPath,
  isExec: isExecFile,
});

export const probeMemGuard = ({ run, host: h, maxMiB }: MemProbe) =>
  Effect.gen(function* () {
    const wd: MemGuard = { kind: "watchdog", maxMiB };
    if (h.platform !== "linux") return wd;
    const found = Arr.findFirst(SYSTEMD_RUN, (b) => h.isExec(b));
    if (found._tag === "None") return wd;
    const bin = found.value;
    const env: Record<string, string> = {};
    for (const k of SCOPE_KEYS) {
      const v = h.env[k];
      if (v !== undefined && v !== "") env[k] = v;
    }
    const pe = { ...env, PATH: "/usr/bin:/bin" };
    const ok = h.isExec("/usr/bin/true") ? "/usr/bin/true" : "/bin/true";
    const alloc = ["-e", PROBE_JS];
    const control = yield* run(bin, scopeArgs(PROBE_MIB, ok, []), pe);
    if (control !== "ok") return wd;
    const free = yield* run(h.probeBin, alloc, pe);
    if (free !== "ok") return wd;
    const capArgs = scopeArgs(PROBE_MIB, h.probeBin, alloc);
    const capped = yield* run(bin, capArgs, pe);
    if (capped !== "killed") return wd;
    const g: MemGuard = { kind: "systemd", bin, maxMiB, env };
    return g;
  });

const outcomeOf = (st: CPS.ExitStatus): RunOutcome => {
  if (st._tag === "Signaled")
    return st.signal === "SIGKILL" ? "killed" : "failed";
  const code = Number(st.code);
  if (code === 0) return "ok";
  return code === 137 ? "killed" : "failed";
};
export const spawnOk =
  (s: Spawner): RunOk =>
  (cmd, args, env) =>
    Effect.scoped(
      Effect.flatMap(
        s.spawn(
          ChildProcess.make(cmd, [...args], {
            env,
            extendEnv: false,
            stdin: "ignore",
            stdout: "ignore",
            stderr: "ignore",
          })
        ),
        (h) => h.exitStatus
      )
    ).pipe(
      Effect.map(outcomeOf),
      Effect.timeout(Duration.seconds(15)),
      Effect.orElseSucceed((): RunOutcome => "failed")
    );

export const guardCommand = ({
  guard: g,
  cmd,
  args,
  env,
}: GuardedCommand): readonly [string, Args, Env] =>
  g.kind === "systemd"
    ? [g.bin, scopeArgs(g.maxMiB, cmd, args), { ...env, ...g.env }]
    : [cmd, args, env];

const walkTree = ({ rows, root }: ProcTree) => {
  const kids = new Map<number, Array<number>>();
  const rss = new Map<number, number>();
  for (const [pid, ppid, kib] of rows) {
    rss.set(pid, kib);
    const a = kids.get(ppid);
    if (a === undefined) kids.set(ppid, [pid]);
    else a.push(pid);
  }
  const [seen, q] = [new Set<number>(), [root]];
  let kib = 0;
  for (let i = 0; i < q.length; i += 1) {
    const p = q[i] ?? -1;
    if (seen.has(p)) continue;
    seen.add(p);
    kib += rss.get(p) ?? 0;
    for (const c of kids.get(p) ?? []) q.push(c);
  }
  return { pids: [...seen], kib };
};
export const treeRssKiB = (t: ProcTree) => walkTree(t).kib;
export const treePids = (t: ProcTree): ReadonlyArray<number> =>
  walkTree(t).pids;

const toInt = (x: string | undefined) => {
  const n = Number.parseInt(x ?? "", 10);
  return Number.isSafeInteger(n) ? n : -1;
};
export const parsePsRows = (out: string): Array<ProcRow> => {
  const rows: Array<ProcRow> = [];
  for (const line of Str.split("\n")(out)) {
    const [a, b, c] = Str.split(/\s+/)(Str.trim(line));
    const r: ProcRow = [toInt(a), toInt(b), toInt(c)];
    if (r[0] >= 0 && r[1] >= 0 && r[2] >= 0) rows.push(r);
  }
  return rows;
};
export const parseProcStatus = (text: string) => {
  const pid = toInt(/^Pid:[ \t]+(\d+)$/m.exec(text)?.[1]);
  const ppid = toInt(/^PPid:[ \t]+(\d+)$/m.exec(text)?.[1]);
  const rss = /^VmRSS:/m.test(text)
    ? toInt(/^VmRSS:[ \t]+(\d+)[ \t]+kB$/m.exec(text)?.[1])
    : 0;
  if (pid < 0 || ppid < 0 || rss < 0) return undefined;
  const row: ProcRow = [pid, ppid, rss];
  return row;
};
const snapshotError = (cause: unknown) =>
  MemCapError.make({ message: `Cannot read process memory: ${String(cause)}` });
export const readProcRows = (root: string) =>
  Effect.try({
    try: () => {
      const rows: Array<ProcRow> = [];
      for (const d of readdirSync(root)) {
        if (!/^\d+$/.test(d)) continue;
        const file = `${root}/${d}/status`;
        let text: string;
        try {
          text = readUtf8Strict(file);
        } catch (error) {
          if (
            error instanceof Error &&
            "code" in error &&
            (error.code === "ENOENT" || error.code === "ESRCH")
          )
            continue;
          throw error;
        }
        const row = parseProcStatus(text);
        if (row === undefined || row[0] !== Number(d))
          throw new Error(`Malformed status: ${file}`);
        rows.push(row);
      }
      return rows;
    },
    catch: snapshotError,
  });
const psRows = (s: Spawner) =>
  Effect.scoped(
    Effect.gen(function* () {
      const cmd = ChildProcess.make(
        "/bin/ps",
        ["-A", "-o", "pid=,ppid=,rss="],
        {
          env: { PATH: "/usr/bin:/bin" },
          extendEnv: false,
          stdin: "ignore",
        }
      );
      const h = yield* s.spawn(cmd);
      const out = yield* h.stdout.pipe(Stream.decodeText, Stream.mkString);
      return parsePsRows(out);
    })
  ).pipe(Effect.timeout(Duration.seconds(5)));
const readRows = (s: Spawner, platform: NodeJS.Platform) =>
  platform === "linux"
    ? readProcRows("/proc")
    : Effect.mapError(psRows(s), snapshotError);

const signalAll = (pids: ReadonlyArray<number>, sig: NodeJS.Signals) => {
  for (const p of pids)
    if (p > 1 && p !== process.pid) Result.try(() => process.kill(p, sig));
};
const KILL_ROUNDS = 4;
interface KillStep {
  readonly spawner: Spawner;
  readonly platform: NodeJS.Platform;
  readonly hit: Set<number>;
  readonly left: number;
}
const stopTree = (k: KillStep): Effect.Effect<void, MemCapError> =>
  k.left <= 0
    ? Effect.void
    : Effect.flatMap(readRows(k.spawner, k.platform), (rows) => {
        const all = Arr.flatMap([...k.hit], (root) => treePids({ rows, root }));
        const fresh = Arr.filter(all, (p) => !k.hit.has(p));
        if (fresh.length === 0) return Effect.void;
        for (const p of fresh) k.hit.add(p);
        signalAll(fresh, "SIGSTOP");
        return stopTree({ ...k, left: k.left - 1 });
      });
interface KillSeed {
  readonly spawner: Spawner;
  readonly platform: NodeJS.Platform;
  readonly seed: ReadonlyArray<number>;
}
const killTree = (w: KillSeed): Effect.Effect<void, MemCapError> => {
  const hit = new Set<number>(w.seed);
  const step = { ...w, hit, left: KILL_ROUNDS };
  return Effect.ensuring(
    Effect.andThen(
      Effect.sync(() => signalAll(w.seed, "SIGSTOP")),
      stopTree(step)
    ),
    Effect.sync(() => signalAll([...hit], "SIGKILL"))
  );
};
export interface CapNote {
  readonly maxMiB: number;
  readonly detail: string;
}
export const capMessage = ({ maxMiB, detail }: CapNote) =>
  `${MEM_CAP_TAG} ${String(maxMiB)} MiB exceeded (${detail})`;
export class MemCapError extends Schema.TaggedError<
  MemCapError,
  { readonly brand: unique symbol }
>()("MemCapError", { message: Schema.String }) {}
export const memCapError = (n: CapNote) =>
  MemCapError.make({ message: capMessage(n) });
export interface CapExit {
  readonly guard: MemGuard | undefined;
  readonly status: CPS.ExitStatus;
}
export const capKilled = ({ guard, status }: CapExit) =>
  guard?.kind === "systemd" && outcomeOf(status) === "killed";

export const watchTree = ({
  spawner,
  platform,
  pid,
  maxMiB,
}: TreeWatch): Effect.Effect<never, MemCapError> => {
  const check = Effect.flatMap(readRows(spawner, platform), (rows) => {
    const { kib, pids } = walkTree({ rows, root: pid });
    if (kib <= maxMiB * 1024) return Effect.void;
    const detail = `rss ${String(Math.ceil(kib / 1024))} MiB`;
    return Effect.andThen(
      killTree({ spawner, platform, seed: pids }),
      Effect.fail(memCapError({ maxMiB, detail }))
    );
  });
  return Effect.forever(
    Effect.andThen(Effect.sleep(Duration.millis(WATCH_MS)), check)
  );
};
