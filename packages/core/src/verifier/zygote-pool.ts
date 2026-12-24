import { readFileSync, realpathSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, join, relative } from "node:path";

import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as Context from "effect/Context";
import * as SecureRandom from "effect/crypto/SecureRandom";
import * as WebCrypto from "effect/crypto/WebCrypto";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Queue from "effect/Queue";
import * as Ref from "effect/Ref";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Semaphore from "effect/Semaphore";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { sha256Digest, STANDARD_KERNEL_AXIOMS } from "../contract/index.ts";
import {
  guardCommand,
  type MemCapError,
  type MemGuard,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
  watchTree,
} from "../mem.ts";
import {
  bindAround,
  isBelow,
  readStagedExec,
  resolveStagedExec,
  stageArgs,
  type StagedExec,
  type StagedIdentity,
  stageInput,
} from "../staged-exec.ts";
import {
  KERNEL_PIN,
  LEAN_FORBIDDEN_WORDS,
  LEAN_INPUT_POLICY,
} from "./index.ts";

const axioms = Arr.join(
  Arr.map(STANDARD_KERNEL_AXIOMS, (a) => `\`${a}`),
  ", "
);
export const zygoteDriver = `import Lean
open Lean Elab
${LEAN_INPUT_POLICY}
private local instance : MonadEnv (ReaderT Environment IO) := ⟨read, fun _ => pure ()⟩

structure Request where
  nonce : String
  code : String
  probe : Bool
deriving FromJson

def reply (nonce status output : String) : IO Unit := do
  IO.println (toJson #[nonce, status, output]).compress
  (← IO.getStdout).flush

def evaluate (base : Environment) (req : Request) : IO Unit := do
  let ic := Parser.mkInputContext req.code "candidate.lean"
  let opts := Options.empty.setBool \`autoImplicit false |>.setBool \`relaxedAutoImplicit false |>.setBool \`warningAsError true |>.setBool \`Elab.async false
  let mut cs := Command.mkState base {} opts
  let mut ps : Parser.ModuleParserState := {}
  let mut messages : MessageLog := {}
  let mut count := 0
  repeat
    let (cmd, next, log) := Parser.parseCommand ic { env := cs.env, options := opts } ps {}
    cs := { cs with messages := log }
    if log.hasErrors || next.recovering then
      messages := messages ++ log
      ps := next
      break
    if cmd.isOfKind \`Lean.Parser.Command.eoi then break
    let decl := cmd.isOfKind \`Lean.Parser.Command.declaration &&
      [\`Lean.Parser.Command.definition, \`Lean.Parser.Command.theorem, \`Lean.Parser.Command.example, \`Lean.Parser.Command.abbrev].contains cmd[1].getKind
    unless decl || (req.probe && cmd.isOfKind \`Lean.Parser.Command.eval) do
      return ← reply req.nonce "escapeDetected" cmd.getKind.toString
    if let .error e ← (chk ic cmd {}).toBaseIO then
      return ← reply req.nonce "escapeDetected" (toString e)
    let cmd := if decl then cmd else cmd.setArg 1 (Syntax.mkCApp \`repr #[⟨cmd[1]⟩]).raw
    let ctx : Command.Context := { cmdPos := ps.pos, fileName := ic.fileName, fileMap := ic.fileMap, snap? := none, cancelTk? := none }
    match ← EIO.toIO' ((Command.elabCommandTopLevel cmd ctx).run cs) with
    | .error e => return ← reply req.nonce "reject" (← e.toMessageData.toString)
    | .ok (_, s) => cs := s
    messages := messages ++ cs.messages
    if cs.messages.hasErrors then break
    ps := next
    count := count + 1
  let msgs ← messages.toList.mapM fun m => m.data.toString
  let mut axs : List String := []
  for (c, _) in cs.env.constants.map₂.toList do
    for a in ← (collectAxioms (m := ReaderT Environment IO) c).run cs.env do
      unless ([${axioms}] : List Name).contains a do axs := s!"{c} depends on {a}" :: axs
  let bad := !axs.isEmpty || messages.toList.any fun m => m.severity == .error || m.severity == .warning
  let status := if count == 0 || bad || ps.recovering then "reject" else "ok"
  reply req.nonce status (String.intercalate "\\n" (msgs ++ axs))

def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := modules.toArray.map fun m => ({ module := m.toName } : Import)
  unsafe enableInitializersExecution
  let base ← importModules imports {} (loadExts := true) (leakEnv := true)
  reply "ready" "ok" Lean.versionString
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let req ← IO.ofExcept (Json.parse line >>= fromJson?)
    evaluate base req
`;

const limit = 1_048_576;
const words = Arr.map(
  [
    ...LEAN_FORBIDDEN_WORDS,
    ...Str.split(
      "axiom extern implemented_by macro elab initialize import",
      " "
    ),
  ],
  Str.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&")
);
const edge = "[\\p{L}\\p{N}_'!?]";
const forbidden = new RegExp(
  `[«»@\x60]|#eval!|(?<!${edge})(?:${Arr.join(words, "|")})(?!${edge})`,
  "u"
);
const screened = ({ code, probe = false }: ZygoteJob) =>
  code.length > limit ||
  forbidden.test(code) ||
  (!probe && /#eval/u.test(code));
const encode = S.encodeEffect(
  S.fromJsonString(
    S.Struct({ nonce: S.String, code: S.String, probe: S.Boolean })
  )
);
const parse = S.decodeEffect(
  S.fromJsonString(
    S.Tuple([
      S.String,
      S.Literals(["ok", "reject", "escapeDetected"]),
      S.String,
    ])
  ),
  { onExcessProperty: "error" }
);
type Fault = "timeout" | "memCap" | "crashed" | "escapeDetected";
class TimeoutFault extends S.TaggedError<
  TimeoutFault,
  { readonly brand: unique symbol }
>()("timeout", {}) {}
const faultTag = (e: Fault | TimeoutFault | MemCapError): Fault => {
  if (typeof e === "string") return e;
  return e._tag === "MemCapError" ? "memCap" : e._tag;
};
const crash = (): Fault => "crashed";
const timed = <A, E, R>(work: Effect.Effect<A, E, R>, ms: number) =>
  work.pipe(
    Effect.timeoutOrElse({
      duration: Duration.millis(ms),
      orElse: () => Effect.fail(TimeoutFault.make({})),
    })
  );

export interface Snapshot {
  readonly toolchainPin?: string;
  readonly imports?: readonly string[];
  readonly envEpoch?: number;
}
export interface ZygoteConfig extends Snapshot {
  readonly maxWorkers?: number;
  readonly threads?: number;
  readonly maxMiB?: number;
  readonly timeoutMs?: number;
}
export interface ZygoteJob extends Snapshot {
  readonly code: string;
  readonly probe?: boolean;
  readonly timeoutMs?: number;
}
export interface JobResult {
  readonly status: "ok" | "reject" | Fault;
  readonly output: string;
  readonly generation: number;
}

const snapshot = (s: Snapshot) => {
  const modules = ["Init", ...(s.imports ?? [])];
  const toolchain = s.toolchainPin ?? KERNEL_PIN.toolchain;
  const envEpoch = s.envEpoch ?? 0;
  const key = {
    toolchainHash: sha256Digest(toolchain),
    importDigest: sha256Digest(Arr.join(modules, "\n")),
    envEpoch,
  };
  const valid =
    toolchain === KERNEL_PIN.toolchain &&
    Number.isSafeInteger(envEpoch) &&
    envEpoch >= 0 &&
    Arr.every(modules, (m) =>
      /^(?:Init|Std)(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/u.test(m)
    );
  return {
    modules,
    valid,
    digest: sha256Digest(
      `${key.toolchainHash}:${key.importDigest}:${String(key.envEpoch)}`
    ),
  };
};
type Key = ReturnType<typeof snapshot>;
type Spawner = CPS.ChildProcessSpawner["Service"];

const elanHome = (e: NodeJS.ProcessEnv) =>
  e["ELAN_HOME"] ?? join(homedir(), ".elan");
const LEAN_FD = 5;
interface LeanTool {
  readonly root: string;
  readonly identity: StagedIdentity;
}
const resolveLean = (): Result.Result<LeanTool, Fault> => {
  const home = join(elanHome(process.env), dirname(KERNEL_PIN.elanBinDir));
  const root = Result.try(() => realpathSync(home));
  if (Result.isFailure(root)) return Result.fail(crash());
  const lean = resolveStagedExec(join(root.success, "bin", "lean"));
  if (
    Result.isFailure(lean) ||
    !isBelow({ root: root.success, path: lean.success.path })
  )
    return Result.fail(crash());
  const { path, sha256 } = lean.success;
  return Result.succeed({ root: root.success, identity: { path, sha256 } });
};
const command = (rt: Runtime, key: Key, lean: StagedExec) => {
  const { guard, threads } = rt;
  const { root } = rt.lean;
  const target = join("/lean", relative(root, lean.path));
  const flags =
    "--unshare-all --unshare-user --disable-userns --cap-drop ALL --die-with-parent --new-session --as-pid-1 --info-fd 4 --proc /proc --dev /dev --tmpfs /tmp --ro-bind /usr /usr --ro-bind-try /lib /lib --ro-bind-try /lib64 /lib64";
  const [cmd, args, env] = guardCommand({
    guard,
    cmd: "/usr/bin/bwrap",
    env: { PATH: "/usr/bin:/bin" },
    args: [
      ...Str.split(flags, " "),
      ...bindAround({
        root,
        target: "/lean",
        command: lean.path,
        bind: () => "--ro-bind",
      }),
      "--file",
      "3",
      "/worker.lean",
      "--chdir",
      "/tmp",
      "--clearenv",
      "--setenv",
      "LEAN_SYSROOT",
      "/lean",
      ...stageArgs({ fd: LEAN_FD, target }),
      "--",
      target,
      "-j",
      String(threads),
      "--run",
      "/worker.lean",
      ...key.modules,
    ],
  });
  return ChildProcess.make(cmd, [...args], {
    env,
    extendEnv: false,
    killSignal: "SIGKILL",
    stderr: "ignore",
    stdin: { stream: "pipe", endOnDone: false },
    additionalFds: {
      [`fd${LEAN_FD}`]: stageInput(lean.bytes),
      fd4: { type: "output" },
      fd3: { type: "input", stream: Stream.make(Buffer.from(zygoteDriver)) },
    },
  });
};

const readProc = (path: string) => {
  const res = Result.try(() => readFileSync(path, "utf8"));
  return Result.isSuccess(res) ? res.success : undefined;
};
const cgroupEvents = (pid: number) => {
  const cg = readProc(`/proc/${String(pid)}/cgroup`);
  const rel = cg === undefined ? undefined : /^\d*::(\/.*)$/mu.exec(cg)?.[1];
  return rel === undefined ? undefined : `/sys/fs/cgroup${rel}/memory.events`;
};
const readOomKill = (eventsPath: string | undefined) => {
  const text = eventsPath === undefined ? undefined : readProc(eventsPath);
  const hit =
    text === undefined ? undefined : /^oom_kill\s+(\d+)/mu.exec(text)?.[1];
  return hit === undefined ? undefined : Number.parseInt(hit, 10);
};
const listen = (
  h: CPS.ChildProcessHandle,
  guard: MemGuard,
  spawner: Spawner,
  pid: number,
  oomEvents: string | undefined,
  baseOom: number
) =>
  Effect.gen(function* () {
    const inbox = yield* Queue.bounded<string, Fault>(1);
    let pending = "";
    const decoder = new TextDecoder("utf-8", { fatal: true });
    const oomKilled = (status: CPS.ExitStatus) => {
      if (guard.kind !== "systemd") return false;
      const now = readOomKill(oomEvents);
      if (now !== undefined) return now > baseOom;
      return status._tag === "Signaled" && status.signal === "SIGKILL";
    };
    const read = h.stdout.pipe(
      Stream.runForEach((chunk) =>
        Effect.gen(function* () {
          pending += yield* Effect.try(() =>
            decoder.decode(chunk, { stream: true })
          );
          if (pending.length > limit) return yield* Effect.fail(crash());
          const at = Str.indexOf(pending, "\n");
          if (at._tag === "None") return;
          const end = at.value;
          if (
            end !== pending.length - 1 ||
            !Queue.offerUnsafe(inbox, Str.slice(pending, 0, end))
          )
            return yield* Effect.fail(crash());
          pending = "";
        })
      ),
      Effect.andThen(timed(h.exitStatus, 1000)),
      Effect.flatMap((status) =>
        Effect.fail<Fault>(oomKilled(status) ? "memCap" : "crashed")
      ),
      Effect.mapError((e): Fault => (e === "memCap" ? e : "crashed"))
    );
    const watch = watchTree({
      spawner,
      pid,
      platform: process.platform,
      maxMiB: guard.maxMiB,
    });
    const monitor =
      guard.kind === "watchdog" ? Effect.raceFirst(watch, read) : read;
    const faultRef = yield* Ref.make<Fault | undefined>(undefined);
    const failInbox = (e: Fault) =>
      Effect.gen(function* () {
        yield* Ref.update(faultRef, (prev) => prev ?? e);
        yield* Effect.result(Queue.clear(inbox));
        yield* Queue.fail(inbox, e);
      });
    yield* Effect.addFinalizer(() => failInbox("crashed"));
    yield* Effect.forkScoped(
      monitor.pipe(Effect.catch((e) => failInbox(faultTag(e))))
    );
    return (expected: string) =>
      Effect.gen(function* () {
        const before = yield* Ref.get(faultRef);
        if (before !== undefined) return yield* Effect.fail(before);
        const line = yield* Queue.take(inbox);
        const after = yield* Ref.get(faultRef);
        if (after !== undefined) return yield* Effect.fail(after);
        const [nonce, status, output] = yield* parse(line).pipe(
          Effect.mapError(crash)
        );
        if (nonce !== expected) return yield* Effect.fail(crash());
        return { status, output };
      });
  });

interface Runtime {
  readonly lean: LeanTool;
  readonly guard: MemGuard;
  readonly threads: number;
  readonly spawner: Spawner;
  readonly secureRandom: SecureRandom.SecureRandom["Service"];
}
const REAP_TIMEOUT_MS = 1000;
const REAP_POLL_MS = 10;
interface ProcStat {
  readonly state: string;
  readonly ppid: number;
  readonly startTime: string;
}
interface UnreapedWorker {
  readonly pid: number;
  readonly startTime: string | undefined;
  readonly handle: CPS.ChildProcessHandle;
}
const parseProcStat = (text: string): ProcStat | undefined => {
  const end = Str.lastIndexOf(text, ")");
  if (end._tag === "None") return undefined;
  const fields = Str.split(/\s+/u)(Str.trim(Str.slice(text, end.value + 1)));
  const state = fields[0];
  const ppid = Number.parseInt(fields[1] ?? "", 10);
  const startTime = fields[19];
  if (
    state === "" ||
    !Number.isSafeInteger(ppid) ||
    ppid < 0 ||
    startTime === undefined ||
    startTime === ""
  )
    return undefined;
  return { state, ppid, startTime };
};
const readProcStat = (pid: number) => {
  const raw = readProc(`/proc/${String(pid)}/stat`);
  return raw === undefined ? undefined : parseProcStat(raw);
};
const isOwnedByParent = (stat: ProcStat, parentPid: number) => {
  let cur: ProcStat | undefined = stat;
  for (let depth = 0; depth < 4 && cur !== undefined; depth += 1) {
    if (cur.ppid === parentPid) return true;
    if (cur.ppid <= 1) return false;
    cur = readProcStat(cur.ppid);
  }
  return false;
};
const readOwnedAlive = (pid: number, startTime: string) => {
  const stat = readProcStat(pid);
  if (stat === undefined || stat.startTime !== startTime) return undefined;
  return stat.state !== "Z" && stat.state !== "X" && stat.state !== "x";
};
const pollChildReap = (
  pid: number,
  startTime: string,
  deadline: number
): Effect.Effect<boolean> =>
  Effect.gen(function* () {
    if (readOwnedAlive(pid, startTime) !== true) return true;
    Result.try(() => process.kill(pid, "SIGKILL"));
    const left = deadline - (yield* Clock.currentTimeMillis);
    if (left <= 0) return false;
    yield* Effect.sleep(Duration.millis(Math.min(REAP_POLL_MS, left)));
    return yield* pollChildReap(pid, startTime, deadline);
  });
const reapWorker = (target: UnreapedWorker) =>
  Effect.gen(function* () {
    const deadline = (yield* Clock.currentTimeMillis) + REAP_TIMEOUT_MS;
    const remaining = Effect.map(Clock.currentTimeMillis, (now) =>
      Math.max(0, deadline - now)
    );
    const childAlive =
      target.startTime !== undefined
        ? readOwnedAlive(target.pid, target.startTime)
        : undefined;
    if (childAlive === true)
      Result.try(() => process.kill(target.pid, "SIGKILL"));
    let handleExited = false;
    if (childAlive === true) {
      const graceMs = Math.floor((yield* remaining) / 2);
      if (graceMs > 0) {
        const waited = yield* timed(target.handle.exitStatus, graceMs).pipe(
          Effect.result
        );
        handleExited = Result.isSuccess(waited);
      }
    }
    if (!handleExited) {
      const killMs = yield* remaining;
      if (killMs > 0)
        yield* timed(
          target.handle.kill({ killSignal: "SIGKILL" }),
          killMs
        ).pipe(Effect.result);
      const left = yield* remaining;
      if (left > 0) {
        const waited = yield* timed(target.handle.exitStatus, left).pipe(
          Effect.result
        );
        handleExited = Result.isSuccess(waited);
      } else {
        const running = yield* target.handle.isRunning.pipe(
          Effect.orElseSucceed(() => true)
        );
        handleExited = !running;
      }
    }
    const leftForChild = yield* remaining;
    const childExited =
      target.startTime === undefined
        ? true
        : yield* pollChildReap(
            target.pid,
            target.startTime,
            (yield* Clock.currentTimeMillis) + leftForChild
          );
    return handleExited && childExited;
  });

const boot = (
  rt: Runtime,
  key: Key,
  onUnreaped?: (target: UnreapedWorker) => void
) =>
  Effect.gen(function* () {
    const lean = yield* Effect.fromResult(
      readStagedExec(rt.lean.identity)
    ).pipe(Effect.mapError(crash));
    const h = yield* rt.spawner
      .spawn(command(rt, key, lean))
      .pipe(Effect.mapError(crash));
    const info = yield* h
      .getOutputFd(4)
      .pipe(Stream.decodeText, Stream.mkString, Effect.mapError(crash));
    const meta = yield* S.decodeEffect(
      S.fromJsonString(S.Struct({ "child-pid": S.Int }))
    )(info).pipe(Effect.mapError(crash));
    const pid = meta["child-pid"];
    if (pid <= 1) return yield* Effect.fail(crash());
    const initialStat = readProcStat(pid);
    const startTime =
      initialStat !== undefined && isOwnedByParent(initialStat, h.pid)
        ? initialStat.startTime
        : undefined;
    yield* Effect.addFinalizer(() =>
      Effect.gen(function* () {
        const target: UnreapedWorker = { pid, startTime, handle: h };
        const reaped = yield* reapWorker(target);
        if (!reaped) {
          yield* h.unref.pipe(Effect.result);
          if (onUnreaped !== undefined) onUnreaped(target);
        }
      })
    );
    const oomEvents = cgroupEvents(pid);
    const baseOom = readOomKill(oomEvents) ?? 0;
    const receive = yield* listen(
      h,
      rt.guard,
      rt.spawner,
      pid,
      oomEvents,
      baseOom
    );
    const ready = yield* receive("ready");
    if (ready.status !== "ok" || ready.output !== KERNEL_PIN.version)
      return yield* Effect.fail(crash());
    const send = ({ code, probe = false }: ZygoteJob) =>
      Effect.gen(function* () {
        if (!(yield* h.isRunning.pipe(Effect.mapError(crash))))
          return yield* Effect.fail(crash());
        const nonce = yield* rt.secureRandom.uuidV4();
        const line = yield* encode({ nonce, code, probe }).pipe(
          Effect.mapError(crash)
        );
        yield* Stream.make(Buffer.from(`${line}\n`)).pipe(
          Stream.run(h.stdin),
          Effect.mapError(crash)
        );
        const reply = yield* receive(nonce);
        if (reply.status === "escapeDetected")
          return yield* Effect.fail<Fault>(reply.status);
        return reply;
      });
    return { send, pid, digest: key.digest };
  });

interface Slot {
  generation: number;
  scope?: Scope.Closeable;
  worker?: Effect.Success<ReturnType<typeof boot>>;
  unreaped?: UnreapedWorker;
}
const retire = (slot: Slot) =>
  Effect.gen(function* () {
    const prevUnreaped = slot.unreaped;
    if (slot.scope) yield* Scope.close(slot.scope, Exit.void);
    delete slot.scope;
    delete slot.worker;
    if (slot.unreaped !== undefined && slot.unreaped !== prevUnreaped)
      return false;
    if (slot.unreaped !== undefined) {
      const reaped = yield* reapWorker(slot.unreaped);
      if (!reaped) return false;
      delete slot.unreaped;
    }
    return true;
  });
const positive = (n: number) => Number.isSafeInteger(n) && n > 0;

const millisSince = (start: bigint): Effect.Effect<number> =>
  Effect.map(Clock.monotonicTimeNanos, (now) => Number(now - start) / 1e6);

export const makeZygotePool = (config: ZygoteConfig = {}) =>
  Effect.gen(function* () {
    const {
      maxWorkers = 1,
      threads = 1,
      maxMiB = 4096,
      timeoutMs = 15000,
    } = config;
    const initial = snapshot(config);
    if (
      !initial.valid ||
      !Arr.every([maxWorkers, threads, maxMiB, timeoutMs], positive) ||
      threads > 8 ||
      maxWorkers > 64
    )
      return yield* Effect.fail(crash());
    const lean = yield* Effect.fromResult(resolveLean());
    const scope = yield* Effect.scope;
    const spawner = yield* CPS.ChildProcessSpawner;
    const webCrypto = yield* WebCrypto.WebCrypto;
    const secureRandom = SecureRandom.make((size) =>
      webCrypto.getRandomValues(new Uint8Array(size))
    );
    const guard = yield* probeMemGuard({
      run: spawnOk(spawner),
      host: nodeProbeHost(process.env),
      maxMiB,
    });
    const gate = yield* Semaphore.make(maxWorkers);
    const serial = yield* Ref.make(0);
    const slots = Arr.makeBy(maxWorkers, (): Slot => ({ generation: 0 }));
    yield* Effect.addFinalizer(() =>
      Effect.sync(() => {
        for (const s of slots) {
          delete s.scope;
          delete s.worker;
          delete s.unreaped;
        }
      })
    );
    const idle = yield* Queue.bounded<Slot>(maxWorkers);
    yield* Queue.offerAll(idle, slots);
    let coldBootMs = 0,
      warmJobs = 0,
      respawns = 0,
      poisonedWorkers = 0;
    let snapshotKeyDigest = initial.digest;
    const samples: Array<number> = [];
    const scopeClosed = () => scope.state._tag === "Closed";
    const ensure = (slot: Slot, key: Key, onRetireFailed?: () => void) =>
      Effect.gen(function* () {
        if (scopeClosed()) return yield* Effect.fail(crash());
        if (slot.worker?.digest === key.digest) return slot.worker;
        if (!(yield* retire(slot))) {
          if (onRetireFailed !== undefined) onRetireFailed();
          return yield* Effect.fail(crash());
        }
        if (scopeClosed()) return yield* Effect.fail(crash());
        const start = yield* Clock.monotonicTimeNanos;
        slot.scope = yield* Scope.fork(scope, "sequential");
        const worker = yield* Scope.provide(
          boot(
            { lean, guard, threads, spawner, secureRandom },
            key,
            (target) => {
              slot.unreaped = target;
            }
          ),
          slot.scope
        );
        if (scopeClosed()) {
          yield* retire(slot);
          return yield* Effect.fail(crash());
        }
        if (slot.generation > 0) respawns += 1;
        slot.generation = yield* Ref.updateAndGet(serial, Num.increment);
        slot.worker = worker;
        if (slot.generation === 1) coldBootMs = yield* millisSince(start);
        return worker;
      });
    yield* Effect.forEach(
      slots,
      (slot) =>
        timed(ensure(slot, initial), 30000).pipe(Effect.mapError(faultTag)),
      { discard: true, concurrency: maxWorkers }
    ).pipe(
      Effect.onError(() =>
        Effect.forEach(slots, retire, {
          discard: true,
          concurrency: maxWorkers,
        })
      )
    );
    const run = (job: ZygoteJob): Effect.Effect<JobResult> =>
      Effect.suspend(() => {
        const ms = job.timeoutMs ?? timeoutMs;
        const key = snapshot({ ...config, ...job });
        let generation = 0;
        let retireFailed = false;
        const work = gate.withPermits(1)(
          Effect.acquireUseRelease(
            Queue.take(idle),
            (slot) =>
              Effect.gen(function* () {
                const worker = yield* ensure(slot, key, () => {
                  retireFailed = true;
                });
                generation = slot.generation;
                const start = yield* Clock.monotonicTimeNanos;
                const result = yield* worker.send(job);
                samples[warmJobs % 1024] = yield* millisSince(start);
                warmJobs += 1;
                snapshotKeyDigest = worker.digest;
                return { ...result, generation };
              }),
            (slot, exit) =>
              Effect.gen(function* () {
                if (Exit.isFailure(exit)) {
                  if (slot.worker) poisonedWorkers += 1;
                  if (!retireFailed) yield* retire(slot);
                }
                yield* Queue.offer(idle, slot);
              })
          )
        );
        const early: ReadonlyArray<readonly [boolean, Fault]> = [
          [!key.valid, "crashed"],
          [screened(job), "escapeDetected"],
          [!positive(ms), "timeout"],
        ];
        const fault = Arr.findFirst(early, ([hit]) => hit);
        return (
          fault._tag === "Some" ? Effect.fail(fault.value[1]) : timed(work, ms)
        ).pipe(
          Effect.catch((status) =>
            Effect.succeed({ status: faultTag(status), output: "", generation })
          )
        );
      });
    const telemetry = Effect.sync(() => ({
      coldBootMs,
      warmJobs,
      warmP50Ms:
        Arr.sort(samples, Order.Number)[Math.floor((samples.length - 1) / 2)] ??
        0,
      respawns,
      poisonedWorkers,
      snapshotKeyDigest,
      pids: Arr.flatMap(slots, (s) => {
        const activePid = s.worker?.pid ?? s.unreaped?.pid;
        return activePid === undefined ? [] : [activePid];
      }),
    }));
    return { run, telemetry };
  });
export class ZygotePool extends Context.Service<
  ZygotePool,
  Effect.Success<ReturnType<typeof makeZygotePool>>
>()("@proofseam/core/verifier/zygote-pool/ZygotePool") {}
export const zygotePoolLayer = (config: ZygoteConfig = {}) =>
  Layer.effect(ZygotePool, makeZygotePool(config));
