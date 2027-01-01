import { Buffer } from "node:buffer";
import * as fs from "node:fs";
import * as p from "node:path";
import { fileURLToPath } from "node:url";

import * as NodeServices from "@effect/platform-node/NodeServices";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as S from "effect/Schema";
import * as Sem from "effect/Semaphore";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import {
  capKilled,
  capMessage,
  guardCommand,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
  watchTree,
} from "../mem.ts";
import { stageInput } from "../staged-exec.ts";
import { decodeStrictUtf8 } from "../strict-utf8.ts";
import {
  type Call,
  err,
  escRe,
  ex,
  type Opt,
  rd,
  rm,
  rp,
  rpl,
  type SArr,
  sync,
  WITNESS_MEMORY_MAX_MIB,
  WitnessError,
  words,
} from "./core.ts";

const DRIVER = fileURLToPath(new URL("./driver.lean", import.meta.url));
const DRIVER_DIR = fileURLToPath(new URL("./driver", import.meta.url));
const DRIVER_MAIN_MARKER = "\ndef runMain ";

interface EmbeddedFile extends Blob {
  readonly name?: string;
}
declare const Bun:
  | {
      readonly embeddedFiles?: ReadonlyArray<EmbeddedFile>;
    }
  | undefined;

const embeddedAsset = (name: string): EmbeddedFile | undefined => {
  const files = typeof Bun !== "undefined" ? Bun.embeddedFiles : undefined;
  if (files === undefined) return undefined;
  for (const f of files) {
    if (
      f.name === name ||
      (f.name !== undefined && Str.endsWith(`/${name}`)(f.name))
    )
      return f;
  }
  return undefined;
};

const hasDiskDriver = () => !Str.includes("$bunfs")(DRIVER) && ex(DRIVER);

const readDriverAsset = (
  diskPath: string,
  assetName: string
): E.Effect<string, WitnessError> => {
  if (hasDiskDriver()) return sync(() => rd(diskPath));
  const emb = embeddedAsset(assetName);
  if (emb !== undefined)
    return E.tryPromise({
      try: async () =>
        decodeStrictUtf8(new Uint8Array(await emb.arrayBuffer())),
      catch: (e) => err(String(e)),
    });
  return sync(() => rd(diskPath));
};

const readDriverPart = (name: string): E.Effect<string, WitnessError> =>
  readDriverAsset(p.join(DRIVER_DIR, name), name);

const readDriver = (): E.Effect<string, WitnessError> =>
  E.gen(function* () {
    const core = yield* readDriverAsset(DRIVER, "driver.lean");
    const prelude = yield* readDriverPart("prelude.lean");
    const tactics = yield* readDriverPart("tactics.lean");
    const compare = yield* readDriverPart("compare.lean");
    const analyzeA = yield* readDriverPart("analyze-a.lean");
    const analyzeB = yield* readDriverPart("analyze-b.lean");
    const gate = yield* readDriverPart("gate.lean");
    const sections = Str.split(DRIVER_MAIN_MARKER)(core);
    if (sections.length !== 2)
      return yield* err("Malformed driver.lean anchor split");
    const transDepsPart = `${sections[0] ?? ""}\n`;
    const runMainPart = `def runMain ${sections[1] ?? ""}`;
    return A.join(
      [
        prelude,
        transDepsPart,
        tactics,
        compare,
        analyzeA,
        analyzeB,
        runMainPart,
        gate,
      ],
      ""
    );
  });

export const TC_RE = /^leanprover\/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?$/;
const byDescLen = Order.mapInput(Order.Number, (x: string) => -x.length);

export const memGuardOnce = E.runSync(
  E.cached(
    E.scoped(
      E.gen(function* () {
        const services = yield* Layer.build(NodeServices.layer);
        const s = Context.get(services, CPS.ChildProcessSpawner);
        const host = nodeProbeHost(process.env);
        const maxMiB = WITNESS_MEMORY_MAX_MIB;
        return yield* probeMemGuard({ run: spawnOk(s), host, maxMiB });
      })
    )
  )
);

const cleanDetail = (raw: string, redact: SArr) => {
  let text = rpl(/\r\n?/g, "\n")(raw);
  text = rpl(/PSW(?:_LP)?:[0-9a-f]+:[^\n]*/g, "<redacted>")(text);
  const dirs = A.sort(byDescLen)(
    A.dedupe(
      A.filter(
        A.flatMap(redact, (x) => (x ? [x, rp(x)] : [])),
        Boolean
      )
    )
  );
  for (const dir of dirs) {
    text = rpl(new RegExp(escRe(`${dir}${p.sep}`), "g"), "")(text);
    text = rpl(new RegExp(escRe(dir), "g"), "<stage>")(text);
  }
  return Str.slice(-1e3)(Str.trim(text));
};

type ExecErr = {
  readonly killed?: boolean | undefined;
  readonly signal?: string | null | undefined;
  readonly code?: string | number | null | undefined;
};

const formatExecError = (
  phase: string,
  timeoutMs: number,
  e: ExecErr,
  out: string,
  se: string,
  redact: SArr
) => {
  const maxBuf = e.code === "ERR_CHILD_PROCESS_STDIO_MAXBUFFER";
  const timedOut = Boolean(e.killed && !maxBuf);
  const sig = e.signal ?? "";
  let code = "";
  if (typeof e.code === "number") code = `exit ${String(e.code)}`;
  else if (typeof e.code === "string") code = e.code;
  const meta = [] as Array<string>;
  if (timedOut) {
    meta.push(`timed out after ${String(timeoutMs)}ms`);
    if (sig) meta.push(`signal ${sig}`);
  } else {
    if (code) meta.push(code);
    if (sig) meta.push(`signal ${sig}`);
  }
  const tag = meta.length > 0 ? `${phase}, ${A.join(meta, ", ")}` : phase;
  const [tSe, tOut] = [Str.trim(se), Str.trim(out)];
  const raw = tSe !== "" && tOut !== "" ? `${tSe}\n${tOut}` : tSe || tOut;
  const detail =
    cleanDetail(raw, redact) ||
    (maxBuf ? "stdout/stderr maxBuffer exceeded" : "");
  return detail !== ""
    ? `Lean failed (${tag}): ${detail}`
    : `Lean failed (${tag})`;
};

const MAX_BUFFER = 128_000_000;
export const EXEC_FD = 3;
export const DRIVER_FD = 4;

export interface Inputs {
  readonly executable: Uint8Array;
  readonly driver?: Uint8Array | undefined;
}

const exec = (
  [cmd0, args0]: Call,
  o: Opt,
  phase: string,
  si?: string,
  redact: SArr = [],
  staged?: Inputs
): E.Effect<string, WitnessError> =>
  E.scoped(
    E.gen(function* () {
      const services = yield* Layer.build(NodeServices.layer);
      const spawner = Context.get(services, CPS.ChildProcessSpawner);
      const stdin =
        si !== undefined ? Stream.encodeText(Stream.succeed(si)) : "ignore";
      const call = { cmd: cmd0, args: args0, env: o.env };
      const [cmd, args, env] = o.mem
        ? guardCommand({ guard: o.mem, ...call })
        : [cmd0, args0, o.env];
      const handle = yield* spawner.spawn(
        ChildProcess.make(cmd, [...args], {
          cwd: o.cwd,
          env,
          extendEnv: false,
          stdin,
          forceKillAfter: "1 second",
          ...(staged === undefined
            ? {}
            : {
                additionalFds: {
                  [`fd${EXEC_FD}`]: stageInput(staged.executable),
                  ...(staged.driver === undefined
                    ? {}
                    : {
                        [`fd${DRIVER_FD}`]: stageInput(staged.driver),
                      }),
                },
              }),
        })
      );
      const read = (st: typeof handle.stdout) =>
        E.suspend(() => {
          const chunks: Array<Uint8Array> = [];
          let total = 0;
          return Stream.runForEach(st, (chunk) => {
            total += chunk.byteLength;
            if (total > MAX_BUFFER)
              return E.fail(
                err(
                  formatExecError(
                    phase,
                    o.timeout,
                    { code: "ERR_CHILD_PROCESS_STDIO_MAXBUFFER" },
                    "",
                    "",
                    redact
                  )
                )
              );
            chunks.push(chunk);
            return E.void;
          }).pipe(
            E.flatMap(() =>
              E.try({
                try: () => decodeStrictUtf8(Buffer.concat(chunks)),
                catch: () => err(`Invalid UTF-8 in ${phase} output`),
              })
            )
          );
        });
      const work = E.all(
        [read(handle.stdout), read(handle.stderr), handle.exitStatus],
        { concurrency: "unbounded" }
      );
      const mem = o.mem;
      const [out, se, status] = yield* mem?.kind === "watchdog"
        ? E.raceFirst(
            work,
            watchTree({
              spawner,
              platform: process.platform,
              pid: Number(handle.pid),
              maxMiB: mem.maxMiB,
            }).pipe(
              E.mapError((m) =>
                err(
                  formatExecError(phase, o.timeout, {}, "", m.message, redact)
                )
              )
            )
          )
        : work;
      if (status._tag === "Exited" && Number(status.code) === 0) return out;
      const capSe =
        mem !== undefined && capKilled({ guard: mem, status })
          ? capMessage({ maxMiB: mem.maxMiB, detail: "systemd SIGKILL" })
          : se;
      const execErr: ExecErr =
        status._tag === "Exited"
          ? { code: Number(status.code) }
          : { signal: status.signal };
      return yield* err(
        formatExecError(phase, o.timeout, execErr, out, capSe, redact)
      );
    })
  ).pipe(
    E.timeout(Duration.millis(o.timeout)),
    E.mapError((e) => {
      if (S.is(WitnessError)(e)) return e;
      if (Cause.isTimeoutError(e))
        return err(
          formatExecError(phase, o.timeout, { killed: true }, "", "", redact)
        );
      return err(formatExecError(phase, o.timeout, {}, "", String(e), redact));
    }),
    Sem.withPermit(o.sem)
  );

export const MAC_ANC = words(
  `/ /dev /usr /System /Library /private\n  /private/var /private/var/db /private/etc`
);
export const MAC_BASE = `(version 1) (deny default) (deny network*) (deny process-info*)\n(allow process-info* (target self)) (allow process-fork) (allow signal (target self))\n(allow sysctl-read (sysctl-name-prefix "hw.") (sysctl-name-prefix "machdep.")\n  (sysctl-name-prefix "kern.os") (sysctl-name "kern.hostname") (sysctl-name "kern.maxproc")\n  (sysctl-name "kern.ngroups") (sysctl-name "kern.usrstack") (sysctl-name "kern.usrstack64")\n  (sysctl-name "kern.secure_kernel") (sysctl-name "vm.pagesize"))\n(allow file-write-data (literal "/dev/null") (literal "/dev/dtracehelper"))`;
export const BW_FLAGS = words(
  `--unshare-all --unshare-user --disable-userns\n  --cap-drop ALL --die-with-parent --new-session --proc /proc\n  --dev /dev --tmpfs /tmp --ro-bind /usr /usr`
);
export const BW_RO = words(
  `/lib /lib64 /bin /sbin /etc/ld.so.cache /etc/ld.so.conf\n  /etc/ld.so.conf.d /etc/localtime /etc/alternatives /sys/devices/system/cpu`
);

const isEexist = (e: unknown): boolean =>
  typeof e === "object" && e !== null && "code" in e && e.code === "EEXIST";

const acquireBinLock = (lock: string): E.Effect<boolean, WitnessError> =>
  E.try({
    try: () => {
      const fd = fs.openSync(lock, "wx");
      fs.closeSync(fd);
      return true;
    },
    catch: (e) =>
      isEexist(e) ? ({ _tag: "BinLockBusy" } as const) : err(String(e)),
  }).pipe(E.catchTag("BinLockBusy", () => E.succeed(false)));

const clearStaleLock = (lock: string, now: number): E.Effect<void> =>
  E.sync(() => {
    const st = fs.statSync(lock, { throwIfNoEntry: false });
    if (st !== undefined && now - st.mtimeMs > 300_000) rm(lock);
  });

export const runtimeExecOps = {
  acquireBinLock,
  clearStaleLock,
  exec,
  readDriver,
};
