import { createHash, randomBytes } from "node:crypto";
import * as fs from "node:fs";
import { homedir } from "node:os";
import * as p from "node:path";

import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import type * as Sem from "effect/Semaphore";
import * as Str from "effect/String";

import type { MemGuard } from "../mem.ts";
import { MIN_ENV, sandboxEnvironment } from "../sandbox-env.ts";
import {
  bindAround,
  isBelow,
  pinnedIdentity,
  readPinnedExec,
  refuseExec,
  resolveStagedExec,
  stageArgs,
  type StagedExec,
  type StagedExecError,
} from "../staged-exec.ts";
import {
  type Call,
  dedupeP,
  type Env,
  err,
  ex,
  inPath,
  isD,
  isRec,
  j,
  type LakeInfo,
  leanThreadArgs,
  pK,
  rd,
  rm,
  rp,
  rpl,
  type SArr,
  type SbX,
  sync,
  sysBad,
  WitnessError,
  words,
  wr,
} from "./core.ts";
import {
  BW_FLAGS,
  BW_RO,
  byDescLen,
  DRIVER_FD,
  EXEC_FD,
  type Inputs,
  MAC_ANC,
  MAC_BASE,
  runtimeExecOps,
  TC_RE,
} from "./runtime-exec.ts";
import { lkSt, runtimeLakeOps } from "./runtime-lake.ts";

export { memGuardOnce } from "./runtime-exec.ts";

const { acquireBinLock, clearStaleLock, exec, readDriver } = runtimeExecOps;
const { buildLakeMeta, ownerOf, validDep } = runtimeLakeOps;

export const mkEnv = ({
  src,
  root,
}: {
  readonly src: NodeJS.ProcessEnv;
  readonly root?: string | undefined;
}) => {
  const [home, tf] = [homedir(), root ? j(root, "lean-toolchain") : ""];
  const eh = src.ELAN_HOME ?? j(home, ".elan");
  const dft = src.ELAN_TOOLCHAIN ?? "leanprover/lean4:v4.36.0";
  const tc = tf && ex(tf) ? Str.trim(rd(tf)) : dft;
  if (!TC_RE.test(tc)) throw new Error(`Untrusted toolchain: ${tc}`);
  const dir = rpl(/:/g, "---")(rpl(/\//g, "--")(tc));
  const sr = rp(j(eh, "toolchains", dir));
  const bD = j(sr, "bin");
  if (!ex(j(bD, "lean"))) throw new Error(`Missing toolchain: ${tc}`);
  for (const n of ["lean", "lake"]) resolveStagedExec(j(bD, n));
  const e1 = { PATH: `${bD}:/usr/bin:/bin`, HOME: home, ELAN_HOME: eh };
  const env = { ...e1, ELAN_TOOLCHAIN: tc, LEAN_SYSROOT: sr };
  const b0 = j(home, ".cache/proofseam-witness");
  for (const d of [b0, `${b0}-run`]) fs.mkdirSync(d, { recursive: true });
  const [bC, rC, q] = [rp(b0), rp(`${b0}-run`), (n: string) => j(bD, n)];
  return {
    env,
    tc,
    sr,
    bC,
    rC,
    q,
    tmp: src.TMPDIR ?? "/tmp",
    vitest:
      src.VITEST !== undefined &&
      src.VITEST !== "" &&
      src.VITEST !== "false" &&
      src.VITEST !== "0",
  };
};

export type Rt = ReturnType<typeof mkEnv> & {
  readonly sem: Sem.Semaphore;
  readonly jobs: number;
  readonly mem: MemGuard;
};

export type Ctx = readonly [
  Rt,
  string,
  string | undefined,
  number | undefined,
  LakeInfo,
];

export const bindReadable = (i: {
  readonly roots: SArr;
  readonly command: string;
}) =>
  A.flatMap(i.roots, (root) =>
    bindAround({
      root,
      target: root,
      command: i.command,
      bind: () => "--ro-bind",
    })
  );
const searchDirs = (env: Env) =>
  A.filter(Str.split(p.delimiter)(env["LEAN_PATH"] ?? ""), (x) => x !== "");
const gitMasks = (roots: SArr, sysroot: string, search: SArr) => {
  for (const entry of search) {
    const check = Result.try(() => fs.readdirSync(entry));
    if (Result.isFailure(check)) {
      const cause = check.failure;
      if (
        isRec(cause) &&
        (cause["code"] === "EACCES" || cause["code"] === "EPERM")
      )
        throw cause instanceof Error
          ? cause
          : new Error("Unlistable directory", { cause });
    }
  }
  const pending = A.filter(roots, isD);
  const masks: Array<string> = [];
  while (pending.length > 0) {
    const dir = pending.pop();
    if (dir === undefined) break;
    const entries = Result.try(() =>
      fs.readdirSync(dir, { withFileTypes: true })
    );
    if (Result.isFailure(entries)) {
      const cause = entries.failure;
      if (
        !isRec(cause) ||
        (cause["code"] !== "EACCES" && cause["code"] !== "EPERM") ||
        A.some(search, (entry) => inPath({ root: dir, x: entry }))
      )
        throw cause;
      masks.push("--tmpfs", dir, "--remount-ro", dir);
      continue;
    }
    for (const entry of entries.success) {
      const file = j(dir, entry.name);
      if (entry.name === ".git") {
        if (entry.isDirectory())
          masks.push("--tmpfs", file, "--remount-ro", file);
        else if (entry.isFile()) masks.push("--ro-bind", "/dev/null", file);
        else throw new Error("Unsupported Git metadata entry");
      } else if (dir !== sysroot && entry.isDirectory()) pending.push(file);
    }
  }
  return masks;
};

const witnessEnv = (env: Env, stage: string): Env => {
  const out: Env = { HOME: stage, TMPDIR: stage };
  for (const key of words(
    "PATH ELAN_HOME ELAN_TOOLCHAIN LEAN_SYSROOT LEAN_PATH"
  )) {
    const value = env[key];
    if (value !== undefined) out[key] = value;
  }
  return out;
};

const q = (x: string) => rpl(/"/g, '\\"')(rpl(/\\/g, "\\\\")(x));
const quotePath = (file: string) => `"${q(file)}"`;
export const macExecutables = (paths: SArr) =>
  A.join(
    A.map(paths, (file) => `(literal ${quotePath(file)})`),
    " "
  );

interface SbCall {
  readonly call: Call;
  readonly env: Env;
  readonly stage: string;
  readonly staged?: Inputs;
}
export const buildSb = ({
  exe,
  args,
  st,
  rt,
  env,
  driver,
  r,
  ro,
  platform = process.platform,
  sandboxBin,
}: {
  readonly exe: StagedExec;
  readonly args: SArr;
  readonly st: string;
  readonly rt: Rt;
  readonly env: Env;
  readonly driver?: StagedExec | undefined;
  readonly r?: string | undefined;
  readonly ro?: SArr | undefined;
  readonly platform?: NodeJS.Platform | undefined;
  readonly sandboxBin?: string | undefined;
}): SbCall | null => {
  const [cmd, rSt, rR] = [exe.path, rp(st), r ? rp(r) : ""];
  const innerEnv = witnessEnv(env, rSt);
  const rd0 = [rt.sr, rSt, ...A.flatMap(ro ?? [], (x) => [x, rp(x)])];
  const rdR = A.dedupe(r && rR ? [...rd0, r, rR] : rd0);
  const macRdR = A.filter(
    A.dedupe([...rdR, rt.bC]),
    (x) => !isBelow({ root: rt.bC, path: x })
  );
  const gs = A.dedupe(
    A.flatMap(macRdR, (x) => {
      const g = j(x, ".git");
      return [g, rp(g)];
    })
  );
  const macBin = sandboxBin ?? "/usr/bin/sandbox-exec";
  if (platform === "darwin" && (sandboxBin !== undefined || ex(macBin))) {
    const fm = (k: string) => (x: string) => `(${k} "${q(x)}")`;
    const sb = (xs: readonly string[], k = "subpath") =>
      A.join(A.map(xs, fm(k)), " ");
    const anc = new Set(MAC_ANC);
    for (const x of A.filter(macRdR, p.isAbsolute))
      for (let d = p.dirname(x); d !== "/"; d = p.dirname(d)) anc.add(d);
    const pf = `${MAC_BASE}
(allow file-read-metadata ${sb([...anc], "literal")})
(allow process-exec ${macExecutables(driver ? [cmd, driver.path] : [cmd])})
(allow file-read* (literal "/") (literal "/dev/null") (literal "/dev/urandom")
  (literal "/dev/random") (literal "/dev/zero") (literal "/dev/dtracehelper") (subpath "/usr/lib")
  (subpath "/usr/share") (subpath "/System/Library") (subpath "/System/Cryptexes")
  (subpath "/Library/Apple") (subpath "/private/var/db/dyld")
  (subpath "/private/etc/localtime") ${sb(macRdR)})
${gs.length > 0 ? `(deny file-read* ${sb(gs)} ${sb(gs, "literal")})` : ""}
(deny file-read* (regex #"/[.]git(/|$)"))
(allow file-write* (subpath "${q(rSt)}"))
(deny file-map-executable (subpath "${q(rSt)}"))`;
    const a = ["-p", pf, "--", cmd, ...args];
    return { call: [macBin, a], env: innerEnv, stage: rSt };
  }
  const bwrapBin = sandboxBin ?? "/usr/bin/bwrap";
  if (platform === "linux" && (sandboxBin !== undefined || ex(bwrapBin))) {
    const bwR = A.flatMap(BW_RO, (x) => ["--ro-bind-try", x, x]);
    const bwRo0 = dedupeP(A.filter(A.map(rdR, rp), ex));
    const bwRo = A.filter(
      bwRo0,
      (x) => !A.some(bwRo0, (anc) => anc !== x && inPath({ root: anc, x }))
    );
    const m = bindReadable({ roots: bwRo, command: cmd });
    const gm = gitMasks(bwRo, rt.sr, searchDirs(innerEnv));
    const data =
      driver === undefined
        ? []
        : ["--perms", "0555", "--ro-bind-data", String(DRIVER_FD), driver.path];
    const inner = sandboxEnvironment({
      env: innerEnv,
      validate: (_, value) => {
        if (/[\0\r\n]/u.test(value))
          throw new Error("Invalid environment value");
      },
    });
    const tl = [
      "--bind",
      rSt,
      rSt,
      ...gm,
      ...data,
      "--chdir",
      rR || rSt,
      ...stageArgs({ fd: EXEC_FD, target: cmd }),
      "--",
      cmd,
      ...args,
    ];
    const a = [...inner, ...BW_FLAGS, ...bwR, ...m, ...tl];
    return {
      call: [bwrapBin, a],
      env: MIN_ENV,
      stage: rSt,
      staged: { executable: exe.bytes, driver: driver?.bytes },
    };
  }
  return null;
};

const pinDriver = (bin: string, fresh: boolean) =>
  E.fromResult(
    Result.flatMap(pinnedIdentity(bin), (known) =>
      !fresh && known !== undefined
        ? Result.succeed(bin)
        : Result.map(resolveStagedExec(bin), () => bin)
    )
  ).pipe(E.mapError((e) => err(e.message)));

const binM = new Map<string, Def.Deferred<string, WitnessError>>();
export const ensureBin = E.fnUntraced(function* (rt: Rt) {
  const src = yield* readDriver();
  const h = createHash("sha256").update(`${rt.sr}\0${src}`);
  const bin = j(rt.bC, `drv-${Str.slice(0, 16)(h.digest("hex"))}`);
  if (ex(bin)) return yield* pinDriver(bin, false);
  const inflight = binM.get(bin);
  if (inflight) return yield* Def.await(inflight);
  const d = Def.makeUnsafe<string, WitnessError>();
  binM.set(bin, d);
  const lock = `${bin}.lock`;
  let locked = false;
  let st = "";
  const build = E.gen(function* () {
    yield* E.whileLoop({
      while: () => !locked && !ex(bin),
      body: () =>
        E.gen(function* () {
          locked = yield* acquireBinLock(lock);
          if (locked || ex(bin)) return;
          const now = yield* Clock.currentTimeMillis;
          yield* clearStaleLock(lock, now);
          yield* E.sleep(Duration.millis(100));
        }),
      step: () => undefined,
    });
    if (ex(bin)) return yield* pinDriver(bin, false);
    st = yield* sync(() => fs.mkdtempSync(j(rt.bC, "b-")));
    const [cf, of] = [j(st, "d.c"), j(st, "d.bin")];
    const o1 = {
      cwd: st,
      env: { ...rt.env, HOME: st },
      timeout: 240_000,
      sem: rt.sem,
    };
    const rF = `-Wl,-rpath,${j(rt.sr, "lib/lean")}`;
    const lc = ["-O0", cf, "-o", of, "-lleanshared", rF];
    const df = j(st, "driver.lean");
    yield* wr({ f: df, c: src });
    const lnA = leanThreadArgs(rt.jobs, [
      `--root=${p.dirname(df)}`,
      "-c",
      cf,
      df,
    ]);
    yield* exec([rt.q("lean"), lnA], o1, "build-driver");
    yield* exec([rt.q("leanc"), lc], o1, "build-driver");
    yield* sync(() => fs.renameSync(of, bin));
    return yield* pinDriver(bin, true);
  }).pipe(
    E.ensuring(
      E.sync(() => {
        binM.delete(bin);
        if (st !== "") rm(st);
        if (locked) rm(lock);
      })
    )
  );
  return yield* Def.into(build, d).pipe(E.andThen(Def.await(d)));
});

const requireAccessibleLeanPath = (x: string): string => {
  const st = Result.try({
    try: () => fs.statSync(x),
    catch: (e) => e,
  });
  if (Result.isFailure(st))
    throw new Error(`--lean-path entry is missing or inaccessible: ${x}`);
  if (!st.success.isDirectory())
    throw new Error(`--lean-path entry is not a directory: ${x}`);
  const acc = Result.try({
    try: () => {
      fs.accessSync(x, fs.constants.R_OK | fs.constants.X_OK);
    },
    catch: (e) => e,
  });
  if (Result.isFailure(acc))
    throw new Error(`--lean-path entry is not an accessible directory: ${x}`);
  return rp(x);
};

export const lakeMeta = ({
  lr,
  extra,
  tmp = "",
}: {
  readonly lr?: string | undefined;
  readonly extra?: SArr | undefined;
  readonly tmp?: string;
}): LakeInfo => buildLakeMeta({ lr, extra, tmp, requireAccessibleLeanPath });

interface SbRun {
  readonly ctx: Ctx;
  readonly ca: Call;
  readonly wD: string;
  readonly env0: Env;
  readonly driver?: StagedExec | undefined;
  readonly phase: string;
  readonly x?: SbX;
}
const runStagedSb = ({
  ctx,
  ca: [cmd, args],
  wD,
  env0,
  driver,
  phase,
  x,
}: SbRun): E.Effect<string, WitnessError | StagedExecError> =>
  E.suspend(() => E.fromResult(readPinnedExec(cmd))).pipe(
    E.filterOrFail(
      (exe) => !isBelow({ root: rp(wD), path: exe.path }),
      (exe) => refuseExec({ code: "exposed", path: exe.path })
    ),
    E.flatMap((exe) =>
      sync(() =>
        buildSb({
          exe,
          args,
          st: wD,
          rt: ctx[0],
          env: env0,
          driver,
          r: ctx[2],
          ro: x?.[0] && A.filter(x[0], (root) => root !== driver?.path),
        })
      )
    ),
    E.flatMap((sb) => {
      if (!sb) return E.fail(err("OS sandbox unavailable"));
      const { call, stage, staged, env } = sb;
      const timeout = ctx[3] ?? x?.[2] ?? 60_000;
      const [cwd, sem, mem] = [ctx[2] ?? stage, ctx[0].sem, ctx[0].mem];
      const o = { cwd, env, timeout, sem, mem };
      const redact = [wD, stage, p.dirname(stage)];
      return exec(call, o, phase, x?.[1], redact, staged);
    })
  );
const identityErr = (e: StagedExecError) => E.fail(err(e.message));
export const runSb = (i: SbRun) =>
  runStagedSb(i).pipe(E.catchTag("StagedExecError", identityErr));

export const queryCopy = ({
  path,
  bytes,
  write = fs.writeFileSync,
}: {
  readonly path: string;
  readonly bytes: Uint8Array;
  readonly write?: (fd: number, data: Uint8Array) => void;
}) =>
  E.acquireRelease(
    sync(() => fs.openSync(path, "wx", 0o500)),
    () => E.sync(() => fs.unlinkSync(path))
  ).pipe(
    E.flatMap((fd) =>
      sync(() => write(fd, bytes)).pipe(
        E.ensuring(E.sync(() => fs.closeSync(fd)))
      )
    ),
    E.as(path),
    E.uninterruptible
  );

export const resolveDeps = ({
  ctx,
  lD,
}: {
  readonly ctx: Ctx;
  readonly lD: string;
}) =>
  E.gen(function* () {
    const [rt, drv, lr, , li] = ctx;
    const fallback = dedupeP([
      ...A.filter(li.deps, (d) => validDep(d, rt.tmp, li.own)),
      ...A.filter(
        li.extra,
        (d) => !li.own || ownerOf(li.own, d, rt.tmp) !== ("project" as const)
      ),
    ]);
    if (!lr || !li.query) return fallback;
    const m = randomBytes(8).toString("hex");
    const inCache =
      isBelow({ root: rt.bC, path: p.resolve(drv) }) ||
      inPath({ root: rt.bC, x: drv });
    const checked = inCache
      ? yield* E.fromResult(readPinnedExec(drv)).pipe(
          E.catchTag("StagedExecError", identityErr)
        )
      : undefined;
    const driver =
      checked && process.platform === "darwin"
        ? {
            ...checked,
            path: yield* queryCopy({
              path: j(rt.bC, `query-${m}`),
              bytes: checked.bytes,
            }),
          }
        : checked;
    const drvPath = driver?.path ?? drv;
    const lc: Call = [rt.q("lake"), ["--offline", "env", drvPath, "lp", m]];
    const lakeRo = (base: string, root: string) => {
      const z = rp(j(base, ".lake"));
      const ok =
        isD(z) &&
        lkSt(z) &&
        !inPath({ root: base, x: z }) &&
        !inPath({ root: z, x: base }) &&
        !inPath({ root: z, x: root }) &&
        !sysBad({ x: z, tmp: rt.tmp });
      return ok ? [z] : [];
    };
    const own0 = li.own;
    const pr = own0?.pkgs ?? [];
    const ro = A.dedupe([
      ...(inCache ? [drvPath] : []),
      ...(own0
        ? [
            ...A.flatMap(pr, (x) => [x.root, ...lakeRo(x.root, own0.root)]),
            ...lakeRo(own0.root, own0.root),
          ]
        : []),
    ]);
    if (driver && !ro.includes(drvPath)) return fallback;
    const lpO = yield* runStagedSb({
      ctx,
      ca: lc,
      wD: lD,
      env0: rt.env,
      phase: "resolve-deps",
      driver,
      x: [ro, "", 55_000],
    }).pipe(
      E.catchTags({
        StagedExecError: identityErr,
        WitnessError: () => E.succeed(""),
      })
    );
    const p0 = `PSW_LP:${m}:`;
    const hit = A.findLast(Str.split("\n")(lpO), Str.startsWith(p0));
    if (hit._tag !== "Some") return fallback;
    const raw = Str.slice(p0.length)(hit.value);
    const xs0 = A.filter(
      A.map(Str.split(p.delimiter)(raw), (x) => (x ? rp(x) : "")),
      (x) => x !== ""
    );
    const sysK = pK(j(rt.sr, "lib/lean"));
    const sysI = A.findFirstIndex(xs0, (x) => pK(x) === sysK);
    const ws = sysI._tag === "Some" ? xs0.slice(0, sysI.value) : xs0;
    const rootK = ws.length > 0 ? pK(ws[ws.length - 1] ?? "") : "";
    const xs = A.filter(xs0, isD);
    const own = li.own;
    const keep = A.filter(xs, (x) => {
      if (pK(x) === sysK || (rootK !== "" && pK(x) === rootK)) return false;
      return validDep(x, rt.tmp, own);
    });
    return dedupeP([...keep, ...A.filter(li.extra, (x) => pK(x) !== rootK)]);
  }).pipe(E.scoped);
