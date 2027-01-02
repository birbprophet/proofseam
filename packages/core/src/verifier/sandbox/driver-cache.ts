import {
  existsSync,
  mkdtempSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Scope from "effect/Scope";
import * as Semaphore from "effect/Semaphore";

import * as C from "../../contract/index.ts";
import type { MemGuard } from "../../mem.ts";
import {
  type ActiveSandbox,
  canon,
  DRIVER_CACHE_BRAND,
  type EnvMap,
  type Fs,
  isExec,
  LEAN_THREADS,
  leanJ,
  type LeanDriverCache,
  type Pair,
  type Spawner,
} from "../types.ts";
import { execP, pinExec } from "./exec.ts";

export interface SpawnerProbeCache {
  readonly mem: Map<string, MemGuard>;
  readonly sb: Map<string, ActiveSandbox>;
  readonly sbSem: Semaphore.Semaphore;
  readonly memSem: Semaphore.Semaphore;
}
export interface InternalDriverCache {
  readonly entries: Map<string, Pair>;
  readonly keySems: Map<string, Semaphore.Semaphore>;
  readonly sem: Semaphore.Semaphore;
  probes: WeakMap<Spawner, SpawnerProbeCache>;
  dir: string;
  scope: Scope.Closeable | undefined;
}
export const DRIVER_CACHES = new WeakMap<
  LeanDriverCache,
  InternalDriverCache
>();
const CACHE_DIRS = new Set<string>();
let exitHookRegistered = false;
const ensureExitCleanup = () => {
  if (exitHookRegistered) return;
  exitHookRegistered = true;
  process.once("exit", () => {
    for (const d of CACHE_DIRS) {
      rmSync(d, { recursive: true, force: true });
    }
    CACHE_DIRS.clear();
  });
};
const registerCacheDir = (d: string) => {
  ensureExitCleanup();
  const real = realpathSync(d);
  CACHE_DIRS.add(real);
  return real;
};
const dropCacheDir = (d: string) => {
  if (d === "") return;
  CACHE_DIRS.delete(d);
  rmSync(d, { recursive: true, force: true });
};
const makeInternalDriverCache = (): InternalDriverCache => ({
  entries: new Map<string, Pair>(),
  keySems: new Map<string, Semaphore.Semaphore>(),
  sem: Semaphore.makeUnsafe(1),
  probes: new WeakMap<Spawner, SpawnerProbeCache>(),
  dir: "",
  scope: undefined,
});
export const getSpawnerProbeCache = ({
  cache,
  spawner,
}: {
  readonly cache: InternalDriverCache;
  readonly spawner: Spawner;
}): SpawnerProbeCache => {
  let entry = cache.probes.get(spawner);
  if (entry === undefined) {
    entry = {
      mem: new Map<string, MemGuard>(),
      sb: new Map<string, ActiveSandbox>(),
      sbSem: Semaphore.makeUnsafe(1),
      memSem: Semaphore.makeUnsafe(1),
    };
    cache.probes.set(spawner, entry);
  }
  return entry;
};
export const makeLeanDriverCache = (): LeanDriverCache => {
  const internal = makeInternalDriverCache();
  const token: LeanDriverCache = {
    [DRIVER_CACHE_BRAND]: true,
    dispose: () => {
      internal.entries.clear();
      internal.keySems.clear();
      internal.probes = new WeakMap<Spawner, SpawnerProbeCache>();
      dropCacheDir(internal.dir);
      internal.dir = "";
      internal.scope = undefined;
    },
  };
  DRIVER_CACHES.set(token, internal);
  return token;
};
let processBinCache: InternalDriverCache | undefined;
export const getProcessBinCache = (): InternalDriverCache => {
  processBinCache ??= makeInternalDriverCache();
  return processBinCache;
};

export const compileCachedLeanBin = ({
  cache,
  sandboxBin,
  s,
  fs,
  lean,
  env,
  name,
  src,
  timeoutMs,
  opts,
}: {
  readonly cache: InternalDriverCache;
  readonly sandboxBin: string;
  readonly s: Spawner;
  readonly fs: Fs;
  readonly lean: string;
  readonly env: EnvMap;
  readonly name: string;
  readonly src: string;
  readonly timeoutMs: number;
  readonly opts?: {
    readonly guard?: MemGuard;
    readonly extraLeanArgs?: ReadonlyArray<string>;
  };
}) => {
  const k = P.isAbsolute(lean) ? canon(lean) : lean;
  const sr = env.LEAN_SYSROOT ?? "";
  const extraArgs = opts?.extraLeanArgs ?? [];
  const key = `${sandboxBin}|${k}|${sr}|${String(LEAN_THREADS)}|${name}|${Arr.join(extraArgs, "\0")}|${C.sha256Digest(src)}`;
  let keySem = cache.keySems.get(key);
  if (keySem === undefined) {
    keySem = Semaphore.makeUnsafe(1);
    cache.keySems.set(key, keySem);
  }
  return keySem.withPermit(
    Effect.gen(function* () {
      const hit = cache.entries.get(key);
      if (hit !== undefined && isExec(hit[1])) return hit;
      const cacheDir = yield* cache.sem.withPermit(
        Effect.gen(function* () {
          if (cache.dir === "") {
            cache.scope ??= yield* Scope.make();
            const root = yield* fs
              .makeTempDirectoryScoped({ prefix: "ps-dc-" })
              .pipe(Scope.provide(cache.scope));
            cache.dir = registerCacheDir(root);
          }
          return cache.dir;
        })
      );
      let unkept = "";
      yield* Effect.addFinalizer(() =>
        Effect.sync(() => {
          if (unkept !== "") rmSync(unkept, { recursive: true, force: true });
        })
      );
      const d = realpathSync(mkdtempSync(P.join(cacheDir, `${name}-`)));
      unkept = d;
      const srcPath = P.join(d, `${name}.lean`);
      writeFileSync(srcPath, src);
      const lc = P.isAbsolute(lean) ? P.join(P.dirname(k), "leanc") : "";
      let bin = "";
      if (
        process.platform !== "win32" &&
        sr !== "" &&
        existsSync(P.join(sr, "lib/lean")) &&
        isExec(lc)
      ) {
        const [cf, out] = [P.join(d, `${name}.c`), P.join(d, name)];
        const o = { cwd: d, env };
        const a1 = [
          ...leanJ,
          "-Dlinter.all=false",
          ...extraArgs,
          "-R",
          d,
          "-c",
          cf,
          srcPath,
        ];
        const rp = `-Wl,-rpath,${P.join(sr, "lib/lean")}`;
        const a2 = ["-O0", cf, "-o", out, "-lleanshared", rp];
        const b = Effect.andThen(
          execP({
            s,
            c0: k,
            a0: a1,
            o,
            ...(opts?.guard ? { g: opts.guard } : {}),
          }),
          execP({
            s,
            c0: lc,
            a0: a2,
            o,
            ...(opts?.guard ? { g: opts.guard } : {}),
          })
        );
        const r = yield* Effect.result(
          Effect.timeout(b, Duration.millis(timeoutMs))
        );
        if (r._tag === "Success" && pinExec(out)) bin = out;
      }
      const pair: Pair = [d, bin];
      if (bin !== "") {
        cache.entries.set(key, pair);
        unkept = "";
      }
      return pair;
    })
  );
};

export const makeGetDrv = ({
  sem,
  scope,
  drvSrc,
  shared,
}: {
  readonly sem: Semaphore.Semaphore;
  readonly scope: Scope.Scope;
  readonly drvSrc: string;
  readonly shared?: InternalDriverCache | undefined;
}) => {
  const cache = new Map<string, Pair>();
  let root = "";
  return ({
    s,
    fs,
    lean,
    env,
    sandbox: [sandboxed, sandboxBin = ""],
  }: {
    readonly s: Spawner;
    readonly fs: Fs;
    readonly lean: string;
    readonly env: EnvMap;
    readonly sandbox: ActiveSandbox;
  }) =>
    shared !== undefined && sandboxed
      ? compileCachedLeanBin({
          cache: shared,
          sandboxBin,
          s,
          fs,
          lean,
          env,
          name: "d",
          src: drvSrc,
          timeoutMs: 30_000,
        })
      : sem.withPermit(
          Effect.gen(function* () {
            const k = P.isAbsolute(lean) ? canon(lean) : lean;
            const key = `${sandboxBin}|${k}`;
            const hit = cache.get(key);
            if (hit !== undefined && isExec(hit[1])) return hit;
            if (root === "") {
              const r0 = yield* fs
                .makeTempDirectoryScoped({ prefix: "ps-d-" })
                .pipe(Scope.provide(scope));
              root = realpathSync(r0);
            }
            let unkeptDrv = "";
            yield* Effect.addFinalizer(() =>
              Effect.sync(() => {
                if (unkeptDrv !== "")
                  rmSync(unkeptDrv, { recursive: true, force: true });
              })
            );
            const d = realpathSync(mkdtempSync(P.join(root, "d-")));
            unkeptDrv = d;
            yield* fs.writeFileString(P.join(d, "d.lean"), drvSrc);
            const sr = env.LEAN_SYSROOT;
            const lc = P.isAbsolute(lean) ? P.join(P.dirname(k), "leanc") : "";
            let bin = "";
            if (
              process.platform !== "win32" &&
              sr !== undefined &&
              isExec(lc)
            ) {
              const [cf, out] = [P.join(d, "d.c"), P.join(d, "drv")];
              const o = { cwd: d, env };
              const a1 = [
                ...leanJ,
                "-Dlinter.all=false",
                "-R",
                d,
                "-c",
                cf,
                P.join(d, "d.lean"),
              ];
              const rp = `-Wl,-rpath,${P.join(sr, "lib/lean")}`;
              const a2 = ["-O0", cf, "-o", out, "-lleanshared", rp];
              const b = Effect.andThen(
                execP({ s, c0: k, a0: a1, o }),
                execP({ s, c0: lc, a0: a2, o })
              );
              const r = yield* Effect.result(
                Effect.timeout(b, Duration.seconds(30))
              );
              if (r._tag === "Success" && pinExec(out)) bin = out;
            }
            const pair: Pair = [d, bin];
            if (bin !== "") {
              cache.set(key, pair);
              unkeptDrv = "";
            }
            return pair;
          })
        );
};
