import { existsSync, mkdtempSync, rmSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { assert } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

export type Pair = readonly [string, string];
export type Code = V.VerifierDiagnosticCode;
export type Cfg = V.Lean4VerifierConfig;
export type Fx = readonly [string, string, Code, RegExp];
export type Call = readonly [string, ReadonlyArray<string>, boolean];

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
export const cfg = { projectDir: join(ROOT, "lean"), workspaceDir: ROOT };
export const [TC, K_SEC] = [
  "leanprover/lean4:v4.36.0",
  "PROOFSEAM_REDTEAM_SECRET",
];
export const [SEC, TOK] = ["ps-redteam-secret-7f3a", "ps-host-canary-9e1c"];
export const [S, PF] = ["forbidden-syntax", "process-failed"] as const;
export const UI = "unaudited-import" as const;
export const [CPU_MS, STEP_MS, mkL] = [2500, 20_000, V.makeLean4VerifierLayer];
export const [NS] = [NodeServices.layer];
const eq = assert.strictEqual;
export const DW = process.platform === "darwin";
export const LIN = process.platform === "linux";
export const REQ_SB =
  DW ||
  (LIN &&
    (process.env.CI === "true" ||
      process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"));

let autoFallbackWarned = false;
let driverCache: V.LeanDriverCache | undefined;
let sharedDir = "";
let sharedScope: Scope.Closeable | undefined;
let sharedSeq = 0;
const sharedBackends = new Map<string, Promise<V.VerifierBackendShape>>();

export const getDriverCache = () => {
  driverCache ??= V.makeLeanDriverCache();
  return driverCache;
};
const getSharedDir = () => {
  if (sharedDir === "") sharedDir = mkdtempSync(join(tmpdir(), "ps-vsh-"));
  return sharedDir;
};
const getSharedBackend = (ov?: Partial<Cfg>) => {
  const key = JSON.stringify({
    t: ov?.timeoutMs ?? null,
    nv: ov?.nonVacuityMode ?? null,
  });
  const hit = sharedBackends.get(key);
  if (hit !== undefined) return hit;
  const dir = getSharedDir();
  const mode = ov?.sandboxMode ?? (REQ_SB ? "strict" : "auto");
  const layer = mkL({
    sandboxMode: mode,
    driverCache: getDriverCache(),
    projectDir: dir,
    workspaceDir: dir,
    ...ov,
  }).pipe(Layer.provide(NS));
  const pending = Effect.runPromise(
    Effect.gen(function* () {
      sharedScope ??= yield* Scope.make();
      const ctx = yield* Layer.buildWithScope(layer, sharedScope);
      return Context.get(ctx, V.VerifierBackend);
    })
  );
  sharedBackends.set(key, pending);
  return pending;
};
export const cleanupVerifierHarness = async () => {
  sharedBackends.clear();
  if (sharedScope !== undefined) {
    await Effect.runPromise(Scope.close(sharedScope, Exit.void));
    sharedScope = undefined;
  }
  driverCache?.dispose();
  driverCache = undefined;
  if (sharedDir !== "") {
    rmSync(sharedDir, { recursive: true, force: true });
    sharedDir = "";
  }
};
export const withLive = (c: Cfg = cfg) => {
  const mode = c.sandboxMode ?? (REQ_SB ? "strict" : "auto");
  if (!REQ_SB && mode === "auto" && !autoFallbackWarned) {
    autoFallbackWarned = true;
    process.stderr.write(
      "[verifier.test] warning: using opt-in sandboxMode=auto for local container (set CI=true or PROOFSEAM_REQUIRE_SANDBOX=1 for strict Linux bwrap)\n"
    );
  }
  return mkL({
    sandboxMode: mode,
    driverCache: getDriverCache(),
    ...c,
  }).pipe(Layer.provide(NS));
};
export const live = withLive();
const f0 = Stream.encodeText(Stream.succeed("'x' does not depend\n"));
type SpSvc = CPS.ChildProcessSpawner["Service"];
type SpFn = (r: SpSvc, c: ChildProcess.Command) => ReturnType<SpSvc["spawn"]>;
export const isStr = (a: unknown): a is string => typeof a === "string";
const unscope = (c: ChildProcess.Command): ChildProcess.Command => {
  if (c._tag !== "StandardCommand") return c;
  if (!Str.endsWith("/systemd-run")(c.command)) return c;
  const a = Arr.filter(c.args, isStr);
  const i = a.indexOf("--");
  if (i < 0) return c;
  return ChildProcess.make(a[i + 1] ?? "", a.slice(i + 2), c.options);
};
export const mapSp = (f: SpFn) =>
  Layer.effect(
    CPS.ChildProcessSpawner,
    Effect.map(CPS.ChildProcessSpawner, (r) =>
      CPS.make((c) => f(r, unscope(c)))
    )
  );
const spf = mapSp((r, c) =>
  Effect.map(r.spawn(c), (h) => ({ ...h, stdout: Stream.concat(f0, h.stdout) }))
);
export const spoofed = mkL({
  ...cfg,
  sandboxMode: "off",
  driverCache: getDriverCache(),
}).pipe(Layer.provide(spf), Layer.provide(NS));
const req = (m: string, s = "lean/proofseam/arith.lean") => ({
  moduleName: m,
  specHash: "unpinned" as const,
  sourcePath: s,
});
export const SPEC = req("proofseam.arith");
export const okVal = <A>(e: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(e) ? e.value : assert.fail(String(Cause.squash(e.cause)));
const failRe = (e: Exit.Exit<unknown, unknown>, re: RegExp, code?: Code) => {
  if (!Exit.isFailure(e)) assert.fail("expected failure");
  const err = Cause.squash(e.cause);
  if (code !== undefined) {
    if (!Schema.is(V.VerifierError)(err)) assert.fail(String(err));
    eq(err.code, code, err.message);
  }
  const msg = String(err);
  assert.match(msg, re);
  assert.isFalse(Str.includes(SEC)(msg) || Str.includes(TOK)(msg));
};
const runWith = (l: Layer.Layer<V.VerifierBackend>, r: V.VerifyRequest) => {
  const eff = Effect.flatMap(V.VerifierBackend, (b) => b.verifyModule(r));
  return Effect.exit(eff.pipe(Effect.provide(l)));
};
const secRc = { n: 0, prev: undefined as string | undefined };
const putSec = (v?: string) => {
  if (v === undefined) delete process.env[K_SEC];
  else process.env[K_SEC] = v;
};
const withSec = Effect.acquireRelease(
  Effect.sync(() => {
    if (secRc.n === 0) {
      secRc.prev = process.env[K_SEC];
      putSec(SEC);
    }
    secRc.n += 1;
  }),
  () =>
    Effect.sync(() => {
      secRc.n -= 1;
      if (secRc.n === 0) putSec(secRc.prev);
    })
);
const startTcp = () =>
  new Promise<readonly [number, () => number, () => Promise<void>]>((r, j) => {
    let n = 0;
    const s = createServer((k) => ((n += 1), k.destroy())).on("error", j);
    s.listen(0, "127.0.0.1", () => {
      const a = s.address();
      if (a === null || typeof a === "string") return j(new Error("port"));
      r([a.port, () => n, () => new Promise((d) => s.close(() => d()))]);
    });
  });
export const withTcp = Effect.acquireRelease(
  Effect.promise(startTcp),
  ([, , c]) => Effect.promise(c)
);
const isS = ([k, v]: readonly [string, unknown]) => k === K_SEC || v === SEC;
const icLayer = (calls: Array<Call>, lin: boolean) =>
  mapSp((r, cmd) => {
    if (cmd._tag !== "StandardCommand" || cmd.command !== "/bin/sh")
      return r.spawn(cmd);
    const a = Arr.filter(cmd.args, isStr);
    const es = Rec.toEntries(cmd.options.env ?? {});
    calls.push([cmd.command, a, Arr.contains(a, SEC) || Arr.some(es, isS)]);
    const i = a.indexOf("--");
    if (i < 0) return r.spawn(cmd);
    const le: Record<string, string> = {};
    if (lin)
      for (let j = 0; j < i; j += 1)
        if (a[j] === "--setenv") le[a[j + 1] ?? ""] = a[j + 2] ?? "";
    const env = lin ? le : cmd.options.env;
    const o = { ...cmd.options, env, extendEnv: false };
    return r.spawn(ChildProcess.make(a[i + 1] ?? "", a.slice(i + 2), o));
  });

const sub = (x: string, a: string, b: string) => Str.replaceAll(a, b)(x);
type SpL = Layer.Layer<CPS.ChildProcessSpawner, never, CPS.ChildProcessSpawner>;
type TmpO = { net?: boolean; ov?: Partial<Cfg>; sp?: SpL };
const canShareBackend = (e: string, files: ReadonlyArray<Pair>, o?: TmpO) => {
  if (o?.sp !== undefined) return false;
  if (files.length !== 1 || files[0]?.[0] !== `ps/${e}.lean`) return false;
  const ov = o?.ov;
  if (ov === undefined) return true;
  return (
    ov.proofOnlyModules === undefined &&
    ov.internalModulePrefixes === undefined &&
    ov.expectedAxioms === undefined &&
    ov.lakeCommand === undefined &&
    ov.sandboxCommand === undefined &&
    ov.sandboxMode === undefined &&
    ov.memoryMaxMiB === undefined &&
    ov.driverCache === undefined
  );
};
const verifyTemp = (e: string, files: ReadonlyArray<Pair>, o?: TmpO) =>
  Effect.gen(function* () {
    const fs = yield* FS.FileSystem;
    const b = yield* fs.makeTempDirectoryScoped({ prefix: "ps-t-" });
    const [d, pwn, sec] = [join(b, "p"), join(b, "pwn"), join(b, "s")];
    yield* fs.writeFileString(sec, TOK);
    const tcp = o?.net === true ? yield* withTcp : undefined;
    yield* withSec;
    const pt = String(tcp?.[0] ?? 1);
    const g = (t: string) =>
      sub(sub(sub(t, "__PWN__", pwn), "__SEC__", sec), "__PORT__", pt);
    if (canShareBackend(e, files, o)) {
      const id = `u${String((sharedSeq += 1))}`;
      const rel = `ps/${id}/${e}.lean`;
      const full = join(getSharedDir(), rel);
      yield* fs.makeDirectory(dirname(full), { recursive: true });
      yield* fs.writeFileString(full, g(files[0]?.[1] ?? ""));
      assert.isFalse(existsSync(pwn), "pwn canary aliases a staged path");
      const backend = yield* Effect.promise(() => getSharedBackend(o?.ov));
      const res = yield* Effect.exit(
        backend.verifyModule(req(`ps.${id}.${e}`, rel))
      );
      assert.isFalse(existsSync(pwn));
      eq(tcp?.[1]() ?? 0, 0);
      return res;
    }
    const put = ([r, t]: Pair) =>
      Effect.andThen(
        fs.makeDirectory(dirname(join(d, r)), { recursive: true }),
        fs.writeFileString(join(d, r), g(t))
      );
    yield* Effect.forEach(files, put, { concurrency: 1 });
    assert.isFalse(existsSync(pwn), "pwn canary aliases a staged path");
    const c = {
      projectDir: d,
      workspaceDir: d,
      driverCache: getDriverCache(),
      ...o?.ov,
    };
    const l = o?.sp
      ? mkL(c).pipe(Layer.provide(o.sp), Layer.provide(NS))
      : withLive(c);
    const res = yield* runWith(l, req(`ps.${e}`, `ps/${e}.lean`));
    assert.isFalse(existsSync(pwn));
    eq(tcp?.[1]() ?? 0, 0);
    return res;
  }).pipe(Effect.scoped, Effect.provide(NS));
const auditTemp = (e: string, xs: ReadonlyArray<Pair>, ov?: Partial<Cfg>) =>
  Effect.gen(function* () {
    const fs = yield* FS.FileSystem;
    if (canShareBackend(e, xs, ov === undefined ? undefined : { ov })) {
      const id = `a${String((sharedSeq += 1))}`;
      const rel = `ps/${id}/${e}.lean`;
      const full = join(getSharedDir(), rel);
      yield* fs.makeDirectory(dirname(full), { recursive: true });
      yield* fs.writeFileString(full, xs[0]?.[1] ?? "");
      const backend = yield* Effect.promise(() => getSharedBackend(ov));
      return yield* Effect.exit(backend.auditModule(req(`ps.${id}.${e}`, rel)));
    }
    const d = yield* fs.makeTempDirectoryScoped({ prefix: "ps-a-" });
    yield* fs.makeDirectory(join(d, "ps"), { recursive: true });
    for (const [r, t] of xs) yield* fs.writeFileString(join(d, r), t);
    const l = withLive({ projectDir: d, workspaceDir: d, ...ov });
    const eff = Effect.flatMap(V.VerifierBackend, (b) =>
      b.auditModule(req(`ps.${e}`, `ps/${e}.lean`))
    );
    return yield* Effect.exit(eff.pipe(Effect.provide(l)));
  }).pipe(Effect.scoped, Effect.provide(NS));
const one = (l: string, s: string) => verifyTemp(l, [[`ps/${l}.lean`, s]]);
export const vh = {
  eq,
  req,
  failRe,
  runWith,
  icLayer,
  verifyTemp,
  auditTemp,
  one,
};
