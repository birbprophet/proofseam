import { homedir } from "node:os";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { MemCapError } from "../../mem.ts";
import { explainProbe, type ProbeFailure } from "../../sandbox-diagnostics.ts";
import { MIN_ENV } from "../../sandbox-env.ts";
import { hostSearchPath } from "../../tool-path.ts";
import {
  type Args,
  type Cfg,
  drvCode,
  type EnvMap,
  errStr,
  fail,
  KERNEL_PIN,
  mkErr,
  mkSet,
  oleanFailure,
  type Pair,
  SandboxMode,
  SB_TAG,
  sp,
  type Spawner,
  TOOLCHAIN,
} from "../types.ts";
import {
  BW_HEAD,
  execP,
  MAC_PRE,
  resolveExecutableIdentity,
  stageExec,
} from "./exec.ts";

export const resolveSb = ({
  s,
  c,
  ep,
}: {
  readonly s: Spawner;
  readonly c: Cfg;
  readonly ep?: string | undefined;
}) =>
  Effect.gen(function* () {
    const mode = c.sandboxMode ?? "strict";
    const iv = (msg: string) =>
      Effect.fail(mkErr({ m: "", msg, code: "invalid-input" }));
    if (!Schema.is(SandboxMode)(mode)) return yield* iv("Invalid sandboxMode");
    const cmd = c.sandboxCommand;
    if (cmd !== undefined && !P.isAbsolute(cmd))
      return yield* iv("sandboxCommand must be absolute");
    if (mode === "off") return [false] as const;
    const orA = (failure: ProbeFailure) => {
      const msg = explainProbe(failure);
      return mode === "strict"
        ? Effect.fail(mkErr({ m: "", msg, code: "sandbox-unavailable" }))
        : Effect.logWarning(
            `[proofseam/verifier] OS sandbox degraded in auto mode: ${msg}`
          ).pipe(Effect.as([false] as const));
    };
    const p = process.platform;
    if (p !== "linux" && p !== "darwin")
      return yield* orA(`OS sandbox unsupported on platform ${p}`);
    const nm = SB_TAG[p];
    const search = `/usr/bin${P.delimiter}/bin${ep ? `${P.delimiter}${ep}` : ""}`;
    const ident = resolveExecutableIdentity({
      command: cmd ?? nm,
      ...(cmd === undefined ? { searchPath: search } : {}),
    });
    if (Result.isFailure(ident)) return yield* orA({ command: cmd ?? nm });
    const raw = ident.success.path;
    const okPrimary = resolveExecutableIdentity({ command: "/usr/bin/true" });
    const okIdent = Result.isSuccess(okPrimary)
      ? okPrimary
      : resolveExecutableIdentity({ command: "/bin/true" });
    if (Result.isFailure(okIdent))
      return yield* orA("OS sandbox preflight binary unavailable: true");
    const ok = okIdent.success.path;
    const pA =
      p === "linux"
        ? stageExec({
            head: [...BW_HEAD, "--clearenv"],
            command: ok,
            args: [],
          })
        : ["-p", MAC_PRE, "--", ok];
    const warning = yield* Effect.forkChild(
      Effect.delay(
        Effect.logWarning(`OS sandbox preflight still waiting for ${raw}`),
        800
      )
    );
    const pr = yield* execP({ s, c0: raw, a0: pA, o: { env: MIN_ENV } }).pipe(
      Effect.ensuring(Fiber.interrupt(warning)),
      Effect.timeout(Duration.seconds(5)),
      Effect.mapError(errStr),
      Effect.result
    );
    if (pr._tag === "Success") return [true, raw, p] as const;
    return yield* orA({ command: raw, detail: pr.failure });
  });

export const resolveBins = ({
  c,
  eh,
  ep,
}: {
  readonly c: Pick<Cfg, "lakeCommand">;
  readonly eh: string;
  readonly ep: string | undefined;
}): Pair => {
  const ext = process.platform === "win32" ? ".exe" : "";
  const lc = c.lakeCommand;
  if (lc && !P.isAbsolute(lc)) fail({ msg: "lakeCommand must be absolute" });
  const tc = P.join(eh, KERNEL_PIN.elanBinDir);
  const dirs = lc ? [P.dirname(lc)] : [tc, P.join(eh, "bin")];
  const pick = (b: string) => {
    const f = `${b}${ext}`;
    for (const d of dirs) {
      const hit = resolveExecutableIdentity({ command: P.join(d, f) });
      if (Result.isSuccess(hit)) return hit.success.path;
    }
    if (lc) fail({ msg: `Missing ${b} in ${dirs[0]}` });
    const hit = resolveExecutableIdentity({
      command: f,
      searchPath: hostSearchPath(ep),
    });
    if (Result.isFailure(hit)) fail({ msg: `Missing executable ${b}` });
    return hit.success.path;
  };
  return [pick("lean"), pick("leanchecker")];
};

const PROTOCOL_LINE_RE =
  /[0-9a-f]{16}:(?:META|(?:START|MOD|MODLOC|OLEAN|ROW|PREM|VAC|DEFMETA|FORBID|SEAM|THM|DEF)):[^\n]*(?:\n|$)/uy;
const MODLOC_RE = /^[0-9a-f]{16}:MODLOC:([^:\n]+):/u;
const UNCAUGHT = "uncaught exception: ";

export const splitProtocol = (raw: string) => {
  const built = mkSet();
  let at = 0;
  for (;;) {
    PROTOCOL_LINE_RE.lastIndex = at;
    const line = PROTOCOL_LINE_RE.exec(raw)?.[0];
    if (line === undefined) break;
    const done = MODLOC_RE.exec(line)?.[1];
    if (done !== undefined) built.add(done);
    at += line.length;
  }
  const detail = Str.trim(Str.slice(at)(raw));
  return { built, detail: detail === "" ? "no diagnostic output" : detail };
};
export const readable = (detail: string) =>
  Str.startsWith(UNCAUGHT)(detail)
    ? Str.slice(UNCAUGHT.length)(detail)
    : detail;

export const wrapErr =
  ({
    mod,
    lbl,
    ms,
    closure = [],
  }: {
    readonly mod: string;
    readonly lbl: string;
    readonly ms: number;
    readonly closure?: Args | undefined;
  }) =>
  (raw: unknown) => {
    const { built, detail } = splitProtocol(typeof raw === "string" ? raw : "");
    const c = typeof raw === "string" ? detail : raw;
    if (lbl === "audit" && typeof c === "string") {
      const failure = oleanFailure(c);
      if (failure._tag === "Some")
        return mkErr({ m: mod, msg: readable(c), code: failure.value });
    }
    if (Cause.isTimeoutError(c))
      return mkErr({
        m: mod,
        msg: `${lbl} timed out (${String(ms)}ms)`,
        code: "timeout",
      });
    if (Schema.is(MemCapError)(c))
      return mkErr({
        m: mod,
        msg: `${lbl} failed: ${c.message}`,
        code: "budget-exceeded",
      });
    const isB = typeof c === "string" && lbl === "lean build";
    const failing = isB
      ? Arr.findFirst(closure, (m) => !built.has(m))
      : Option.none<string>();
    const where = Option.isSome(failing) ? ` in ${failing.value}` : "";
    const msg =
      typeof c === "string"
        ? `${lbl} failed${where}: ${Str.slice(-4000)(readable(c))}`
        : errStr(c);
    return mkErr({ m: mod, msg, code: isB ? drvCode(c) : "process-failed" });
  };

export const pickEnv = (src: NodeJS.ProcessEnv): readonly [EnvMap, string] => {
  const e0 = src.ELAN_HOME;
  const eh = e0 !== undefined && e0 !== "" ? e0 : P.join(homedir(), ".elan");
  const env: EnvMap = {};
  for (const k of sp("PATH LANG LC_ALL SYSTEMROOT WINDIR"))
    if (src[k] !== undefined) env[k] = src[k];
  return [{ ...env, ELAN_TOOLCHAIN: TOOLCHAIN, ELAN_HOME: eh }, eh];
};
