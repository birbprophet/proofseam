import { realpathSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import type * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import { dual } from "effect/Function";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import type * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import type * as Scope from "effect/Scope";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import * as Q from "./nanoda-quorum.ts";
import { resolveExecutableIdentity } from "./sandbox.ts";

const STD_AX = new Set<string>(C.STANDARD_KERNEL_AXIOMS);
const PERMITTED = new Set<string>(
  Q.NANODA_STRICT_AXIOM_CONFIG.permitted_axioms
);
const isNN = (n: number) => Number.isSafeInteger(n) && n >= 0;
const isPos = (n: number) => Number.isSafeInteger(n) && n > 0;
const isWF = S.is(C.WellFormedString);
type Report = typeof Q.NanodaReport.Type;

export type IndependentKernelBinaryKind =
  | "proofseam-kcheck"
  | "nanoda"
  | "con-leche"
  | "con-ron";
interface CheckerMeta {
  readonly kernelId: string;
  readonly kernelFamily: string;
  readonly toolchain?: string | undefined;
  readonly nominalLoc?: number | undefined;
}
export interface IndependentKernelBinaryChecker extends CheckerMeta {
  readonly kind: IndependentKernelBinaryKind;
  readonly command: string;
  readonly requireCompare?: boolean | undefined;
  readonly jobs?: number | undefined;
}
export interface IndependentKernelWasmChecker extends CheckerMeta {
  readonly kind: "wasm";
  readonly replay: (
    artifact: Q.LeanExportArtifact
  ) => Effect.Effect<C.QuorumCheckerVerdict, Q.CheckerUnavailable>;
}
export interface IndependentKernelRunnerInput<Req> {
  readonly request: Req;
  readonly artifact: Q.LeanExportArtifact;
  readonly compareArtifact?: Q.LeanExportArtifact | undefined;
  readonly exportPath: string;
  readonly comparePath?: string | undefined;
  readonly timeoutMs: number;
}
export interface IndependentKernelCustomChecker<Req, Err> extends CheckerMeta {
  readonly kind: "runner";
  readonly run: (
    input: IndependentKernelRunnerInput<Req>
  ) => Effect.Effect<Report, Err>;
}
export type IndependentKernelChecker<Req, Err> =
  | IndependentKernelBinaryChecker
  | IndependentKernelWasmChecker
  | IndependentKernelCustomChecker<Req, Err>;
export interface SleanPreFilterConfig {
  readonly command: string;
  readonly timeoutMs?: number | undefined;
}
export interface IndependentKernelOptions<Req, Err> {
  readonly checkers: ReadonlyArray<IndependentKernelChecker<Req, Err>>;
  readonly preFilter?: SleanPreFilterConfig | undefined;
  readonly leanExportCommand?: string | undefined;
  readonly exportDeclarations?: ReadonlyArray<string> | undefined;
  readonly compareArtifact?: Q.LeanExportArtifact | undefined;
  readonly compareExportPath?: string | undefined;
  readonly deBruijnBudgetLoc?: number | undefined;
  readonly checkerTimeoutMs?: number | undefined;
  readonly requireCompare?: boolean | undefined;
  readonly receiptHmacKey?: string | Uint8Array | undefined;
}
export type QuorumProcResult =
  | {
      readonly _tag: "exited";
      readonly code: number;
      readonly out: string;
      readonly err: string;
    }
  | { readonly _tag: "timeout" }
  | { readonly _tag: "mem-cap"; readonly detail: string }
  | { readonly _tag: "spawn-error"; readonly detail: string };
export type QuorumErrorCode =
  | "invalid-input"
  | "unexpected-axiom"
  | "spoofing"
  | "budget-exceeded"
  | "process-failed"
  | "timeout";
export interface QuorumStage<R, Err> {
  readonly report: R;
  readonly leanBin: string;
  readonly run: (
    lbl: string,
    cmd: string,
    args: ReadonlyArray<string>
  ) => Effect.Effect<{ readonly out: string; readonly err: string }, Err>;
  readonly runRaw: (
    d: string,
    cmd: string,
    args: ReadonlyArray<string>,
    env: Readonly<Record<string, string>>,
    ms: number
  ) => Effect.Effect<QuorumProcResult>;
}
interface BaseCfg {
  readonly expectedAxioms?: ReadonlyArray<string> | undefined;
  readonly timeoutMs?: number | undefined;
}
export interface QuorumHost<
  Cfg extends BaseCfg,
  Req extends { readonly moduleName: string },
  R extends C.VerificationReceipt,
  Rep extends { readonly receipt: R },
  Err,
  Id,
  Svc,
> {
  readonly service: Context.Service<Id, Svc>;
  readonly toolchain: string;
  readonly defaultThreads: number;
  readonly makeError: (m: string, code: QuorumErrorCode, msg: string) => Err;
  readonly retagError: (err: Err) => Err;
  readonly withReceipt: (report: Rep, receipt: C.VerificationReceipt) => Rep;
  readonly makeService: (
    audit: (req: Req) => Effect.Effect<Rep, Err>,
    verify: (req: Req) => Effect.Effect<R, Err>
  ) => Svc;
  readonly prepare: (
    cfg: Cfg
  ) => Effect.Effect<
    (
      req: Req,
      strict: boolean,
      onStage: (s: QuorumStage<Rep, Err>) => Effect.Effect<Rep, Err>
    ) => Effect.Effect<Rep, Err>,
    never,
    CPS.ChildProcessSpawner | FS.FileSystem | Scope.Scope
  >;
}

const BACKEND: C.VerifierBackendKind = "independent-kernel";
const MIN_ENV = { PATH: "/usr/bin:/bin" };
const encCfg = S.encodeSync(
  S.fromJsonString(
    S.Struct({
      ...Q.NanodaAxiomConfig.fields,
      export_file_path: S.String,
      use_stdin: S.Literal(false),
      nat_extension: S.Literal(true),
      string_extension: S.Literal(true),
      print_success_message: S.Literal(true),
      num_threads: S.Int,
    })
  )
);
const decOut = S.decodeUnknownOption(
  S.fromJsonString(
    S.Struct({
      verdict: S.optionalKey(C.QuorumCheckerVerdict),
      digest: S.optionalKey(C.Sha256Digest),
      axioms: S.optionalKey(S.Array(C.WellFormedString)),
    })
  )
);
const fbV = (
  kind: IndependentKernelBinaryKind,
  code: number
): C.QuorumCheckerVerdict => {
  if (code === 0) return "accept";
  return kind !== "nanoda" && code >= 3 ? "error" : "reject";
};
const badCfg = (msg: string, code: QuorumErrorCode = "invalid-input") => ({
  ok: false as const,
  code,
  msg,
});
export const measuredTcbFits: {
  (tcbLoc: number): (budget: number) => boolean;
  (tcbLoc: number, budget: number): boolean;
} = dual(
  2,
  (tcbLoc: number, budget: number) =>
    isNN(tcbLoc) &&
    isPos(budget) &&
    budget <= C.DEFAULT_DE_BRUIJN_BUDGET_LOC &&
    tcbLoc <= budget
);
export const checkCfg = <Req, Err>(
  c: BaseCfg & IndependentKernelOptions<Req, Err>
) => {
  const [budget, ms] = [
    c.deBruijnBudgetLoc ?? C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
    c.checkerTimeoutMs ?? c.timeoutMs ?? 60_000,
  ];
  if (
    !isPos(budget) ||
    budget > C.DEFAULT_DE_BRUIJN_BUDGET_LOC ||
    !Number.isFinite(ms) ||
    ms <= 0
  )
    return badCfg("Invalid budget or checkerTimeoutMs");
  if (Arr.some(c.expectedAxioms ?? [], (a) => !STD_AX.has(a)))
    return badCfg("Forbidden expected axiom", "unexpected-axiom");
  if (c.receiptHmacKey !== undefined && !C.isUsableHmacKey(c.receiptHmacKey))
    return badCfg("Receipt HMAC key is blank or malformed");
  if (c.checkers.length < 2) return badCfg("At least two checkers required");
  if (c.leanExportCommand && !P.isAbsolute(c.leanExportCommand))
    return badCfg("leanExportCommand must be absolute");
  if (
    c.exportDeclarations !== undefined &&
    (c.exportDeclarations.length === 0 ||
      !Arr.every(c.exportDeclarations, isWF))
  )
    return badCfg("Invalid exportDeclarations");
  if (c.compareArtifact && c.compareExportPath)
    return badCfg("Specify compareArtifact or compareExportPath, not both");
  if (c.compareExportPath && !P.isAbsolute(c.compareExportPath))
    return badCfg("compareExportPath must be absolute");
  if (c.compareArtifact && !Q.validateLeanExportArtifact(c.compareArtifact))
    return badCfg("Invalid compareArtifact export", "spoofing");
  const pf = c.preFilter;
  if (
    pf &&
    (!P.isAbsolute(pf.command) ||
      (pf.timeoutMs !== undefined &&
        (!Number.isFinite(pf.timeoutMs) || pf.timeoutMs <= 0)))
  )
    return badCfg("Invalid preFilter config");
  const hasCmp =
    c.compareArtifact !== undefined || c.compareExportPath !== undefined;
  const hasCompareChecker = Arr.some(
    c.checkers,
    (ch) => ch.kind === "con-leche" || ch.kind === "con-ron"
  );
  if (c.requireCompare === true && !hasCmp)
    return badCfg("compare artifact required");
  if ((hasCmp || c.requireCompare === true) && !hasCompareChecker)
    return badCfg("compare requires a con-leche or con-ron checker");
  const ids = new Set<string>();
  const kinds = new Set<IndependentKernelBinaryKind>();
  for (const ch of c.checkers) {
    if (!isWF(ch.kernelId) || !isWF(ch.kernelFamily))
      return badCfg("Invalid checker id or family");
    if (/slean/iu.test(ch.kernelId) || /slean/iu.test(ch.kernelFamily))
      return badCfg("slean-kcheck may only run as a non-TCB preFilter");
    if (ids.has(ch.kernelId)) return badCfg(`Duplicate ID: ${ch.kernelId}`);
    ids.add(ch.kernelId);
    if (ch.nominalLoc !== undefined && !isPos(ch.nominalLoc))
      return badCfg(`Positive integer nominalLoc required for ${ch.kernelId}`);
    if (ch.kind !== "runner" && ch.kind !== "wasm") {
      if (kinds.has(ch.kind)) return badCfg(`Duplicate backend: ${ch.kind}`);
      kinds.add(ch.kind);
      if (
        !P.isAbsolute(ch.command) ||
        (ch.jobs !== undefined && !isPos(ch.jobs))
      )
        return badCfg(`Invalid binary checker: ${ch.kernelId}`);
      if (
        ch.requireCompare === true &&
        (ch.kind === "nanoda" || ch.kind === "proofseam-kcheck")
      )
        return badCfg(`Checker ${ch.kernelId} does not support compare`);
      if (ch.requireCompare === true && !hasCmp)
        return badCfg(`Checker ${ch.kernelId} requires compare artifact`);
    }
  }
  return { ok: true as const, budget, ms };
};
interface ExecOut {
  readonly report: Report;
  readonly compareMatched: boolean;
  readonly detail: string;
}
const failQuorum = (
  execs: ReadonlyArray<ExecOut>,
  art: Q.LeanExportArtifact,
  outcome: string
): readonly [QuorumErrorCode, string] => {
  const rs = Arr.map(execs, (e) => e.report);
  const sum = Arr.join(
    Arr.map(
      execs,
      (e) => `${e.report.kernelId}=${e.report.verdict}(${e.detail})`
    ),
    ", "
  );
  if (
    Arr.some(rs, (r) => Arr.some(r.axioms, (a) => !PERMITTED.has(a))) ||
    Arr.some(execs, (e) => e.detail === "unexpected-axiom")
  )
    return ["unexpected-axiom", sum];
  if (Arr.some(rs, (r) => r.digest !== art.expectedDigest))
    return ["spoofing", sum];
  if (outcome === "Disagreement") return ["spoofing", sum];
  return Arr.some(rs, (r) => r.verdict === "timeout")
    ? ["timeout", sum]
    : ["process-failed", sum];
};
export const checkerArgs = ({
  ch,
  dir,
  index,
  exportPath,
  threads,
}: {
  readonly ch: IndependentKernelBinaryChecker;
  readonly dir: string;
  readonly index: number;
  readonly exportPath: string;
  readonly threads: number;
}) => {
  if (ch.kind === "nanoda")
    return [P.join(dir, `nanoda-${String(index)}.json`)];
  if (ch.kind === "proofseam-kcheck")
    return [
      "--strict-axioms",
      ...Arr.flatMap(Q.NANODA_STRICT_AXIOM_CONFIG.permitted_axioms, (a) => [
        "--allow-axiom",
        a,
      ]),
      exportPath,
    ];
  return ["--verified", `--jobs=${String(ch.jobs ?? threads)}`, exportPath];
};

const kcheckSuccess =
  /^ok format=3\.1\.0 lean=4\.\d+\.\d+ names=\d+ levels=\d+ exprs=\d+ decls=([1-9]\d*) axioms=(\d+) defs=\d+ thms=\d+ opaques=\d+ quots=\d+ inductives=\d+ ctors=\d+ recs=\d+$/u;

const kcheckVerdict = (
  code: number,
  out: string,
  stderr: string,
  axioms: ReadonlyArray<string>
): readonly [C.QuorumCheckerVerdict, string | undefined] => {
  if (code === 1) return ["reject", undefined];
  if (code === 3) return ["error", "unexpected-axiom"];
  if (code !== 0 || Str.trim(stderr).length > 0) return ["error", undefined];
  if (Arr.some(axioms, (a) => !PERMITTED.has(a)))
    return ["error", "unexpected-axiom"];
  const m = kcheckSuccess.exec(out);
  return m !== null && Number(m[2]) === axioms.length
    ? ["accept", undefined]
    : ["error", undefined];
};

export const parseOut = ({
  kind,
  code,
  raw,
  stderr,
  dig,
  axioms,
}: {
  readonly kind: IndependentKernelBinaryKind;
  readonly code: number;
  readonly raw: string;
  readonly stderr: string;
  readonly dig: C.Sha256Digest;
  readonly axioms: ReadonlyArray<string>;
}): {
  readonly verdict: C.QuorumCheckerVerdict;
  readonly digest: C.Sha256Digest;
  readonly axioms: ReadonlyArray<string>;
  readonly detail?: string | undefined;
} => {
  const t = Str.trim(raw);
  if (kind === "proofseam-kcheck") {
    const [verdict, detail] = kcheckVerdict(code, t, stderr, axioms);
    return { verdict, digest: dig, axioms, detail };
  }
  const fb = fbV(kind, code);
  if (!Str.startsWith("{")(t) || !Str.endsWith("}")(t))
    return {
      verdict: kind === "nanoda" && code === 0 && t === "" ? "reject" : fb,
      digest: dig,
      axioms,
    };
  const dec = decOut(t);
  if (Option.isNone(dec))
    return { verdict: "reject" as const, digest: dig, axioms };
  return {
    verdict: code !== 0 ? fb : (dec.value.verdict ?? fb),
    digest: dec.value.digest ?? dig,
    axioms: dec.value.axioms ?? axioms,
  };
};

export const createIndependentKernelVerifierLayer =
  <
    Cfg extends BaseCfg,
    Req extends { readonly moduleName: string },
    R extends C.VerificationReceipt,
    Rep extends { readonly receipt: R },
    Err,
    Id,
    Svc,
  >(
    host: QuorumHost<Cfg, Req, R, Rep, Err, Id, Svc>
  ) =>
  (
    cfg: Cfg & IndependentKernelOptions<Req, Err>
  ): Layer.Layer<Id, never, CPS.ChildProcessSpawner | FS.FileSystem> =>
    Layer.effect(
      host.service,
      Effect.gen(function* () {
        const fs = yield* FS.FileSystem;
        const runAudited = yield* host.prepare(cfg);
        const runMode =
          (strictMode: boolean) =>
          (req: Req): Effect.Effect<Rep, Err> =>
            Effect.gen(function* () {
              const m = req.moduleName;
              const vc = checkCfg(cfg);
              const fail = (c: QuorumErrorCode, msg: string) =>
                Effect.fail(host.makeError(m, c, msg));
              if (!vc.ok) return yield* fail(vc.code, vc.msg);
              const onStage = (
                stage: QuorumStage<Rep, Err>
              ): Effect.Effect<Rep, Err> =>
                Effect.scoped(
                  Effect.gen(function* () {
                    const measuredLoc = stage.report.receipt.tcbLoc;
                    if (!measuredTcbFits(measuredLoc, vc.budget))
                      return yield* fail(
                        "budget-exceeded",
                        `Measured TCB LOC ${String(measuredLoc)} exceeds ${String(vc.budget)}`
                      );
                    const qRaw = yield* fs.makeTempDirectoryScoped({
                      prefix: "ps-quorum-",
                    });
                    const qDir = realpathSync(qRaw);
                    const comparePath = cfg.compareExportPath;
                    const rawCmp = comparePath
                      ? yield* Effect.try({
                          try: () => readUtf8Strict(comparePath),
                          catch: (e) =>
                            host.makeError(m, "invalid-input", String(e)),
                        })
                      : undefined;
                    const cmp =
                      rawCmp !== undefined
                        ? {
                            payload: rawCmp,
                            expectedDigest: C.sha256Digest(rawCmp),
                          }
                        : cfg.compareArtifact;
                    if (cmp && !Q.validateLeanExportArtifact(cmp))
                      return yield* fail(
                        "spoofing",
                        "Invalid compare artifact"
                      );
                    const cmpPath = cmp
                      ? P.join(qDir, "compare.ndjson")
                      : undefined;
                    if (cmp)
                      yield* fs.writeFileString(
                        P.join(qRaw, "compare.ndjson"),
                        cmp.payload
                      );
                    const rawExpBin =
                      cfg.leanExportCommand ??
                      P.join(P.dirname(stage.leanBin), "leanexport");
                    const expIdent = resolveExecutableIdentity({
                      command: rawExpBin,
                    });
                    if (Result.isFailure(expIdent))
                      return yield* fail(
                        "process-failed",
                        `Missing lean4export: ${rawExpBin}`
                      );
                    const expBin = expIdent.success.path;
                    const decls =
                      cfg.exportDeclarations ??
                      Arr.map(stage.report.receipt.claims, (c) => c.name);
                    const exp = yield* stage.run(
                      "lean4export",
                      expBin,
                      decls.length > 0 ? [m, "--", ...decls] : [m]
                    );
                    if (Str.trim(exp.err) !== "")
                      return yield* fail(
                        "process-failed",
                        `lean4export stderr: ${Str.slice(-1000)(exp.err)}`
                      );
                    const art: Q.LeanExportArtifact = {
                      payload: exp.out,
                      expectedDigest: C.sha256Digest(exp.out),
                    };
                    const expIdx = Q.parseLeanExportArtifact({
                      artifact: art,
                      collectIndex: false,
                    });
                    if (expIdx === undefined)
                      return yield* fail(
                        "spoofing",
                        "Corrupted or invalid lean4export artifact"
                      );
                    const ax = Arr.sort(
                      Arr.fromIterable(expIdx.axioms),
                      Order.String
                    );
                    if (Arr.some(ax, (a) => !PERMITTED.has(a)))
                      return yield* fail(
                        "unexpected-axiom",
                        `Unpermitted axioms: ${Arr.join(ax, ",")}`
                      );
                    const missingClaims = Arr.filter(
                      stage.report.receipt.claims,
                      (c) => !expIdx.theorems.has(c.name)
                    );
                    if (missingClaims.length > 0)
                      return yield* fail(
                        "spoofing",
                        `Export missing claimed theorems: ${Arr.join(
                          Arr.map(missingClaims, (c) => c.name),
                          ","
                        )}`
                      );
                    const cmpResult = cmp
                      ? Q.compareLeanExportStatements({
                          actual: art,
                          expected: cmp,
                          requiredClaims: Arr.map(
                            stage.report.receipt.claims,
                            (c) => c.name
                          ),
                        })
                      : undefined;
                    if (cmpResult && !cmpResult.ok)
                      return yield* fail(
                        "spoofing",
                        `compare statement mismatch: ${cmpResult.reason}`
                      );
                    yield* fs.writeFileString(
                      P.join(qRaw, "export.ndjson"),
                      art.payload
                    );
                    const expPath = P.join(qDir, "export.ndjson");
                    const pf = cfg.preFilter
                      ? yield* stage.runRaw(
                          qDir,
                          cfg.preFilter.command,
                          [expPath],
                          { ...MIN_ENV, SLEAN_CDN: "0" },
                          cfg.preFilter.timeoutMs ?? vc.ms
                        )
                      : undefined;
                    if (pf?._tag === "timeout")
                      return yield* fail(
                        "timeout",
                        "slean-kcheck pre-filter timed out (non-TCB)"
                      );
                    if (pf?._tag === "mem-cap")
                      return yield* fail(
                        "budget-exceeded",
                        `slean-kcheck pre-filter: ${pf.detail}`
                      );
                    if (pf && (pf._tag === "spawn-error" || pf.code !== 0))
                      return yield* fail(
                        "process-failed",
                        "slean-kcheck pre-filter rejected (non-TCB)"
                      );
                    const pfTag = pf
                      ? "; prefilter=pass(non-tcb,SLEAN_CDN=0)"
                      : "";
                    yield* Effect.forEach(
                      cfg.checkers,
                      (ch, i) =>
                        ch.kind === "nanoda"
                          ? fs.writeFileString(
                              P.join(qRaw, `nanoda-${String(i)}.json`),
                              encCfg({
                                ...Q.NANODA_STRICT_AXIOM_CONFIG,
                                export_file_path: expPath,
                                use_stdin: false,
                                nat_extension: true,
                                string_extension: true,
                                print_success_message: true,
                                num_threads: ch.jobs ?? host.defaultThreads,
                              })
                            )
                          : Effect.void,
                      { concurrency: 1 }
                    );
                    const execs = yield* Effect.forEach(
                      cfg.checkers,
                      (ch, i): Effect.Effect<ExecOut, Err> =>
                        Effect.gen(function* () {
                          const entryBase = {
                            kernelId: ch.kernelId,
                            digest: art.expectedDigest,
                            axioms: [...ax],
                          };
                          if (ch.kind === "wasm") {
                            const r = yield* Effect.result(ch.replay(art));
                            return r._tag === "Failure"
                              ? {
                                  report: { ...entryBase, verdict: "error" },
                                  compareMatched: false,
                                  detail: "unavailable",
                                }
                              : {
                                  report: { ...entryBase, verdict: r.success },
                                  compareMatched: false,
                                  detail: r.success,
                                };
                          }
                          if (ch.kind === "runner") {
                            const r = yield* Effect.result(
                              ch.run({
                                request: req,
                                artifact: art,
                                compareArtifact: cmp,
                                exportPath: expPath,
                                comparePath: cmpPath,
                                timeoutMs: vc.ms,
                              })
                            );
                            if (r._tag === "Failure")
                              return {
                                report: { ...entryBase, verdict: "error" },
                                compareMatched: false,
                                detail: "runner-failed",
                              };
                            if (r.success.kernelId !== ch.kernelId)
                              return yield* fail(
                                "spoofing",
                                `Runner kernelId mismatch: expected ${ch.kernelId}, got ${r.success.kernelId}`
                              );
                            return {
                              report: r.success,
                              compareMatched: false,
                              detail: r.success.verdict,
                            };
                          }
                          const res = yield* stage.runRaw(
                            qDir,
                            ch.command,
                            checkerArgs({
                              ch,
                              dir: qDir,
                              index: i,
                              exportPath: expPath,
                              threads: host.defaultThreads,
                            }),
                            MIN_ENV,
                            vc.ms
                          );
                          if (res._tag === "mem-cap")
                            return yield* fail(
                              "budget-exceeded",
                              `${ch.kernelId}: ${res.detail}`
                            );
                          if (res._tag === "timeout")
                            return {
                              report: { ...entryBase, verdict: "timeout" },
                              compareMatched: false,
                              detail: "timeout",
                            };
                          if (res._tag === "spawn-error")
                            return {
                              report: { ...entryBase, verdict: "error" },
                              compareMatched: false,
                              detail: res.detail,
                            };
                          const p = parseOut({
                            kind: ch.kind,
                            code: res.code,
                            raw: res.out,
                            stderr: res.err,
                            dig: art.expectedDigest,
                            axioms: ax,
                          });
                          return {
                            report: {
                              kernelId: ch.kernelId,
                              verdict: p.verdict,
                              digest: p.digest,
                              axioms: [...p.axioms],
                            },
                            compareMatched:
                              cmpPath !== undefined &&
                              (ch.kind === "con-leche" ||
                                ch.kind === "con-ron") &&
                              p.verdict === "accept",
                            detail:
                              p.detail ??
                              (Str.trim(res.err || res.out) ||
                                `exit ${String(res.code)}`),
                          };
                        }),
                      { concurrency: 4 }
                    );
                    const reqSpecs = Arr.map(cfg.checkers, (ch) => ({
                      kernelId: ch.kernelId,
                      kernelFamily: ch.kernelFamily,
                      toolchain: ch.toolchain ?? host.toolchain,
                    }));
                    const out = Q.evaluateKernelQuorum({
                      artifact: art,
                      required: reqSpecs,
                      reports: Arr.map(execs, (e) => e.report),
                    });
                    if (out !== "Proven") {
                      const [code, detail] = failQuorum(execs, art, out);
                      return yield* fail(
                        code,
                        `Independent kernel quorum ${out}: ${detail}`
                      );
                    }
                    const comparedIds = Arr.flatMap(execs, (e) =>
                      e.compareMatched ? [e.report.kernelId] : []
                    );
                    if (cmpPath !== undefined && comparedIds.length === 0)
                      return yield* fail(
                        "spoofing",
                        "No compare-capable checker accepted the export"
                      );
                    const cmpTag =
                      comparedIds.length > 0
                        ? `matched(${Arr.join(comparedIds, ",")})`
                        : "none";
                    const checkerLocTag = Arr.join(
                      Arr.map(
                        cfg.checkers,
                        (k) =>
                          `${k.kernelId}:${k.nominalLoc === undefined ? "unmeasured" : String(k.nominalLoc)}`
                      ),
                      ","
                    );
                    const suffix = `; quorum=proven(${Arr.join(
                      Arr.map(reqSpecs, (k) => k.kernelId),
                      ","
                    )}); families=${Arr.join(Arr.dedupe(Arr.map(reqSpecs, (k) => k.kernelFamily)), ",")}; export=${art.expectedDigest}; compare=${cmpTag}; tcbLoc=${String(measuredLoc)}/${String(vc.budget)}; checkerNominalLoc=${checkerLocTag}${pfTag}`;
                    const secret = cfg.receiptHmacKey;
                    const { policy } = stage.report.receipt;
                    const derived = C.deriveReceipt({
                      parent: stage.report.receipt,
                      patch: {
                        backend: BACKEND,
                        tcbLoc: measuredLoc,
                        deBruijnBudgetLoc: vc.budget,
                        ...(policy === undefined
                          ? {}
                          : {
                              policy: C.makeVerificationPolicy({
                                ...policy,
                                maxTcbLoc: vc.budget,
                              }),
                            }),
                        claims: Arr.map(stage.report.receipt.claims, (c) => ({
                          ...c,
                          evidence: `${c.evidence}${suffix}`,
                        })),
                        mode: strictMode ? "strict" : "diagnostic",
                      },
                      ...(secret === undefined ? {} : { secret }),
                    });
                    if (Result.isFailure(derived))
                      return yield* fail(
                        "spoofing",
                        `Parent receipt rejected: ${derived.failure}`
                      );
                    return host.withReceipt(stage.report, derived.success);
                  })
                ).pipe(
                  Effect.catchTag("PlatformError", (e) =>
                    fail(
                      "process-failed",
                      e instanceof Error ? e.message : "filesystem error"
                    )
                  )
                );
              return yield* runAudited(req, strictMode, onStage).pipe(
                Effect.mapError(host.retagError)
              );
            });
        const strictRun = runMode(true);
        return host.makeService(runMode(false), (req) =>
          Effect.map(strictRun(req), (r) => r.receipt)
        );
      })
    );
