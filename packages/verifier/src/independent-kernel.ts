import { accessSync, constants, realpathSync, statSync } from "node:fs";
import * as P from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import type * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import type * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import type * as Scope from "effect/Scope";
import * as Str from "effect/String";

import * as Q from "./nanoda-quorum.ts";

export type IndependentKernelBinaryKind = "nanoda" | "con-leche" | "con-ron";
interface Meta {
  readonly kernelId: string;
  readonly kernelFamily: string;
  readonly toolchain?: string | undefined;
  readonly tcbLoc: number;
}
export interface IndependentKernelBinaryChecker extends Meta {
  readonly kind: IndependentKernelBinaryKind;
  readonly command: string;
  readonly requireCompare?: boolean | undefined;
  readonly jobs?: number | undefined;
}
export interface IndependentKernelWasmChecker extends Meta {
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
export interface IndependentKernelCustomChecker<Req, Err> extends Meta {
  readonly kind: "runner";
  readonly run: (
    input: IndependentKernelRunnerInput<Req>
  ) => Effect.Effect<typeof Q.NanodaReport.Type, Err>;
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
  readonly meanBeanTcbLoc?: number | undefined;
  readonly checkerTimeoutMs?: number | undefined;
  readonly requireCompare?: boolean | undefined;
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
type RunRaw = (
  d: string,
  cmd: string,
  args: ReadonlyArray<string>,
  env: Readonly<Record<string, string>>,
  ms: number
) => Effect.Effect<QuorumProcResult>;
type RunFn<Err> = (
  lbl: string,
  cmd: string,
  args: ReadonlyArray<string>
) => Effect.Effect<{ readonly out: string; readonly err: string }, Err>;
export interface QuorumStage<Report, Err> {
  readonly report: Report;
  readonly leanBin: string;
  readonly run: RunFn<Err>;
  readonly runRaw: RunRaw;
}
interface BaseCfg {
  readonly expectedAxioms?: ReadonlyArray<string> | undefined;
  readonly timeoutMs?: number | undefined;
}
export interface QuorumHost<
  Cfg extends BaseCfg,
  Req extends { readonly moduleName: string },
  R extends C.VerificationReceipt,
  Report extends { readonly receipt: R },
  Err,
  Id,
  Svc,
> {
  readonly service: Context.Service<Id, Svc>;
  readonly toolchain: string;
  readonly defaultThreads: number;
  readonly makeError: (m: string, code: QuorumErrorCode, msg: string) => Err;
  readonly retagError: (err: Err) => Err;
  readonly withReceipt: (report: Report, receipt: R) => Report;
  readonly makeService: (
    audit: (req: Req) => Effect.Effect<Report, Err>,
    verify: (req: Req) => Effect.Effect<R, Err>
  ) => Svc;
  readonly prepare: (
    cfg: Cfg
  ) => Effect.Effect<
    (
      req: Req,
      strict: boolean,
      onStage: (s: QuorumStage<Report, Err>) => Effect.Effect<Report, Err>
    ) => Effect.Effect<Report, Err>,
    never,
    CPS.ChildProcessSpawner | FS.FileSystem | Scope.Scope
  >;
}

const BACKEND: C.VerifierBackendKind = "independent-kernel";
const STD_AX = new Set<string>(C.STANDARD_KERNEL_AXIOMS);
const PERMITTED = new Set<string>(
  Q.NANODA_STRICT_AXIOM_CONFIG.permitted_axioms
);
const MIN_ENV = { PATH: "/usr/bin:/bin" };
const encCfg = Schema.encodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      ...Q.NanodaAxiomConfig.fields,
      export_file_path: Schema.String,
      use_stdin: Schema.Literal(false),
      nat_extension: Schema.Literal(true),
      string_extension: Schema.Literal(true),
      print_success_message: Schema.Literal(true),
      num_threads: Schema.Int,
    })
  )
);
const decJson = Schema.decodeUnknownOption(Schema.fromJsonString(Schema.Json));
const decStr = Schema.decodeUnknownOption(
  Schema.Struct({
    in: Schema.Int,
    str: Schema.Struct({ pre: Schema.Int, str: Schema.String }),
  })
);
const decNum = Schema.decodeUnknownOption(
  Schema.Struct({
    in: Schema.Int,
    num: Schema.Struct({ pre: Schema.Int, i: Schema.Int }),
  })
);
const decAx = Schema.decodeUnknownOption(
  Schema.Struct({ axiom: Schema.Struct({ name: Schema.Int }) })
);
const decThm = Schema.decodeUnknownOption(
  Schema.Struct({ thm: Schema.Struct({ name: Schema.Int }) })
);
const decOut = Schema.decodeUnknownOption(
  Schema.fromJsonString(
    Schema.Struct({
      verdict: Schema.optionalKey(C.QuorumCheckerVerdict),
      digest: Schema.optionalKey(C.Sha256Digest),
      axioms: Schema.optionalKey(Schema.Array(C.WellFormedString)),
    })
  )
);
const isNN = (n: number) => Number.isSafeInteger(n) && n >= 0;
const isPos = (n: number) => Number.isSafeInteger(n) && n > 0;
const isWF = Schema.is(C.WellFormedString);
const isExec = (p: string) => {
  const st = statSync(p, { throwIfNoEntry: false });
  return (
    st !== undefined &&
    st.isFile() &&
    Result.isSuccess(Result.try(() => accessSync(p, constants.X_OK)))
  );
};
const fbV = (
  kind: IndependentKernelBinaryKind,
  code: number
): C.QuorumCheckerVerdict => {
  if (code === 0) return "accept";
  return kind !== "nanoda" && code >= 3 ? "error" : "reject";
};
const extractExportDecls = (payload: string) => {
  const names = [""];
  const axioms = new Set<string>();
  const theorems = new Set<string>();
  const body = Str.endsWith("\n")(payload)
    ? Str.slice(0, -1)(payload)
    : payload;
  for (const line of Str.split("\n")(body)) {
    const j = decJson(line);
    if (Option.isNone(j)) continue;
    const [ns, nn, ax, th] = [
      decStr(j.value),
      decNum(j.value),
      decAx(j.value),
      decThm(j.value),
    ];
    if (Option.isSome(ns))
      names[ns.value.in] = names[ns.value.str.pre]
        ? `${names[ns.value.str.pre]}.${ns.value.str.str}`
        : ns.value.str.str;
    else if (Option.isSome(nn))
      names[nn.value.in] = names[nn.value.num.pre]
        ? `${names[nn.value.num.pre]}.${String(nn.value.num.i)}`
        : String(nn.value.num.i);
    else if (Option.isSome(ax) && names[ax.value.axiom.name])
      axioms.add(names[ax.value.axiom.name] ?? "");
    else if (Option.isSome(th) && names[th.value.thm.name])
      theorems.add(names[th.value.thm.name] ?? "");
  }
  return { axioms: Arr.sort(Arr.fromIterable(axioms), Order.String), theorems };
};
const badCfg = (msg: string, code: QuorumErrorCode = "invalid-input") => ({
  ok: false as const,
  code,
  msg,
});
const checkCfg = <Req, Err>(
  c: BaseCfg & IndependentKernelOptions<Req, Err>
) => {
  const [budget, mb, ms] = [
    c.deBruijnBudgetLoc ?? C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
    c.meanBeanTcbLoc ?? 0,
    c.checkerTimeoutMs ?? c.timeoutMs ?? 60_000,
  ];
  if (
    !isPos(budget) ||
    budget > C.DEFAULT_DE_BRUIJN_BUDGET_LOC ||
    !isNN(mb) ||
    !Number.isFinite(ms) ||
    ms <= 0
  )
    return badCfg("Invalid budget, meanBeanTcbLoc, or checkerTimeoutMs");
  if (Arr.some(c.expectedAxioms ?? [], (a) => !STD_AX.has(a)))
    return badCfg("Forbidden expected axiom", "unexpected-axiom");
  if (c.checkers.length === 0) return badCfg("At least one checker required");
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
  let locMax = mb;
  for (const ch of c.checkers) {
    if (!isWF(ch.kernelId) || !isWF(ch.kernelFamily))
      return badCfg("Invalid checker id or family");
    if (/slean/iu.test(ch.kernelId) || /slean/iu.test(ch.kernelFamily))
      return badCfg("slean-kcheck may only run as a non-TCB preFilter");
    if (ids.has(ch.kernelId)) return badCfg(`Duplicate ID: ${ch.kernelId}`);
    ids.add(ch.kernelId);
    if (!isPos(ch.tcbLoc))
      return badCfg(`Positive integer tcbLoc required for ${ch.kernelId}`);
    if (ch.tcbLoc > locMax) locMax = ch.tcbLoc;
    if (
      ch.kind === "nanoda" ||
      ch.kind === "con-leche" ||
      ch.kind === "con-ron"
    ) {
      if (
        !P.isAbsolute(ch.command) ||
        (ch.jobs !== undefined && !isPos(ch.jobs))
      )
        return badCfg(`Invalid binary checker: ${ch.kernelId}`);
      if (ch.requireCompare === true && ch.kind === "nanoda")
        return badCfg(`Checker ${ch.kernelId} does not support compare`);
      if (ch.requireCompare === true && !hasCmp)
        return badCfg(`Checker ${ch.kernelId} requires compare artifact`);
    }
  }
  return locMax > budget
    ? badCfg(
        `Checker TCB LOC ${String(locMax)} exceeds ${String(budget)}`,
        "budget-exceeded"
      )
    : { ok: true as const, budget, checkerTcbLoc: locMax, ms };
};
interface ExecOut {
  readonly report: typeof Q.NanodaReport.Type;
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
  if (Arr.some(rs, (r) => Arr.some(r.axioms, (a) => !PERMITTED.has(a))))
    return ["unexpected-axiom", sum];
  if (Arr.some(rs, (r) => r.digest !== art.expectedDigest))
    return ["spoofing", sum];
  if (outcome === "Disagreement") return ["spoofing", sum];
  return Arr.some(rs, (r) => r.verdict === "timeout")
    ? ["timeout", sum]
    : ["process-failed", sum];
};
const parseOut = (
  kind: IndependentKernelBinaryKind,
  code: number,
  raw: string,
  digest: C.Sha256Digest,
  axioms: ReadonlyArray<string>
) => {
  const fb = fbV(kind, code);
  const t = Str.trim(raw);
  if (!Str.startsWith("{")(t) || !Str.endsWith("}")(t)) {
    const verdict = kind === "nanoda" && code === 0 && t === "" ? "reject" : fb;
    return { verdict, digest, axioms };
  }
  const dec = decOut(t);
  if (Option.isNone(dec)) return { verdict: "reject" as const, digest, axioms };
  const verdict = code !== 0 ? fb : (dec.value.verdict ?? fb);
  return {
    verdict,
    digest: dec.value.digest ?? digest,
    axioms: dec.value.axioms ?? axioms,
  };
};

export const createIndependentKernelVerifierLayer =
  <
    Cfg extends BaseCfg,
    Req extends { readonly moduleName: string },
    R extends C.VerificationReceipt,
    Report extends { readonly receipt: R },
    Err,
    Id,
    Svc,
  >(
    host: QuorumHost<Cfg, Req, R, Report, Err, Id, Svc>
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
          (strict: boolean) =>
          (req: Req): Effect.Effect<Report, Err> =>
            Effect.gen(function* () {
              const m = req.moduleName;
              const vc = checkCfg(cfg);
              const fail = (c: QuorumErrorCode, msg: string) =>
                Effect.fail(host.makeError(m, c, msg));
              if (!vc.ok) return yield* fail(vc.code, vc.msg);
              const onStage = (
                stage: QuorumStage<Report, Err>
              ): Effect.Effect<Report, Err> =>
                Effect.scoped(
                  Effect.gen(function* () {
                    const totalLoc =
                      stage.report.receipt.tcbLoc + vc.checkerTcbLoc;
                    if (totalLoc > vc.budget)
                      return yield* fail(
                        "budget-exceeded",
                        `Total TCB LOC ${String(totalLoc)} exceeds ${String(vc.budget)}`
                      );
                    const qRaw = yield* fs.makeTempDirectoryScoped({
                      prefix: "ps-quorum-",
                    });
                    const qDir = realpathSync(qRaw);
                    const rawCmp = cfg.compareExportPath
                      ? yield* fs
                          .readFileString(cfg.compareExportPath)
                          .pipe(
                            Effect.mapError((e) =>
                              host.makeError(m, "invalid-input", e.message)
                            )
                          )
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
                    const expBin =
                      cfg.leanExportCommand ??
                      P.join(P.dirname(stage.leanBin), "leanexport");
                    if (!P.isAbsolute(expBin) || !isExec(expBin))
                      return yield* fail(
                        "process-failed",
                        `Missing lean4export: ${expBin}`
                      );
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
                    if (!Q.validateLeanExportArtifact(art))
                      return yield* fail(
                        "spoofing",
                        "Corrupted or invalid lean4export artifact"
                      );
                    const exported = extractExportDecls(art.payload);
                    const ax = exported.axioms;
                    if (Arr.some(ax, (a) => !PERMITTED.has(a)))
                      return yield* fail(
                        "unexpected-axiom",
                        `Unpermitted axioms: ${Arr.join(ax, ",")}`
                      );
                    const missingClaims = Arr.filter(
                      stage.report.receipt.claims,
                      (c) => !exported.theorems.has(c.name)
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
                          const base = {
                            kernelId: ch.kernelId,
                            digest: art.expectedDigest,
                            axioms: [...ax],
                          };
                          if (ch.kind === "wasm") {
                            const r = yield* Effect.result(ch.replay(art));
                            return r._tag === "Failure"
                              ? {
                                  report: { ...base, verdict: "error" },
                                  compareMatched: false,
                                  detail: "unavailable",
                                }
                              : {
                                  report: { ...base, verdict: r.success },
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
                                report: { ...base, verdict: "error" },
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
                          const args =
                            ch.kind === "nanoda"
                              ? [P.join(qDir, `nanoda-${String(i)}.json`)]
                              : [
                                  "--verified",
                                  `--jobs=${String(ch.jobs ?? host.defaultThreads)}`,
                                  expPath,
                                ];
                          const res = yield* stage.runRaw(
                            qDir,
                            ch.command,
                            args,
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
                              report: { ...base, verdict: "timeout" },
                              compareMatched: false,
                              detail: "timeout",
                            };
                          if (res._tag === "spawn-error")
                            return {
                              report: { ...base, verdict: "error" },
                              compareMatched: false,
                              detail: res.detail,
                            };
                          const p = parseOut(
                            ch.kind,
                            res.code,
                            res.out,
                            art.expectedDigest,
                            ax
                          );
                          const ranCompare =
                            cmpPath !== undefined && ch.kind !== "nanoda";
                          return {
                            report: {
                              kernelId: ch.kernelId,
                              verdict: p.verdict,
                              digest: p.digest,
                              axioms: [...p.axioms],
                            },
                            compareMatched:
                              ranCompare && p.verdict === "accept",
                            detail:
                              Str.trim(res.err || res.out) ||
                              `exit ${String(res.code)}`,
                          };
                        }),
                      { concurrency: 4 }
                    );
                    const reqSpecs = Arr.map(cfg.checkers, (ch) => ({
                      kernelId: ch.kernelId,
                      kernelFamily: ch.kernelFamily,
                      toolchain: ch.toolchain ?? host.toolchain,
                    }));
                    const out = Q.evaluateNanodaQuorum({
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
                    const suffix = `; quorum=proven(${Arr.join(
                      Arr.map(reqSpecs, (k) => k.kernelId),
                      ","
                    )}); families=${Arr.join(Arr.dedupe(Arr.map(reqSpecs, (k) => k.kernelFamily)), ",")}; export=${art.expectedDigest}; compare=${cmpTag}; checkerTcbLoc=${String(vc.checkerTcbLoc)}/${String(vc.budget)}${pfTag}`;
                    return host.withReceipt(stage.report, {
                      ...stage.report.receipt,
                      backend: BACKEND,
                      tcbLoc: totalLoc,
                      deBruijnBudgetLoc: vc.budget,
                      claims: Arr.map(stage.report.receipt.claims, (c) => ({
                        ...c,
                        evidence: `${c.evidence}${suffix}`,
                      })),
                      mode: strict ? "strict" : "diagnostic",
                    });
                  })
                ).pipe(
                  Effect.catchTag("PlatformError", (e) =>
                    fail(
                      "process-failed",
                      e instanceof Error ? e.message : "filesystem error"
                    )
                  )
                );
              return yield* runAudited(req, strict, onStage).pipe(
                Effect.mapError(host.retagError)
              );
            });
        const strictRun = runMode(true);
        return host.makeService(runMode(false), (req) =>
          Effect.map(strictRun(req), (r) => r.receipt)
        );
      })
    );
