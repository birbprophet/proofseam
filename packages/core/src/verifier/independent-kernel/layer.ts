import { realpathSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import type * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import { readUtf8Strict } from "../../strict-utf8.ts";
import * as Q from "../nanoda-quorum.ts";
import { resolveExecutableIdentity } from "../sandbox.ts";
import {
  checkCfg,
  checkerArgs,
  failQuorum,
  measuredTcbFits,
  nanodaConfig,
  parseOut,
} from "./config.ts";
import {
  type BaseCfg,
  canCompare,
  type ExecOut,
  type IndependentKernelOptions,
  PERMITTED,
  type QuorumErrorCode,
  type QuorumHost,
  type QuorumStage,
} from "./types.ts";

const BACKEND: C.VerifierBackendKind = "independent-kernel";
const MIN_ENV = { PATH: "/usr/bin:/bin" };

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
                              nanodaConfig({
                                path: expPath,
                                jobs: ch.jobs ?? host.defaultThreads,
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
                          const result = (
                            verdict: C.QuorumCheckerVerdict,
                            detail: string
                          ): ExecOut => ({
                            report: { ...entryBase, verdict },
                            compareMatched: false,
                            detail,
                          });
                          if (ch.kind === "wasm") {
                            const r = yield* Effect.result(ch.replay(art));
                            return r._tag === "Failure"
                              ? result("error", "unavailable")
                              : result(r.success, r.success);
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
                              return result("error", "runner-failed");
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
                            return result("timeout", "timeout");
                          if (res._tag === "spawn-error")
                            return result("error", res.detail);
                          const p = parseOut({
                            kind: ch.kind,
                            code: res.code,
                            raw: res.out,
                            stderr: res.err,
                            dig: art.expectedDigest,
                            axioms: ax,
                          });
                          return {
                            report: { ...entryBase, verdict: p.verdict },
                            compareMatched:
                              cmpPath !== undefined &&
                              canCompare(ch) &&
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
                      const [code, detail] = failQuorum({
                        execs,
                        art,
                        outcome: out,
                      });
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
