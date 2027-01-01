import { randomBytes } from "node:crypto";
import { mkdirSync, mkdtempSync, rmSync } from "node:fs";
import { delimiter, join } from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as R from "effect/Result";
import * as Semaphore from "effect/Semaphore";
import * as S from "effect/String";

import * as C from "../contract/index.ts";
import {
  byKey,
  type ProcResult,
  stageEphemeralFiles,
  writeStagedFile,
} from "./proc.ts";
import {
  buildWasm,
  rustCrateStageOps,
  settleWasmResult,
} from "./rust-crate-exec-stages.ts";
import {
  compileLeanAsync,
  expectedScript,
  expectedStatement,
  KERNEL_VECTOR_MODULE,
  type LeancheckerReplayModuleReport,
  modToFile,
  renderCrateAuditScript,
  type ReplayRunResult,
  runLeanAsync,
  runReplayAsync,
  STRICT_LEAN_FLAGS,
  summarizeReplayReport,
  topoWaves,
} from "./rust-crate-lean.ts";
import {
  computeCrateSpecHash,
  type CrateRustRealizationOutcome,
  type PreparedCrateRealization,
  prepareCrateRealization,
} from "./rust-crate-prepare.ts";
import { codeDiag } from "./rust-diagnostics.ts";
import { isolatedTempRoot } from "./rust-guard.ts";
import {
  formatSchemaIssueSummary,
  type NoStdRustRealizationConfig,
} from "./rust-spec.ts";
import { prepareRustSyntax } from "./rust-syntax.ts";
import { probeToolchain, toolchainPinIssues } from "./rust-toolchain.ts";

export { buildWasm, settleWasmResult };

const {
  checkAudit,
  checkKernelVectors,
  checkVecResult,
  compileWaves,
  olean,
  rej,
  runAeneas,
  stageVec,
  trimOut,
} = rustCrateStageOps;

const executeStaged = (
  p: PreparedCrateRealization,
  cfg: Omit<NoStdRustRealizationConfig, "workspaceRoot"> | undefined,
  workspaceRoot: string,
  stage: string,
  wasmAbi: C.WasmAbiSpec | undefined
): E.Effect<CrateRustRealizationOutcome> =>
  E.scoped(
    E.gen(function* () {
      const j = (d: string) => join(stage, d);
      const [ch, chV, chW, ws, leanOut, aeOut] = [
        j("cargo-home"),
        j("cargo-home-vec"),
        j("cargo-home-wasm"),
        j("ws"),
        j("lean"),
        j("aeneas"),
      ];
      for (const d of [ch, chV, chW, ws, leanOut, aeOut])
        mkdirSync(d, { recursive: true, mode: 0o700 });
      const tool = yield* probeToolchain({
        cfg: { ...cfg, workspaceRoot },
        stage,
        cargoHome: ch,
      });
      if ("err" in tool) {
        const drift = S.startsWith("Toolchain provenance drift:")(tool.err);
        const code = drift
          ? "CRATE_TOOLCHAIN_PROVENANCE_DRIFT"
          : "CRATE_TOOLCHAIN_UNAVAILABLE";
        return rej("toolchain", tool.err, {
          coverage: p.coverage,
          diagnostics: [
            codeDiag({ code, message: tool.err }),
            ...p.deadCodeDiags,
          ],
        });
      }
      const t = tool.ok;
      const staged = yield* stageEphemeralFiles({
        files: [
          ...A.map(p.validated.files, (f) => ({
            path: join(ws, f.relativePath),
            data: p.stagedText(f.relativePath),
          })),
          ...A.map(p.validated.leanFiles, (lf) => ({
            path: join(leanOut, modToFile(lf.moduleName)),
            data: p.validated.leanContents.get(lf.relativePath) ?? "",
          })),
        ],
        concurrency: 8,
      });
      if (!staged)
        return rej("validate", "Failed to stage crate files", {
          coverage: p.coverage,
        });
      const crRoot = p.req.crateManifest.crateRoot;
      const crateDir = join(ws, crRoot === "." ? "" : crRoot);
      const crateToml = join(crateDir, "Cargo.toml");
      const crateNorm = S.replace(/-/g, "_")(p.req.crateManifest.crateName);
      const pMod = p.req.crateManifest.leanBundle.proofModuleName;
      const [bLp, aLp, fLp] = [
        A.join([leanOut, ...t.leanPaths], delimiter),
        A.join([aeOut, ...t.leanPaths], delimiter),
        A.join([leanOut, aeOut, ...t.leanPaths], delimiter),
      ];
      const chkF = new Map<string, Fiber.Fiber<ReplayRunResult>>();
      const sem = yield* Semaphore.make(2);
      const replay = (moduleName: string, cwd: string, lp: string) =>
        sem.withPermits(1)(
          runReplayAsync({
            checker: t.checker,
            moduleName,
            fresh: p.freshReplay,
            boundMs: p.maxReplayMs,
            cwd,
            leanPath: lp,
          })
        );
      const aeF = yield* E.forkScoped(
        runAeneas(p, t, stage, ch, aeOut, crateToml, aLp)
      );
      const preW = topoWaves({
        order: A.filter(p.topo.order, (m) => m !== pMod),
        deps: p.bundleDeps,
      });
      const preF = yield* E.forkScoped(
        compileWaves(
          preW,
          t.lean,
          leanOut,
          bLp,
          (bn) => {
            const lf = p.leanFileByName.get(bn);
            return lf ? join(leanOut, modToFile(lf.moduleName)) : undefined;
          },
          (xs) =>
            E.forEach(
              A.filter(xs, (c) => p.leanFileByName.has(c.name)),
              (c) =>
                E.forkScoped(replay(c.name, leanOut, bLp)).pipe(
                  E.tap((f) => E.sync(() => chkF.set(c.name, f)))
                ),
              { concurrency: 2, discard: true }
            )
        )
      );
      const vecF = yield* stageVec(p, t, stage, ws, crateDir, chV);
      if (vecF === "failed")
        return rej("vectors", "Failed to stage vector harness", {
          coverage: p.coverage,
        });
      const wasmF =
        p.req.checkWasm === true || wasmAbi !== undefined
          ? yield* E.forkScoped(
              buildWasm({ p, t, stage, ws, crateDir, ch: chW })
            )
          : undefined;
      const aeR = yield* Fiber.join(aeF);
      if (aeR._tag === "Rejected") return aeR;
      const { extractionDigest, genMods } = aeR;
      const preFail = yield* Fiber.join(preF);
      if (preFail)
        return rej(
          "lean-proof",
          `Lean compile failed (${preFail.name}): ${trimOut(preFail.res)}`,
          { coverage: p.coverage, extractionDigest }
        );

      const kernelVecF =
        p.vectorPolicy === "kernel"
          ? yield* E.forkScoped(
              checkKernelVectors(
                p,
                t,
                leanOut,
                bLp,
                replay(KERNEL_VECTOR_MODULE, leanOut, bLp)
              )
            )
          : undefined;
      const nonce = randomBytes(8).toString("hex");
      const sortedSigs = A.sort(p.sigs, byKey("rustPath"));
      const perSig = A.map(sortedSigs, (s) =>
        expectedStatement({
          sig: s,
          extracted: p.pathById.get(s.rustPath)?.leanName ?? "",
        })
      );
      const allS =
        perSig.length === 1
          ? (perSig[0] ?? "")
          : A.join(
              A.map(perSig, (s) => `(${s})`),
              " ∧ "
            );
      const expImports = A.dedupe([
        p.req.aeneasModuleName,
        ...A.filter(
          A.map(p.validated.leanFiles, (lf) => lf.moduleName),
          (m) => m !== pMod
        ),
      ]);
      const expP = join(leanOut, "ExpectedRun.lean");
      const expD = expectedScript({
        nonce,
        imports: expImports,
        statements: [...perSig, allS],
      });
      if (!(yield* writeStagedFile({ path: expP, data: expD })))
        return rej("lean-proof", "Failed to write ExpectedRun.lean", {
          coverage: p.coverage,
          extractionDigest,
        });
      const proofLf = p.leanFileByName.get(pMod);
      const proofSrc = proofLf
        ? join(leanOut, modToFile(proofLf.moduleName))
        : undefined;
      const pCompF = proofSrc
        ? yield* E.forkScoped(
            compileLeanAsync({
              lean: t.lean,
              src: proofSrc,
              outOlean: olean(proofSrc),
              cwd: leanOut,
              leanPath: fLp,
            })
          )
        : undefined;
      const expF = yield* E.forkScoped(
        runLeanAsync({
          lean: t.lean,
          args: [...STRICT_LEAN_FLAGS, expP],
          cwd: leanOut,
          leanPath: fLp,
        })
      );
      if (pCompF) {
        const pc = yield* Fiber.join(pCompF);
        if (pc.code !== 0)
          return rej(
            "lean-proof",
            `Lean compile failed (${pMod}): ${trimOut(pc)}`,
            { coverage: p.coverage, extractionDigest }
          );
      }
      const audP = join(leanOut, "AuditRun.lean");
      const audD = renderCrateAuditScript({
        nonce,
        aeneasModuleName: p.req.aeneasModuleName,
        generatedModules: genMods,
        crateNorm,
        proofModuleName: pMod,
        theoremName: p.req.crateManifest.leanBundle.theoremName,
        allowedAxioms: p.allowedAxioms,
      });
      if (!(yield* writeStagedFile({ path: audP, data: audD })))
        return rej("lean-proof", "Failed to write AuditRun.lean", {
          coverage: p.coverage,
          extractionDigest,
        });
      const audF = yield* E.forkScoped(
        runLeanAsync({
          lean: t.lean,
          args: [...STRICT_LEAN_FLAGS, audP],
          cwd: leanOut,
          leanPath: fLp,
        })
      );
      const pRepF = yield* E.forkScoped(replay(pMod, leanOut, fLp));
      chkF.set(pMod, pRepF);
      const [expR, audR] = [yield* Fiber.join(expF), yield* Fiber.join(audF)];
      const audE = checkAudit(
        p,
        nonce,
        sortedSigs,
        expR,
        audR,
        extractionDigest
      );
      if (audE) return audE;

      const mods = [...p.topo.order];
      const repMods: Array<LeancheckerReplayModuleReport> = [];
      const chkBad = yield* E.reduce(
        mods,
        ():
          | { readonly moduleName: string; readonly chk: ProcResult }
          | undefined => undefined,
        (acc, m) => {
          if (acc) return E.succeed(acc);
          const f = chkF.get(m);
          return (f ? Fiber.join(f) : replay(m, leanOut, fLp)).pipe(
            E.map((res) => {
              repMods.push(res.report);
              return res.report.passed
                ? undefined
                : { moduleName: m, chk: res.chk };
            })
          );
        }
      );
      const replayReport = summarizeReplayReport({
        fresh: p.freshReplay,
        boundMs: p.maxReplayMs,
        modules: repMods,
      });
      const base = { coverage: p.coverage, extractionDigest, replayReport };
      if (chkBad || !replayReport.bounded) {
        const slow = A.filter(
          replayReport.modules,
          (m) => m.timedOut || m.durationMs > replayReport.boundMs
        );
        const msg = chkBad
          ? `leanchecker replay failed (${chkBad.moduleName}): ${trimOut(chkBad.chk)}`
          : `leanchecker replay exceeded per-module bound (${A.join(
              A.map(slow, (m) => `${m.moduleName}=${String(m.durationMs)}ms`),
              ", "
            )}; bound=${String(replayReport.boundMs)}ms)`;
        const d = codeDiag({
          code: "CRATE_REPLAY_FAILED",
          symbol: chkBad?.moduleName ?? slow[0]?.moduleName,
          context: `fresh=${String(p.freshReplay)}; boundMs=${String(replayReport.boundMs)}`,
          message: msg,
        });
        return rej("lean-proof", msg, {
          ...base,
          diagnostics: [d, ...p.deadCodeDiags],
        });
      }
      const crateSpecHash = computeCrateSpecHash({
        crateSourceHash: p.validated.crateSourceHash,
        leanBundleHash: p.validated.leanBundleHash,
        extractionDigest,
        signatures: p.sigs,
        vectors: p.req.vectors,
        aeneasModuleName: p.req.aeneasModuleName,
        allowedAxioms: p.allowedAxioms,
        coveragePolicy: p.coveragePolicy,
        stagedSourceHash: p.stagedSourceHash,
        workspaceSubset: p.req.crateManifest.workspaceSubset === true,
        excludeCfgTest: p.req.crateManifest.excludeCfgTest === true,
        policy: p.req.crateManifest,
        vectorPolicy: p.vectorPolicy,
      });
      if (kernelVecF) {
        const msg = yield* Fiber.join(kernelVecF);
        if (msg !== undefined) return rej("vectors", msg, base);
      }
      if (vecF) {
        const vr = yield* Fiber.join(vecF);
        const ve = checkVecResult(p, vr, base);
        if (ve) return ve;
      }
      let wasmChecked = false;
      if (wasmF) {
        const wr = yield* Fiber.join(wasmF);
        const we = settleWasmResult({
          wr,
          wasmAbi,
          base,
          deadCodeDiags: p.deadCodeDiags,
        });
        if (we) return we;
        wasmChecked = true;
      }
      return {
        _tag: "Verified",
        crateSourceHash: p.validated.crateSourceHash,
        leanBundleHash: p.validated.leanBundleHash,
        extractionDigest,
        crateSpecHash,
        verifiedFunctions: p.targets,
        vectorsChecked: p.validatedVectors.length,
        vectorPolicy: p.vectorPolicy,
        ...(p.vectorsDigest === undefined
          ? {}
          : { vectorsDigest: p.vectorsDigest }),
        coverage: p.coverage,
        wasmChecked,
        kernelVersion: t.kernelVersion,
        leancheckerModules: mods,
        diagnostics: p.deadCodeDiags,
        toolchainProvenance: t.provenance,
        replayReport,
      } satisfies CrateRustRealizationOutcome;
    })
  );

export const runCrateRustRealization = (i: {
  readonly workspaceRoot: string;
  readonly request: unknown;
  readonly config?: Omit<NoStdRustRealizationConfig, "workspaceRoot">;
  readonly wasmAbi?: unknown;
}): E.Effect<CrateRustRealizationOutcome> =>
  E.suspend(() => {
    const pinIssues = toolchainPinIssues(i.config?.expectedToolchainPins);
    if (pinIssues.length > 0) {
      const message = A.join(pinIssues, "; ");
      return E.succeed(
        rej("toolchain", message, {
          diagnostics: [
            codeDiag({ code: "CRATE_TOOLCHAIN_PROVENANCE_DRIFT", message }),
          ],
        })
      );
    }
    const wasmAbi =
      i.wasmAbi === undefined
        ? R.succeed(undefined)
        : C.decodeWasmAbiSpec(i.wasmAbi);
    if (R.isFailure(wasmAbi))
      return E.succeed(
        rej(
          "wasm",
          `Invalid WASM ABI contract: ${formatSchemaIssueSummary(wasmAbi.failure)}`
        )
      );
    const realize = E.suspend(() => {
      const prep = prepareCrateRealization({
        workspaceRoot: i.workspaceRoot,
        request: i.request,
      });
      if (prep._tag === "Rejected") return E.succeed(prep);
      const stage = mkdtempSync(join(isolatedTempRoot(), "proofseam-crate-"));
      return executeStaged(
        prep.data,
        i.config,
        i.workspaceRoot,
        stage,
        wasmAbi.success
      ).pipe(
        E.catchCause((c) => E.succeed(rej("validate", String(c)))),
        E.ensuring(
          E.sync(() =>
            rmSync(stage, {
              recursive: true,
              force: true,
              maxRetries: 5,
              retryDelay: 25,
            })
          )
        )
      );
    });
    return prepareRustSyntax().pipe(
      E.matchEffect({
        onFailure: ({ message }) =>
          E.succeed(
            rej("toolchain", message, {
              diagnostics: [
                codeDiag({ code: "CRATE_TOOLCHAIN_UNAVAILABLE", message }),
              ],
            })
          ),
        onSuccess: () => realize,
      })
    );
  });
