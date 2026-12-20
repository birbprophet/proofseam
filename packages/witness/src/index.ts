import { availableParallelism } from "node:os";
import * as p from "node:path";

import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Sem from "effect/Semaphore";
import * as Str from "effect/String";

import {
  DeclFinding,
  type DiffLeanSpecsInput,
  DriftKind,
  err,
  escRe,
  isD,
  isDisallowedDepPath,
  lakeOf,
  leanJobs,
  leanReqs,
  leanThreadArgs,
  lk,
  MAX_TIMEOUT_MS,
  parseImports,
  parseToml,
  pK,
  type Raw,
  rd,
  scanDir,
  sourceHashVersion,
  StatementImmutabilityReport,
  sync,
  TheoremHashEntry,
  type VerifyStatementImmutabilityInput,
  WITNESS_MEMORY_MAX_MIB,
  WitnessError,
  WitnessReport,
} from "./core.ts";
import { invalidSpecRoot } from "./dx.ts";
import {
  type AmbPlan,
  buildPlan,
  findAmb,
  type FindAmbInput,
  gateFinding,
  runLean,
} from "./plan.ts";
import { effectiveBlocking, renderPrReport } from "./report.ts";
import { renderSpecDriftRepro } from "./repro.ts";
import {
  type Ctx,
  ensureBin,
  lakeMeta,
  memGuardOnce,
  mkEnv,
  type Rt,
} from "./runtime.ts";

const mentioned = (pr: string, f: DeclFinding) => {
  const has = (x: string) => {
    const q = escRe(Str.toLowerCase(x));
    return q !== "" && new RegExp(`(?<!\\w)${q}(?!\\w)`).test(pr);
  };
  const sp = Str.split(/_|(?<=[a-z])(?=[A-Z])/);
  for (const full of [f.name, f.renamedTo ?? "", ...f.unfoldedDeps]) {
    const lv = Str.split(".")(full).at(-1) ?? "";
    const ws = A.filter(sp(lv), (w) => w.length > 2);
    const hit = has(full) || (lv.length > 1 && has(lv));
    if (hit || (ws.length > 0 && A.every(ws, has))) return true;
  }
  const w = f.witness;
  return Boolean(w?.input === "()" && has(w.baseOutcome) && has(w.headOutcome));
};

const prepCtx = function* (i: DiffLeanSpecsInput, hOnly: boolean) {
  if (
    i.timeoutMs !== undefined &&
    (!Number.isSafeInteger(i.timeoutMs) ||
      i.timeoutMs <= 0 ||
      i.timeoutMs > MAX_TIMEOUT_MS)
  )
    return yield* err(`Invalid timeoutMs: ${String(i.timeoutMs)}`);
  const badRoot = invalidSpecRoot(i.specRoots);
  if (badRoot !== undefined) return yield* err(`Invalid specRoot: ${badRoot}`);
  const t0 = yield* Clock.currentTimeMillis;
  const ld = yield* sync(() => {
    const [bp, hp] = [i.basePath, i.headPath];
    const fb = lakeOf(i.headPath) ?? lakeOf(i.basePath);
    const root = i.projectDir ? p.resolve(i.projectDir) : fb;
    const lr = root !== undefined && lk(root) ? root : undefined;
    if (!i.baseSource && !i.headSource && isD(bp) && isD(hp)) {
      const bM = scanDir(bp);
      const hM = scanDir(hp);
      if (lr && pK(lr) !== pK(bp) && pK(lr) !== pK(hp)) scanDir(lr);
      return { bM, hM, multi: true, pM: new Map<string, string>(), lr };
    }
    const bS = i.baseSource ?? (bp ? rd(bp) : null);
    const hS = i.headSource ?? (hp ? rd(hp) : null);
    const mk = (x: string) => new Map([["_PSMod", x]]);
    return bS === null || hS === null
      ? null
      : {
          bM: mk(bS),
          hM: mk(hS),
          multi: false,
          pM: lr ? scanDir(lr) : new Map<string, string>(),
          lr,
        };
  });
  if (!ld) return yield* err("Provide base/head");
  if (
    A.every(
      [...ld.bM.values(), ...ld.hM.values()],
      (source) => Str.trim(source) === ""
    )
  )
    return yield* err("No Lean source to compare");
  const pl = yield* sync(() =>
    buildPlan({ b: ld.bM, h: ld.hM, p: ld.pM, e: hOnly, roots: i.specRoots })
  );
  const lr = ld.lr;
  const rt0 = yield* sync(() => mkEnv({ src: process.env, root: lr }));
  const res: typeof Raw.Type = yield* E.gen(function* () {
    const jobs = leanJobs({
      parallelism: availableParallelism(),
      vitest: rt0.vitest,
    });
    const [sem, mem] = [yield* Sem.make(jobs), yield* memGuardOnce];
    const rt: Rt = { ...rt0, sem, jobs, mem };
    const li = yield* sync(() =>
      lakeMeta({ lr, extra: i.leanPaths, tmp: rt.tmp })
    );
    const drv = yield* ensureBin(rt);
    const ctx: Ctx = [rt, drv, lr, i.timeoutMs, li];
    return yield* runLean({ c: ctx, pl, o: hOnly, sr: i.specRoots });
  }).pipe(
    E.catchTag("GateHit", (g) =>
      E.succeed({
        version: "",
        findings: [gateFinding(g)],
        baseTheorems: {},
        headTheorems: {},
      })
    )
  );
  const mode = lr ? ("lake" as const) : ("standalone" as const);
  const toolchain = res.version ? `leanprover/lean4:v${res.version}` : rt0.tc;
  const durationMs = (yield* Clock.currentTimeMillis) - t0;
  return { ld, res, mode, toolchain, durationMs };
};

const encodeSources = S.encodeSync(S.fromJsonString(S.Json));
const byModule = Order.mapInput(
  Order.String,
  ([name]: [string, string]) => name
);

export const diffLeanSpecs = E.fn("Witness.diffLeanSpecs")(function* (
  i: DiffLeanSpecsInput
) {
  const { ld, res, mode, toolchain, durationMs } = yield* prepCtx(i, false);
  const pr = `${i.prTitle ?? ""}\n${i.prBody ?? ""}`;
  const [hasPr, prL] = [Str.trim(pr) !== "", Str.toLowerCase(pr)];
  const um = (f: DeclFinding) =>
    hasPr && f.kind !== "REFACTOR_ONLY" && !mentioned(prL, f);
  const findings = A.map(res.findings, (f) => {
    const { reproSnippet: _dropped, ...rest } = f;
    const base = { ...rest, unmentioned: um(rest) };
    const reproSnippet = renderSpecDriftRepro(base);
    return reproSnippet === undefined ? base : { ...base, reproSnippet };
  });
  const unm = A.dedupe(
    A.flatMap(findings, (f) => (f.unmentioned ? [f.name] : []))
  );
  const ks = new Set(A.map(findings, (f) => f.kind));
  let v: DriftKind = ks.has("SPEC_CHANGED") ? "SPEC_CHANGED" : "REFACTOR_ONLY";
  if (ks.has("UNCOVERED_CHANGE")) v = "UNCOVERED_CHANGE";
  if (ks.has("SILENT_WEAKENING")) v = "SILENT_WEAKENING";
  const hOf = (m: Map<string, string>) =>
    C.sha256Digest(
      ld.multi
        ? encodeSources([sourceHashVersion, A.sort([...m], byModule)])
        : (m.get("_PSMod") ?? "")
    );
  const report = {
    verdict: v,
    blocking: false,
    mode,
    toolchain,
    ...(ld.multi ? ({ sourceHashVersion } as const) : {}),
    baseHash: hOf(ld.bM),
    headHash: hOf(ld.hM),
    durationMs,
    findings,
    unmentionedSymbols: unm,
  };
  return { ...report, blocking: effectiveBlocking(report) };
});

const hThm = (sig: string) =>
  C.sha256Digest(`proofseam:lean-thm-type/1\0${sig}`);

export const verifyStatementImmutability = E.fn(
  "Witness.verifyStatementImmutability"
)(function* (i: VerifyStatementImmutabilityInput) {
  const { res, mode, toolchain, durationMs } = yield* prepCtx(i, true);
  if (res.findings.length > 0)
    return yield* err(res.findings[0]?.detail ?? "Untrusted module");
  const flt = i.theorems && i.theorems.length > 0 ? i.theorems : undefined;
  const allK = [...Rec.keys(res.baseTheorems), ...Rec.keys(res.headTheorems)];
  const ns = A.sort(Order.String)(A.dedupe(flt ?? allK));
  const absent = A.findFirst(
    ns,
    (name) =>
      !Rec.has(res.baseTheorems, name) && !Rec.has(res.headTheorems, name)
  );
  if (absent._tag === "Some")
    return yield* err(
      `Theorem absent from both base and head: ${absent.value}`
    );
  const entries: Array<TheoremHashEntry> = A.map(ns, (name) => {
    const [bS, hS] = [
      Rec.get(res.baseTheorems, name),
      Rec.get(res.headTheorems, name),
    ];
    const bH = bS._tag === "Some" ? hThm(bS.value) : undefined;
    const hH = hS._tag === "Some" ? hThm(hS.value) : undefined;
    let status: TheoremHashEntry["status"] = "added";
    if (bH && hH) status = bH === hH ? "unchanged" : "changed";
    else if (bH) status = "removed";
    return {
      name,
      ...(bH ? { baseHash: bH } : {}),
      ...(hH ? { headHash: hH } : {}),
      status,
    };
  });
  const violations = A.filter(
    entries,
    (e) => e.status === "changed" || e.status === "removed"
  );
  return {
    immutable: violations.length === 0,
    mode,
    toolchain,
    durationMs,
    checkedCount: entries.length,
    entries,
    violations,
  };
});

export {
  DeclFinding,
  DriftKind,
  effectiveBlocking,
  findAmb,
  isDisallowedDepPath,
  leanReqs,
  leanThreadArgs,
  MAX_TIMEOUT_MS,
  parseImports,
  parseToml,
  renderPrReport,
  StatementImmutabilityReport,
  TheoremHashEntry,
  WITNESS_MEMORY_MAX_MIB,
  WitnessError,
  WitnessReport,
};
export type {
  AmbPlan,
  DiffLeanSpecsInput,
  FindAmbInput,
  VerifyStatementImmutabilityInput,
};
export {
  renderSpecDriftRepro,
  renderSurfaceBCounterexampleRepro,
  renderSurfaceBVacuityRepro,
  WitnessReproFormat,
  WitnessReproSnippet,
} from "./repro.ts";
export type {
  SpecDriftReproInput,
  SurfaceBVacuityReproInput,
} from "./repro.ts";
export {
  AnalyzeError,
  collectDiagnostics,
  computeDagWaves,
  invalidSpecRoot,
  isCompilerAuxName,
  isImportOnlyLean,
  isVisibilityMovePair,
  matchesSpecRoot,
  moduleDeclaresSpecRoot,
  resolveAnalyzeOperation,
  runAnalyze,
  scheduleDag,
} from "./dx.ts";
export type { AnalyzeOperation, DagNode, RunAnalyzeInput } from "./dx.ts";
export {
  bindWitnessTranscript,
  decodeWitnessTranscriptBinding,
  projectWitnessReplayEvent,
  projectWitnessTranscript,
  projectWitnessTranscriptEvent,
  SpecDriftWitnessEvidence,
  verifyWitnessTranscriptBinding,
  WitnessBindingSource,
  WitnessHumanVerdict,
  witnessHumanTranscriptVerdict,
  witnessObligationHash,
  WitnessReplayAttestation,
  WitnessTranscriptBinding,
} from "./transcript-binding.ts";
export type {
  WitnessTranscriptBindingCheckId,
  WitnessTranscriptBindingInput,
  WitnessTranscriptBindingRefusal,
  WitnessTranscriptBindingVerdict,
} from "./transcript-binding.ts";
export {
  decodeRatchetGateVerdict,
  decodeSeamDepsVerdict,
  EffectTag,
  evaluateRatchetGate,
  evaluateSeamDependencies,
  RatchetGateVerdict,
  ratchetUpdate,
  reachableModules,
  SeamDepsVerdict,
  SeamDepsViolation,
} from "./ratchet.ts";
export type { EffectTags, ImportGraph, SeamDepsInput } from "./ratchet.ts";
