import { existsSync, lstatSync, readFileSync } from "node:fs";
import { resolve } from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { writeAtomicFile } from "./differential.ts";
import { resolveInsideWorkspace } from "./rust-guard.ts";

type H = C.Sha256Digest;
type VD = C.DifferentialVectorDigest;
const sby = <T>(xs: ReadonlyArray<T>, k: (x: T) => string) =>
  Arr.sort(xs, Order.mapInput(Order.String, k));
const hJson = (tag: string, data: S.Json) =>
  C.sha256Digest(C.canonicalJson([tag, data]));

export interface BridgeAssumptionSpec {
  readonly id: string;
  readonly scope: string;
  readonly statement: string;
  readonly vectorCaseIds: ReadonlyArray<C.CaseId>;
  readonly loweringRuleId?: string;
}
export interface LoweringRuleSpec {
  readonly ruleId: string;
  readonly description: string;
  readonly exercisedByCaseIds: ReadonlyArray<C.CaseId>;
}
export interface ExportedFunctionSpec {
  readonly name: string;
  readonly moduleName: string;
  readonly claimedTheoremBacked: boolean;
  readonly theoremName?: string;
  readonly vectorCaseIds: ReadonlyArray<C.CaseId>;
}
export interface AssumptionsAuditInput {
  readonly moduleName: string;
  readonly vectors: ReadonlyArray<C.ConformanceVector>;
  readonly bridgeAssumptions: ReadonlyArray<BridgeAssumptionSpec>;
  readonly loweringRules: ReadonlyArray<LoweringRuleSpec>;
  readonly provenTheorems: ReadonlyArray<typeof C.AssuranceTheorem.Type>;
  readonly exportedFunctions: ReadonlyArray<ExportedFunctionSpec>;
  readonly allowDifferentialOnlyExports?: boolean;
}
export type AssumptionsAuditRefusalCode =
  | "duplicate-id"
  | "empty-exports"
  | "uncovered-assumption"
  | "unknown-lowering-rule"
  | "dead-lowering-rule"
  | "unknown-vector-reference"
  | "masquerading-export"
  | "export-without-theorem";
export interface AssumptionsAuditRefusal {
  readonly code: AssumptionsAuditRefusalCode;
  readonly subject: string;
  readonly detail?: string;
}
export type ExportBackingStatus =
  | "theorem-backed"
  | "differential-only"
  | "uncovered";

const vecEv = (vs: ReadonlyArray<VD>) =>
  Arr.join(
    Arr.map(vs, (v) => `${v.caseId}=${v.digest}`),
    ";"
  ) || "uncovered";
const backingOf = (has: boolean, n: number, m: number): ExportBackingStatus => {
  if (has) return "theorem-backed";
  return n > 0 && m === 0 ? "differential-only" : "uncovered";
};
const statusOf = (ok: boolean, n: number): C.AssuranceStatus => {
  if (!ok) return "inconclusive";
  return n === 0 ? "verified" : "assumed";
};

export const auditAssumptionsLedger = (input: AssumptionsAuditInput) => {
  const refs = new Map<string, AssumptionsAuditRefusal>();
  const deny = (c: AssumptionsAuditRefusalCode, sub: string, det?: string) =>
    refs.set(
      `${c}\0${sub}\0${det ?? ""}`,
      det ? { code: c, subject: sub, detail: det } : { code: c, subject: sub }
    );
  const uniq = <T>(xs: ReadonlyArray<T>, k: (x: T) => string, kind: string) => {
    const s = new Set<string>();
    return Arr.filter(sby(xs, k), (x) => {
      const id = k(x);
      if (!s.has(id)) return Boolean(s.add(id));
      deny("duplicate-id", id, kind);
      return false;
    });
  };
  const vMap = new Map<C.CaseId, VD>();
  for (const v of uniq(input.vectors, (x) => x.caseId, "vector"))
    vMap.set(v.caseId, {
      caseId: v.caseId,
      digest: C.conformanceVectorDigest(v),
    });
  const tMap = new Map<string, H>();
  for (const t of uniq(input.provenTheorems, (x) => x.name, "theorem"))
    tMap.set(t.name, t.digest);
  const pick = (sub: string, rawIds: ReadonlyArray<C.CaseId>) => {
    const ids = Arr.dedupe(Arr.sort(rawIds, Order.String));
    const vecs: Array<VD> = [];
    for (const id of ids) {
      const d = vMap.get(id);
      if (d) vecs.push(d);
      else deny("unknown-vector-reference", sub, id);
    }
    return { ids, vecs, miss: ids.length - vecs.length };
  };
  const ruleIds = new Set<string>();
  const entries: Array<C.AssumptionEntry> = [];
  const uR = uniq(input.loweringRules, (r) => r.ruleId, "rule");
  const loweringRules = Arr.map(uR, (r) => {
    ruleIds.add(r.ruleId);
    const { ids, vecs } = pick(r.ruleId, r.exercisedByCaseIds);
    const dead = vecs.length === 0;
    if (dead) deny("dead-lowering-rule", r.ruleId);
    return { ...r, exercisedByCaseIds: ids, dead, exercisedVectors: vecs };
  });
  const uA = uniq(input.bridgeAssumptions, (a) => a.id, "assumption");
  const bridgeAssumptions = Arr.map(uA, (a) => {
    const { ids, vecs, miss } = pick(a.id, a.vectorCaseIds);
    if (a.loweringRuleId && !ruleIds.has(a.loweringRuleId))
      deny("unknown-lowering-rule", a.id, a.loweringRuleId);
    const covered = vecs.length > 0 && miss === 0;
    if (!covered) deny("uncovered-assumption", a.id);
    entries.push({
      id: `bridge:${a.id}`,
      kind: "assumption",
      scope: a.scope,
      statement: a.statement,
      evidence: vecEv(vecs),
      trustStatus: covered ? "enforced" : "unreviewed",
    });
    return { ...a, vectorCaseIds: ids, covered, backingVectors: vecs };
  });
  const fKey = (f: ExportedFunctionSpec) => `${f.moduleName}::${f.name}`;
  const uF = uniq(input.exportedFunctions, fKey, "export");
  const exportedFunctions = Arr.map(uF, (fn) => {
    const key = fKey(fn);
    const { ids, vecs, miss } = pick(key, fn.vectorCaseIds);
    const theoremDigest = fn.theoremName ? tMap.get(fn.theoremName) : undefined;
    const has = theoremDigest !== undefined;
    const backingStatus = backingOf(has, vecs.length, miss);
    if (!has) {
      if (fn.claimedTheoremBacked)
        deny("masquerading-export", key, fn.theoremName ?? backingStatus);
      else if (
        backingStatus === "uncovered" ||
        !input.allowDifferentialOnlyExports
      )
        deny("export-without-theorem", key, fn.theoremName ?? backingStatus);
      entries.push({
        id: `export-no-theorem:${key}`,
        kind: "assumption",
        scope: fn.moduleName,
        statement: `Export ${fn.name} lacks theorem (${backingStatus})`,
        evidence: vecEv(vecs),
        trustStatus: "unreviewed",
      });
    }
    return {
      ...fn,
      vectorCaseIds: ids,
      backingStatus,
      theoremDigest,
      backingVectors: vecs,
    };
  });
  const { moduleName } = input;
  if (exportedFunctions.length === 0) deny("empty-exports", moduleName);
  const deadLoweringRules = Arr.map(
    Arr.filter(loweringRules, (r) => r.dead),
    (r) => r.ruleId
  );
  const uncoveredAssumptions = Arr.map(
    Arr.filter(bridgeAssumptions, (a) => !a.covered),
    (a) => a.id
  );
  const exportsWithoutTheorem = Arr.filter(
    exportedFunctions,
    (f) => f.backingStatus !== "theorem-backed"
  );
  const refusals = Arr.map(
    sby([...refs.entries()], ([k]) => k),
    ([, v]) => v
  );
  const accepted = refusals.length === 0;
  if (entries.length === 0 && accepted && exportedFunctions.length > 0)
    entries.push({
      id: "assumptions:closed",
      kind: "precondition",
      scope: moduleName,
      statement: "All exports theorem-backed; zero bridge assumptions",
      evidence: hJson("proofseam:closed", [
        [...vMap.keys()],
        [...tMap.entries()],
      ]),
      trustStatus: "proved",
    });
  const built = C.makeAssumptionsLedger({
    status: statusOf(
      accepted,
      bridgeAssumptions.length + exportsWithoutTheorem.length
    ),
    sealed: accepted,
    entries,
  });
  return Result.map(built, (ledger) => ({
    schemaVersion: "audited-assumptions/1" as const,
    moduleName,
    accepted,
    bridgeAssumptions,
    uncoveredAssumptions,
    loweringRules,
    deadLoweringRules,
    exportedFunctions,
    exportsWithoutTheorem,
    refusals,
    ledger,
    reportDigest: hJson("proofseam:audited-assumptions/1", [
      moduleName,
      accepted,
      ledger.ledgerDigest,
      Arr.map(loweringRules, (r) => [
        r.ruleId,
        r.dead,
        vecEv(r.exercisedVectors),
      ]),
      Arr.map(exportedFunctions, (f) => [
        f.moduleName,
        f.name,
        f.backingStatus,
        f.theoremDigest ?? null,
      ]),
      Arr.map(refusals, (r) => [r.code, r.subject, r.detail ?? null]),
    ]),
  }));
};
export type AuditedAssumptionsReport = Result.Result.Success<
  ReturnType<typeof auditAssumptionsLedger>
>;
export interface ArtifactProvenanceRecord {
  readonly relativePath: string;
  readonly moduleName: string;
  readonly specHash: H;
  readonly contentHash: H;
}
export interface ArtifactProvenanceManifest {
  readonly schemaVersion: "artifact-provenance/1";
  readonly records: ReadonlyArray<ArtifactProvenanceRecord>;
  readonly manifestDigest: H;
}
export class ProvenanceError extends S.TaggedError<
  ProvenanceError,
  { readonly brand: unique symbol }
>()("ProvenanceError", {
  code: S.Literals([
    "invalid-path",
    "duplicate-path",
    "tampered-provenance",
    "hand-edited-file",
    "untracked-existing-file",
    "missing-file",
    "comment-forbidden",
    "unsupported-extension",
    "io-error",
  ]),
  relativePath: S.String,
  expectedHash: S.optionalKey(S.UndefinedOr(C.Sha256Digest)),
  actualHash: S.optionalKey(S.UndefinedOr(C.Sha256Digest)),
}) {}
export type ProvenanceRefusalCode = ProvenanceError["code"];
const pErr = (
  code: ProvenanceRefusalCode,
  relativePath: string,
  expectedHash?: H,
  actualHash?: H
) => ProvenanceError.make({ code, relativePath, expectedHash, actualHash });
const isRel = (p: string) =>
  p !== "" && !/^(?:\/|\\)|\/$|\\|\0|(?:^|\/)\.\.?(?:\/|$)|\/\//.test(p);

const DQ = /"(?:\\.|[^"\\])*"/gu;
const CS = /"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|`(?:\\.|[^`\\])*`/gu;
const RS = /r#*"[\s\S]*?"#*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'/gu;
const SH = /"(?:\\.|[^"\\])*"|'[^']*'/gu;
const CT = /\/\/|\/\*/u;
const RULES: ReadonlyArray<readonly [RegExp, RegExp | undefined, RegExp]> = [
  [/\.(?:[cm]?[jt]s|[jt]sx)$/u, CS, CT],
  [/\.rs$/u, RS, CT],
  [/\.lean$/u, DQ, /--|\/-/u],
  [/\.(?:toml|sh|bash|ya?ml)$/u, SH, /#/u],
  [/\.(?:html|md)$/u, undefined, /<!--/u],
  [/\.json$/u, DQ, CT],
];
const commentViolation = (s: string, rel: string) => {
  const low = Str.toLowerCase(rel);
  for (const [ext, strip, tok] of RULES)
    if (ext.test(low)) {
      const body = strip ? Str.replaceAll(strip, '""')(s) : s;
      return tok.test(body) ? ("comment-forbidden" as const) : undefined;
    }
  return "unsupported-extension" as const;
};
export const makeArtifactProvenanceManifest = (
  records: ReadonlyArray<ArtifactProvenanceRecord>
) => {
  const sorted = sby(records, (r) => r.relativePath);
  const rows: Array<ReadonlyArray<string>> = [];
  let last = "";
  for (const r of sorted) {
    const p = r.relativePath;
    if (!isRel(p)) return Result.fail(pErr("invalid-path", p));
    if (p === last) return Result.fail(pErr("duplicate-path", p));
    last = p;
    rows.push([p, r.moduleName, r.specHash, r.contentHash]);
  }
  return Result.succeed<ArtifactProvenanceManifest>({
    schemaVersion: "artifact-provenance/1",
    records: sorted,
    manifestDigest: hJson("proofseam:artifact-provenance/1", rows),
  });
};
export const verifyArtifactProvenanceManifest = (
  m: ArtifactProvenanceManifest
) =>
  Result.flatMap(makeArtifactProvenanceManifest(m.records), (r) => {
    const d = r.manifestDigest;
    const eq = (x: ArtifactProvenanceRecord, i: number) =>
      x.relativePath === r.records[i]?.relativePath;
    return m.manifestDigest === d && Arr.every(m.records, eq)
      ? Result.succeed(m)
      : Result.fail(pErr("tampered-provenance", "", d, m.manifestDigest));
  });
type Disk = { readonly full: string; readonly hash?: H };
const diskHash = (
  root: string,
  rel: string
): Result.Result<Disk, ProvenanceError> => {
  const full = isRel(rel)
    ? resolveInsideWorkspace({ root: resolve(root), relPath: rel })
    : undefined;
  if (!full) return Result.fail(pErr("invalid-path", rel));
  if (!existsSync(full)) return Result.succeed({ full });
  if (!lstatSync(full).isFile()) return Result.fail(pErr("invalid-path", rel));
  return Result.try({
    try: (): Disk => ({ full, hash: C.sha256Digest(readFileSync(full)) }),
    catch: () => pErr("io-error", rel),
  });
};
export const verifyArtifactProvenance = (i: {
  readonly workspaceRoot: string;
  readonly manifest: ArtifactProvenanceManifest;
}) => {
  const chk = verifyArtifactProvenanceManifest(i.manifest);
  if (Result.isFailure(chk)) return Result.fail([chk.failure]);
  const errs: Array<ProvenanceError> = [];
  for (const r of chk.success.records) {
    const p = r.relativePath;
    const d = diskHash(i.workspaceRoot, p);
    if (Result.isFailure(d)) errs.push(d.failure);
    else if (!d.success.hash) errs.push(pErr("missing-file", p, r.contentHash));
    else if (d.success.hash !== r.contentHash)
      errs.push(pErr("hand-edited-file", p, r.contentHash, d.success.hash));
  }
  return errs.length === 0
    ? Result.succeed(chk.success.records)
    : Result.fail(errs);
};
export const writeGeneratedArtifactWithProvenance = (i: {
  readonly workspaceRoot: string;
  readonly relativePath: string;
  readonly moduleName: string;
  readonly specHash: H;
  readonly content: string;
  readonly manifest?: ArtifactProvenanceManifest;
}) =>
  Effect.gen(function* () {
    const { relativePath: rel, moduleName, specHash, content } = i;
    const cErr = commentViolation(content, rel);
    if (cErr) return yield* pErr(cErr, rel);
    const d = yield* Effect.fromResult(diskHash(i.workspaceRoot, rel));
    const base = i.manifest
      ? (yield* Effect.fromResult(verifyArtifactProvenanceManifest(i.manifest)))
          .records
      : [];
    const prev = Arr.findFirst(base, (r) => r.relativePath === rel);
    const contentHash = C.sha256Digest(content);
    const record = { relativePath: rel, moduleName, specHash, contentHash };
    let status: "created" | "updated" | "unchanged" = "created";
    if (d.hash) {
      if (prev._tag === "None")
        return yield* pErr("untracked-existing-file", rel, undefined, d.hash);
      const exp = prev.value.contentHash;
      if (d.hash !== exp)
        return yield* pErr("hand-edited-file", rel, exp, d.hash);
      status = d.hash === contentHash ? "unchanged" : "updated";
    } else if (prev._tag === "Some")
      return yield* pErr("missing-file", rel, prev.value.contentHash);
    const next = [...Arr.filter(base, (r) => r.relativePath !== rel), record];
    const manifest = yield* Effect.fromResult(
      makeArtifactProvenanceManifest(next)
    );
    const ok =
      status === "unchanged" ||
      (yield* writeAtomicFile({ path: d.full, data: content }));
    if (!ok) return yield* pErr("io-error", rel);
    return { status, record, manifest };
  });
