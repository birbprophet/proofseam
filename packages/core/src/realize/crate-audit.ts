import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { AllowedNoStdDep, digestOf } from "../contract/index.ts";
import {
  type AuditPlan,
  CrateAllowlist,
  CrateAuditError,
  CrateAuditOptions,
  CrateAuditReport,
  type CrateAuditRequest,
  crateAuditPlanOps,
  DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES,
  NO_TARGET,
  type Staged,
} from "./crate-audit-plan.ts";
import { sortedUnique, stageEphemeralFiles } from "./proc.ts";
import {
  collectAndValidateRustCrateDetailed as collect,
  RustTargetFunction,
} from "./rust-crate-collect.ts";
import {
  crateScopeFailureMessage as scopeMsg,
  resolveCrateScope,
} from "./rust-crate.ts";
import {
  analyzeCrateDeadCode,
  classifyAuditIssue,
  type CrateDiagnostic,
  makeCrateDiagnostic,
  sortCrateDiagnostics as sortD,
} from "./rust-diagnostics.ts";
import { isolatedTempRoot } from "./rust-guard.ts";
import { prepareRustSyntax } from "./rust-syntax.ts";

export {
  CrateAllowlist,
  CrateAuditError,
  CrateAuditOptions,
  CrateAuditReport,
  type CrateAuditRequest,
  DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES,
};

const LEAN_DIR = "proofseam_audit_lean";

const isAllowedDep = S.is(AllowedNoStdDep);
export const parseAllowedDepFlag = (
  raw: string
): Res.Result<AllowedNoStdDep, string> => {
  const [name, exactVersion, ...rest] = Str.split("@")(raw);
  const dep = { name, exactVersion };
  return rest.length === 0 && isAllowedDep(dep)
    ? Res.succeed(dep)
    : Res.fail(`--allow-dep must look like NAME@=X.Y.Z: ${raw}`);
};

export const mergeCrateAllowlists = (
  lists: ReadonlyArray<{
    readonly [K in keyof CrateAllowlist]?: CrateAllowlist[K] | undefined;
  }>
): Res.Result<CrateAllowlist, string> => {
  const pins = new Map<string, AllowedNoStdDep>();
  for (const dep of A.flatMap(lists, (l) => l.allowedNoStdDeps ?? [])) {
    const prior = pins.get(dep.name);
    if (prior !== undefined && prior.exactVersion !== dep.exactVersion)
      return Res.fail(
        `Conflicting allowlist versions for ${dep.name}: ${prior.exactVersion} and ${dep.exactVersion}`
      );
    pins.set(dep.name, dep);
  }
  return Res.succeed({
    allowedNoStdDeps: A.sort(
      [...pins.values()],
      Order.mapInput(Order.String, (d: AllowedNoStdDep) => d.name)
    ),
    allowedFeatures: sortedUnique(
      A.flatMap(lists, (l) => l.allowedFeatures ?? [])
    ),
    allowedCrateTypes: A.dedupe(
      A.flatMap(lists, (l) => l.allowedCrateTypes ?? [])
    ),
  });
};

export const crateAllowlistDigest = (l: CrateAllowlist): string =>
  digestOf("crate-allowlist/1", [
    A.map(l.allowedNoStdDeps, (d) => [d.name, d.exactVersion]),
    l.allowedFeatures,
    l.allowedCrateTypes,
  ]);

export const formatCrateAllowlist = (l: CrateAllowlist): string => {
  const row = (label: string, xs: ReadonlyArray<string>) =>
    xs.length === 0 ? [] : [`${label} ${A.join(xs, ", ")}`];
  return A.join(
    [
      ...row(
        "deps",
        A.map(l.allowedNoStdDeps, (d) => `${d.name}@${d.exactVersion}`)
      ),
      ...row("features", l.allowedFeatures),
      ...row("crate types", l.allowedCrateTypes),
    ],
    "; "
  );
};

const excl = (xs: ReadonlyArray<string>) =>
  A.filter(xs, (f) => !S.is(RustTargetFunction)(f));
const aErr = (code: CrateAuditError["code"], message: string) =>
  CrateAuditError.make({ code, message });

const leanBundle = {
  specModulePath: `${LEAN_DIR}/Spec.lean`,
  specModuleName: "ProofseamAudit.Spec",
  theoremName: "proofseam_audit_ok",
  proofModulePath: `${LEAN_DIR}/Proof.lean`,
  proofModuleName: "ProofseamAudit.Proof",
};
const leanFiles: ReadonlyArray<Staged> = [
  {
    rel: leanBundle.specModulePath,
    text: "import Aeneas\ndef proofseamAudit : Nat := 0\n",
  },
  {
    rel: leanBundle.proofModulePath,
    text: "import ProofseamAuditCrate\nimport ProofseamAudit.Spec\ntheorem proofseam_audit_ok : True := trivial\n",
  },
];

const scrub = (t: string, r: string) =>
  Str.replaceAll(r, ".")(Str.replaceAll(`${r}${path.sep}`, "")(t));
const scrubD = (d: CrateDiagnostic, r: string) =>
  makeCrateDiagnostic({
    ...d,
    message: scrub(d.message, r),
    ...(d.path === undefined ? {} : { path: scrub(d.path, r) }),
    ...(d.symbol === undefined ? {} : { symbol: scrub(d.symbol, r) }),
  });

const valStage = (p: AuditPlan, root: string): CrateAuditReport => {
  const o = p.base.options;
  const v0 = collect({
    workspaceRoot: root,
    aeneasModuleName: "ProofseamAuditCrate",
    manifest: {
      crateRoot: p.crateRel,
      crateName: p.crateName,
      edition: p.edition,
      targetFunctions: p.draftTargets,
      ...o.allowlist,
      ...(o.excludeCfgTest ? { excludeCfgTest: true } : {}),
      ...(o.trimWorkspace ? { workspaceSubset: true } : {}),
      ...(p.maxFileBytes === undefined ? {} : { maxFileBytes: p.maxFileBytes }),
      leanBundle,
    },
  });
  if (Res.isFailure(v0))
    return crateAuditPlanOps.rejRep(
      p.base,
      [scrub(v0.failure.legacyReason, root)],
      {
        functions: p.draft,
        targetFunctions: p.draftTargets,
        excludedFunctions: excl(p.draft),
        diagnostics: [scrubD(v0.failure.diagnostic, root)],
      }
    );
  const v = v0.success;
  const sc = resolveCrateScope({
    crateRoot: p.crateRel,
    memberPaths: v.memberPaths,
    contents: v.contents,
    excludeCfgTest: o.excludeCfgTest,
    strippedContents: v.strippedContents,
    reuse: p.scope,
  });
  if (Res.isFailure(sc))
    return crateAuditPlanOps.rejRep(p.base, [scopeMsg(sc.failure)]);
  const fns = sc.success.qualifiedFunctions;
  const tgts = A.filter(fns, S.is(RustTargetFunction));
  const pass = A.isReadonlyArrayNonEmpty(tgts);
  const issues = pass ? [] : [NO_TARGET];
  const dc = analyzeCrateDeadCode({
    scope: sc.success,
    excludeCfgTest: o.excludeCfgTest,
  });
  return {
    ...p.base,
    verdict: pass ? "pass" : "rejected",
    workspaceTrimmed: p.workspaceTrimmed,
    memberPaths: sc.success.memberPaths,
    fileCount: v.files.length,
    crateSourceHash: v.crateSourceHash,
    functions: fns,
    targetFunctions: tgts,
    excludedFunctions: excl(fns),
    issues,
    diagnostics: sortD([...A.map(issues, classifyAuditIssue), ...dc]),
  };
};

export const auditRustCrate = (
  req: CrateAuditRequest
): E.Effect<CrateAuditReport, CrateAuditError> =>
  E.gen(function* () {
    yield* prepareRustSyntax().pipe(
      E.mapError((e) => aErr("parser", e.message))
    );
    const pl = crateAuditPlanOps.planAudit(req, crateAllowlistDigest);
    if (Res.isFailure(pl))
      return yield* aErr(pl.failure.code, pl.failure.message);
    const plan = pl.success;
    if (plan._tag === "Report") return plan.report;
    return yield* E.acquireUseRelease(
      E.try({
        try: () =>
          fs.mkdtempSync(path.join(isolatedTempRoot(), "proofseam-audit-")),
        catch: () => aErr("stage", "Unable to create audit stage"),
      }),
      (root) =>
        E.gen(function* () {
          const files = A.map([...plan.staged, ...leanFiles], (f) => ({
            path: path.join(root, f.rel),
            data: f.text,
          }));
          const ok = yield* stageEphemeralFiles({ files, concurrency: 8 });
          if (!ok) return yield* aErr("stage", "Audit staging write failed");
          return valStage(plan, root);
        }),
      (root) => E.sync(() => fs.rmSync(root, { recursive: true, force: true }))
    );
  });
