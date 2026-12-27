import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  AllowedCrateFeature,
  AllowedCrateType,
  AllowedNoStdDep,
  digestOf,
} from "../contract/index.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import {
  linkedComponent,
  lst,
  OPEN_FLAGS,
  realOf,
  sortedUnique,
  stageEphemeralFiles,
  within,
} from "./proc.ts";
import {
  collectAndValidateRustCrateDetailed as collect,
  RustEdition,
  RustTargetFunction,
} from "./rust-crate-collect.ts";
import { tOps } from "./rust-crate-toml.ts";
import {
  type CrateScope,
  crateScopeFailureMessage as scopeMsg,
  resolveCrateMembers,
  resolveCrateScope,
} from "./rust-crate.ts";
import {
  analyzeCrateDeadCode,
  classifyAuditIssue,
  CrateDiagnostic,
  makeCrateDiagnostic,
  sortCrateDiagnostics as sortD,
} from "./rust-diagnostics.ts";
import { isolatedTempRoot } from "./rust-guard.ts";
import { prepareRustSyntax } from "./rust-syntax.ts";

export const DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES = 262_144;
const MAX_TOML = 1_048_576;
const SKIP = new Set([".git", "target", "node_modules"]);
const LEAN_DIR = "proofseam_audit_lean";
const NO_TARGET = "NO_TARGET_FUNCTION: no valid Rust target function";

export const CrateAllowlist = S.Struct({
  allowedNoStdDeps: S.Array(AllowedNoStdDep),
  allowedFeatures: S.Array(AllowedCrateFeature),
  allowedCrateTypes: S.Array(AllowedCrateType),
});
export type CrateAllowlist = typeof CrateAllowlist.Type;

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

export const CrateAuditOptions = S.Struct({
  trimWorkspace: S.Boolean,
  excludeCfgTest: S.Boolean,
  maxFileBytes: S.Int,
  maxFiles: S.Int,
  maxTotalBytes: S.Int,
  maxDepth: S.Int,
  allowlist: CrateAllowlist,
});
export type CrateAuditOptions = typeof CrateAuditOptions.Type;

export const CrateAuditReport = S.Struct({
  crate: S.String,
  crateName: S.NullOr(S.String),
  edition: S.NullOr(RustEdition),
  verdict: S.Literals(["pass", "rejected"]),
  options: CrateAuditOptions,
  workspaceRoot: S.NullOr(S.String),
  workspaceTrimmed: S.Boolean,
  memberPaths: S.Array(S.String),
  fileCount: S.Int,
  crateSourceHash: S.NullOr(S.String),
  allowlistDigest: S.String,
  functions: S.Array(S.String),
  targetFunctions: S.Array(S.String),
  excludedFunctions: S.Array(S.String),
  issues: S.Array(S.String),
  diagnostics: S.Array(CrateDiagnostic),
});
export type CrateAuditReport = typeof CrateAuditReport.Type;

export interface CrateAuditRequest {
  readonly cwd: string;
  readonly crateDir: string;
  readonly trimWorkspace?: boolean | undefined;
  readonly excludeCfgTest?: boolean | undefined;
  readonly maxFileBytes?: number | undefined;
  readonly maxFiles?: number | undefined;
  readonly maxTotalBytes?: number | undefined;
  readonly maxDepth?: number | undefined;
  readonly allowExternal?: boolean | undefined;
  readonly allowlist?: CrateAllowlist | undefined;
}

export class CrateAuditError extends S.TaggedError<
  CrateAuditError,
  { readonly brand: unique symbol }
>()("CrateAuditError", {
  code: S.Literals([
    "missing-cwd",
    "missing-crate",
    "not-directory",
    "parser",
    "stage",
  ]),
  message: S.String,
}) {}

type Read =
  | { readonly _tag: "Ok"; readonly text: string }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Rejected"; readonly issue: string };
type Staged = { readonly rel: string; readonly text: string };
type Budget = {
  readonly maxFiles: number;
  readonly maxTotalBytes: number;
  readonly maxDepth: number;
  files: number;
  bytes: number;
};
const posix = (p: string) => A.join(Str.split(path.sep)(p), "/");
const hasWs = (t: string) => /^\s*\[workspace\]\s*$/mu.test(t);
const asEd = (v: string | undefined) =>
  v === "2021" || v === "2024" ? v : undefined;
const excl = (xs: ReadonlyArray<string>) =>
  A.filter(xs, (f) => !S.is(RustTargetFunction)(f));
const rj = (issue: string): Read => ({ _tag: "Rejected", issue });
const aErr = (code: CrateAuditError["code"], message: string) =>
  CrateAuditError.make({ code, message });

const readIn = (root: string, p: string, lbl: string, max: number): Read => {
  const st = lst(p);
  if (!st) return { _tag: "Missing" };
  if (st.isSymbolicLink()) return rj(`Symlink rejected: ${lbl}`);
  const real = realOf(p);
  if (!real || !within(root, real))
    return rj(`Path escapes crate root: ${lbl}`);
  if (!st.isFile()) return rj(`Not a file: ${lbl}`);
  const bad = rj(`Unreadable file: ${lbl}`);
  const op = Res.try(() => fs.openSync(p, OPEN_FLAGS));
  if (Res.isFailure(op)) return bad;
  const fd = op.success;
  const rd = Res.try((): Read => {
    const fst = fs.fstatSync(fd);
    if (!fst.isFile() || fst.ino !== st.ino || fst.dev !== st.dev)
      return rj(`File changed during audit: ${lbl}`);
    return fst.size > max
      ? rj(`File exceeds byte limit: ${lbl}`)
      : { _tag: "Ok", text: readUtf8Strict(fd) };
  });
  return Res.isFailure(Res.try(() => fs.closeSync(fd)))
    ? bad
    : Res.getOrElse(rd, () => bad);
};

const walkSrc = (
  root: string,
  dir: string,
  lbl: string,
  depth: number,
  max: number,
  b: Budget,
  out: Array<Staged>,
  iss: Array<string>
): boolean => {
  if (depth > b.maxDepth) {
    iss.push(
      `BUDGET_MAX_DEPTH: directory depth exceeds ${String(b.maxDepth)}: ${lbl}`
    );
    return false;
  }
  for (const name of A.sort(fs.readdirSync(dir), Order.String)) {
    const [abs, rel] = [path.join(dir, name), `${lbl}/${name}`];
    if ((b.files += 1) > b.maxFiles) {
      iss.push(
        `BUDGET_MAX_FILES: entry count exceeds ${String(b.maxFiles)}: ${rel}`
      );
      return false;
    }
    const st = lst(abs);
    if (!st) {
      iss.push(`Entry vanished during audit: ${rel}`);
      continue;
    }
    if (st.isSymbolicLink()) {
      iss.push(`Symlink rejected: ${rel}`);
      continue;
    }
    const real = realOf(abs);
    if (!real || !within(root, real)) {
      iss.push(`Path escapes crate root: ${rel}`);
      continue;
    }
    if (st.isDirectory()) {
      if (
        !SKIP.has(name) &&
        !walkSrc(root, abs, rel, depth + 1, max, b, out, iss)
      )
        return false;
      continue;
    }
    const over = (n: number) => {
      if (b.bytes + n <= b.maxTotalBytes) return false;
      iss.push(
        `BUDGET_MAX_TOTAL_BYTES: total bytes exceed ${String(b.maxTotalBytes)}: ${rel}`
      );
      return true;
    };
    if (over(st.size)) return false;
    const r = readIn(root, abs, rel, max);
    if (r._tag === "Rejected") iss.push(r.issue);
    if (r._tag !== "Ok") continue;
    const bytes = Buffer.byteLength(r.text);
    if (over(bytes)) return false;
    b.bytes += bytes;
    out.push({ rel, text: r.text });
  }
  return true;
};

const findWs = (cr: string, ceil: string | undefined) => {
  for (let cur = path.dirname(cr); ceil === undefined || within(ceil, cur);) {
    if (lst(cur)?.isSymbolicLink() === true)
      return Res.fail(`Symlink rejected: ${posix(path.relative(cr, cur))}`);
    const tp = path.join(cur, "Cargo.toml");
    const r = readIn(cur, tp, posix(path.relative(cr, tp)), MAX_TOML);
    if (r._tag === "Rejected") return Res.fail(r.issue);
    if (r._tag === "Ok" && hasWs(r.text))
      return Res.succeed({ dir: cur, toml: r.text });
    const par = path.dirname(cur);
    if (par === cur) break;
    cur = par;
  }
  return Res.succeed(undefined);
};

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
const rejRep = (
  base: CrateAuditReport,
  issues: ReadonlyArray<string>,
  ex: Partial<CrateAuditReport> = {}
): CrateAuditReport => ({
  ...base,
  ...ex,
  issues,
  diagnostics: ex.diagnostics ?? sortD(A.map(issues, classifyAuditIssue)),
});

type Plan = {
  readonly _tag: "Plan";
  readonly base: CrateAuditReport;
  readonly crateName: string;
  readonly edition: "2021" | "2024";
  readonly crateRel: string;
  readonly workspaceTrimmed: boolean;
  readonly staged: ReadonlyArray<Staged>;
  readonly scope: CrateScope;
  readonly draft: ReadonlyArray<string>;
  readonly draftTargets: A.NonEmptyReadonlyArray<string>;
  readonly maxFileBytes: number | undefined;
};

const planAudit = (
  req: CrateAuditRequest
): Res.Result<
  Plan | { readonly _tag: "Report"; readonly report: CrateAuditReport },
  Pick<CrateAuditError, "code" | "message">
> => {
  const absCwd = path.resolve(req.cwd);
  const realCwd = realOf(absCwd);
  if (!realCwd || !lst(realCwd)?.isDirectory())
    return Res.fail({
      code: "missing-cwd",
      message: `Working directory does not exist: ${req.cwd}`,
    });
  const show = (p: string) =>
    within(realCwd, p) ? posix(path.relative(realCwd, p)) || "." : posix(p);
  const requested = path.resolve(absCwd, req.crateDir);
  const logical =
    (within(absCwd, requested)
      ? path.relative(absCwd, requested)
      : undefined) ??
    (within(realCwd, requested)
      ? path.relative(realCwd, requested)
      : undefined);
  const target =
    logical === undefined ? requested : path.join(realCwd, logical);
  const label = show(target);
  const options: CrateAuditOptions = {
    trimWorkspace: req.trimWorkspace === true,
    excludeCfgTest: req.excludeCfgTest === true,
    maxFileBytes: req.maxFileBytes ?? DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES,
    maxFiles: req.maxFiles ?? 2048,
    maxTotalBytes: req.maxTotalBytes ?? 33_554_432,
    maxDepth: req.maxDepth ?? 32,
    allowlist: req.allowlist ?? {
      allowedNoStdDeps: [],
      allowedFeatures: [],
      allowedCrateTypes: [],
    },
  };
  const base: CrateAuditReport = {
    crate: label,
    crateName: null,
    edition: null,
    verdict: "rejected",
    options,
    workspaceRoot: null,
    workspaceTrimmed: false,
    memberPaths: [],
    fileCount: 0,
    crateSourceHash: null,
    allowlistDigest: crateAllowlistDigest(options.allowlist),
    functions: [],
    targetFunctions: [],
    excludedFunctions: [],
    issues: [],
    diagnostics: [],
  };
  const rej = (
    issues: ReadonlyArray<string>,
    ex: Partial<CrateAuditReport> = {}
  ) =>
    Res.succeed({ _tag: "Report" as const, report: rejRep(base, issues, ex) });
  if (logical === undefined && req.allowExternal !== true)
    return rej([`Path escapes repo root: ${label}`]);
  const lnk =
    logical === undefined ? undefined : linkedComponent(realCwd, logical);
  if (lnk !== undefined) return rej([`Symlink rejected: ${lnk}`]);
  const tst = lst(target);
  if (!tst)
    return Res.fail({
      code: "missing-crate",
      message: `Crate directory does not exist: ${label}`,
    });
  if (tst.isSymbolicLink()) return rej([`Symlink rejected: ${label}`]);
  if (!tst.isDirectory())
    return Res.fail({
      code: "not-directory",
      message: `Crate path is not a directory: ${label}`,
    });
  const cr = realOf(target);
  if (!cr) return rej([`Unresolvable path: ${label}`]);
  if (logical !== undefined && !within(realCwd, cr))
    return rej([`Path escapes repo root: ${label}`]);
  const cargo = readIn(cr, path.join(cr, "Cargo.toml"), "Cargo.toml", MAX_TOML);
  if (cargo._tag === "Rejected") return rej([cargo.issue]);
  if (cargo._tag === "Missing") return rej(["Missing Cargo.toml"]);
  const srcDir = path.join(cr, "src");
  const sst = lst(srcDir);
  if (sst?.isSymbolicLink() === true) return rej(["Symlink rejected: src"]);
  if (!sst?.isDirectory()) return rej(["Missing src directory"]);
  const sReal = realOf(srcDir);
  if (!sReal || !within(cr, sReal))
    return rej(["Path escapes crate root: src"]);
  const cName = tOps.cargoTomlString(cargo.text, "package", "name");
  if (cName === undefined)
    return rej(["Unable to resolve crate name from Cargo.toml"]);
  const ws = hasWs(cargo.text)
    ? Res.succeed(undefined)
    : findWs(cr, within(realCwd, cr) ? realCwd : undefined);
  if (Res.isFailure(ws)) return rej([ws.failure], { crateName: cName });
  const wi = ws.success;
  const ed =
    asEd(tOps.cargoTomlString(cargo.text, "package", "edition")) ??
    asEd(
      wi
        ? tOps.cargoTomlString(wi.toml, "workspace.package", "edition")
        : undefined
    ) ??
    "2024";
  const known = {
    crateName: cName,
    edition: ed,
    workspaceRoot: wi ? show(wi.dir) : null,
  };
  const cRel = wi ? posix(path.relative(wi.dir, cr)) : ".";
  const at = (rel: string) => (cRel === "." ? rel : `${cRel}/${rel}`);
  const wsDir = wi?.dir ?? cr;
  const cl = resolveCrateMembers({
    workspaceRoot: wsDir,
    crateRoot: cRel,
    trim: options.trimWorkspace,
    excludeCfgTest: options.excludeCfgTest,
  });
  if (Res.isFailure(cl))
    return rej([`Path dependency rejected: ${cl.failure}`], known);
  const members = cl.success;
  const wMem = { ...known, memberPaths: members };
  const [staged, issues, srcFiles, depFiles]: [
    Array<Staged>,
    Array<string>,
    Array<Staged>,
    Array<Staged>,
  ] = [[], [], [], []];
  const pushOpt = (
    r: string,
    nm: string,
    rel: string,
    lim: number,
    dst: Array<Staged>
  ) => {
    const x = readIn(r, path.join(r, nm), rel, lim);
    if (x._tag === "Ok") dst.push({ rel, text: x.text });
    else if (x._tag === "Rejected") issues.push(x.issue);
  };
  if (wi) {
    staged.push({ rel: "Cargo.toml", text: wi.toml });
    pushOpt(wi.dir, "Cargo.lock", "Cargo.lock", MAX_TOML, staged);
  }
  staged.push({ rel: at("Cargo.toml"), text: cargo.text });
  pushOpt(cr, "build.rs", at("build.rs"), options.maxFileBytes, staged);
  if (!wi) pushOpt(cr, "Cargo.lock", at("Cargo.lock"), MAX_TOML, staged);
  const b: Budget = {
    maxFiles: options.maxFiles,
    maxTotalBytes: options.maxTotalBytes,
    maxDepth: options.maxDepth,
    files: 0,
    bytes: 0,
  };
  walkSrc(cr, srcDir, "src", 1, options.maxFileBytes, b, srcFiles, issues);
  for (const rel of issues.length > 0 ? [] : members) {
    if (rel === cRel) continue;
    const under = (x: string) => (rel === "." ? x : `${rel}/${x}`);
    const link = linkedComponent(wsDir, rel);
    const dr = link === undefined ? realOf(path.join(wsDir, rel)) : undefined;
    if (link !== undefined) {
      issues.push(`Symlink rejected: ${link}`);
      continue;
    }
    if (!dr || !within(wsDir, dr)) {
      issues.push(`Path escapes repo root: ${rel}`);
      continue;
    }
    const t = readIn(
      dr,
      path.join(dr, "Cargo.toml"),
      under("Cargo.toml"),
      MAX_TOML
    );
    if (t._tag === "Rejected") issues.push(t.issue);
    else if (t._tag === "Missing") issues.push(`Missing Cargo.toml: ${rel}`);
    else if (rel !== ".")
      depFiles.push({ rel: under("Cargo.toml"), text: t.text });
    pushOpt(dr, "build.rs", under("build.rs"), options.maxFileBytes, depFiles);
    const ds = path.join(dr, "src");
    const dst = lst(ds);
    if (dst?.isSymbolicLink() === true)
      issues.push(`Symlink rejected: ${under("src")}`);
    else if (!dst?.isDirectory()) issues.push(`Missing src directory: ${rel}`);
    else
      walkSrc(
        dr,
        ds,
        under("src"),
        1,
        options.maxFileBytes,
        b,
        depFiles,
        issues
      );
  }
  if (issues.length > 0) return rej(sortedUnique(issues), wMem);
  staged.push(
    ...A.map(srcFiles, (f) => ({ ...f, rel: at(f.rel) })),
    ...depFiles
  );
  const sc = resolveCrateScope({
    crateRoot: cRel,
    memberPaths: members,
    contents: new Map(A.map(staged, (x) => [x.rel, x.text] as const)),
    excludeCfgTest: options.excludeCfgTest,
    trim: options.trimWorkspace,
    workspaceToml: wi?.toml,
  });
  if (Res.isFailure(sc)) return rej([scopeMsg(sc.failure)], wMem);
  const scope = sc.success;
  const fin = A.map(staged, (x) =>
    wi && scope.workspaceToml !== undefined && x.rel === "Cargo.toml"
      ? { rel: x.rel, text: scope.workspaceToml }
      : x
  );
  const draft = scope.qualifiedFunctions;
  const dt = A.filter(draft, S.is(RustTargetFunction));
  if (!A.isReadonlyArrayNonEmpty(dt))
    return rej([NO_TARGET], {
      ...wMem,
      functions: draft,
      excludedFunctions: draft,
    });
  return Res.succeed({
    _tag: "Plan" as const,
    base: { ...base, ...wMem },
    crateName: cName,
    edition: ed,
    crateRel: cRel,
    workspaceTrimmed: wi !== undefined && scope.workspaceTrimmed,
    staged: fin,
    scope,
    draft,
    draftTargets: dt,
    maxFileBytes: req.maxFileBytes,
  });
};

const scrub = (t: string, r: string) =>
  Str.replaceAll(r, ".")(Str.replaceAll(`${r}${path.sep}`, "")(t));
const scrubD = (d: CrateDiagnostic, r: string) =>
  makeCrateDiagnostic({
    ...d,
    message: scrub(d.message, r),
    ...(d.path === undefined ? {} : { path: scrub(d.path, r) }),
    ...(d.symbol === undefined ? {} : { symbol: scrub(d.symbol, r) }),
  });

const valStage = (p: Plan, root: string): CrateAuditReport => {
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
    return rejRep(p.base, [scrub(v0.failure.legacyReason, root)], {
      functions: p.draft,
      targetFunctions: p.draftTargets,
      excludedFunctions: excl(p.draft),
      diagnostics: [scrubD(v0.failure.diagnostic, root)],
    });
  const v = v0.success;
  const sc = resolveCrateScope({
    crateRoot: p.crateRel,
    memberPaths: v.memberPaths,
    contents: v.contents,
    excludeCfgTest: o.excludeCfgTest,
    strippedContents: v.strippedContents,
    reuse: p.scope,
  });
  if (Res.isFailure(sc)) return rejRep(p.base, [scopeMsg(sc.failure)]);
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
    const pl = planAudit(req);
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
