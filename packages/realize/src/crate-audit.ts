import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { stageEphemeralFiles } from "./ephemeral-stage.ts";
import {
  collectAndValidateRustCrateDetailed,
  RustEdition,
  RustTargetFunction,
} from "./rust-crate-collect.ts";
import { cargoTomlString } from "./rust-crate-toml.ts";
import {
  type CrateScope,
  crateScopeFailureMessage,
  resolveCrateMembers,
  resolveCrateScope,
} from "./rust-crate.ts";
import {
  analyzeCrateDeadCode,
  classifyAuditIssue,
  CrateDiagnostic,
  makeCrateDiagnostic,
  sortCrateDiagnostics,
} from "./rust-diagnostics.ts";
import { isolatedTempRoot } from "./rust-guard.ts";

export const DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES = 262_144;
const DEFAULT_CRATE_AUDIT_MAX_FILES = 2048;
const DEFAULT_CRATE_AUDIT_MAX_TOTAL_BYTES = 33_554_432;
const DEFAULT_CRATE_AUDIT_MAX_DEPTH = 32;
const MAX_TOML_BYTES = 1_048_576;
const SKIP_DIRS = new Set([".git", "target", "node_modules"]);
const LEAN_DIR = "proofseam_audit_lean";

export const CrateAuditOptions = S.Struct({
  trimWorkspace: S.Boolean,
  excludeCfgTest: S.Boolean,
  maxFileBytes: S.Int,
  maxFiles: S.Int,
  maxTotalBytes: S.Int,
  maxDepth: S.Int,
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
}

type Read =
  | { readonly _tag: "Ok"; readonly text: string }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Rejected"; readonly issue: string };

const lst = (p: string) => fs.lstatSync(p, { throwIfNoEntry: false });
const sorted = (xs: Iterable<string>) =>
  A.sort(A.dedupe(A.fromIterable(xs)), Order.String);
const posix = (p: string) => A.join(Str.split(path.sep)(p), "/");
const within = (root: string, p: string) => {
  const rel = path.relative(root, p);
  return (
    rel === "" ||
    (rel !== ".." &&
      !Str.startsWith(`..${path.sep}`)(rel) &&
      !path.isAbsolute(rel))
  );
};
const realOf = (p: string): string | undefined =>
  Result.getOrUndefined(Result.try(() => fs.realpathSync(p)));
const linkedComponent = (base: string, rel: string): string | undefined => {
  let cur = base;
  const seen: Array<string> = [];
  for (const seg of A.filter(Str.split(path.sep)(rel), (x) => x !== "")) {
    cur = path.join(cur, seg);
    seen.push(seg);
    if (lst(cur)?.isSymbolicLink() === true) return A.join(seen, "/");
  }
  return undefined;
};
const OPEN_FLAGS =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

const readContained = (
  root: string,
  p: string,
  label: string,
  max: number
): Read => {
  const st = lst(p);
  if (st === undefined) return { _tag: "Missing" };
  if (st.isSymbolicLink())
    return { _tag: "Rejected", issue: `Symlink rejected: ${label}` };
  const real = realOf(p);
  if (real === undefined || !within(root, real))
    return { _tag: "Rejected", issue: `Path escapes crate root: ${label}` };
  if (!st.isFile()) return { _tag: "Rejected", issue: `Not a file: ${label}` };
  const unreadable: Read = {
    _tag: "Rejected",
    issue: `Unreadable file: ${label}`,
  };
  const opened = Result.try(() => fs.openSync(p, OPEN_FLAGS));
  if (Result.isFailure(opened)) return unreadable;
  const fd = opened.success;
  const read = Result.try((): Read => {
    const fst = fs.fstatSync(fd);
    if (!fst.isFile() || fst.ino !== st.ino || fst.dev !== st.dev)
      return { _tag: "Rejected", issue: `File changed during audit: ${label}` };
    if (fst.size > max)
      return { _tag: "Rejected", issue: `File exceeds byte limit: ${label}` };
    return { _tag: "Ok", text: fs.readFileSync(fd, "utf8") };
  });
  const closed = Result.try(() => fs.closeSync(fd));
  if (Result.isFailure(closed)) return unreadable;
  return Result.getOrElse(read, () => unreadable);
};

const hasWorkspace = (toml: string) => /^\s*\[workspace\]\s*$/mu.test(toml);
const asEdition = (v: string | undefined) =>
  v === "2021" || v === "2024" ? v : undefined;

interface Staged {
  readonly rel: string;
  readonly text: string;
}

interface Budget {
  readonly maxFiles: number;
  readonly maxTotalBytes: number;
  readonly maxDepth: number;
  files: number;
  bytes: number;
}

const walkSrc = (
  root: string,
  dir: string,
  label: string,
  depth: number,
  max: number,
  budget: Budget,
  out: Array<Staged>,
  issues: Array<string>
): boolean => {
  if (depth > budget.maxDepth) {
    issues.push(
      `BUDGET_MAX_DEPTH: directory depth exceeds ${String(budget.maxDepth)}: ${label}`
    );
    return false;
  }
  for (const name of A.sort(fs.readdirSync(dir), Order.String)) {
    const [abs, rel] = [path.join(dir, name), `${label}/${name}`];
    budget.files += 1;
    if (budget.files > budget.maxFiles) {
      issues.push(
        `BUDGET_MAX_FILES: entry count exceeds ${String(budget.maxFiles)}: ${rel}`
      );
      return false;
    }
    const st = lst(abs);
    if (st === undefined) {
      issues.push(`Entry vanished during audit: ${rel}`);
      continue;
    }
    if (st.isSymbolicLink()) {
      issues.push(`Symlink rejected: ${rel}`);
      continue;
    }
    const real = realOf(abs);
    if (real === undefined || !within(root, real)) {
      issues.push(`Path escapes crate root: ${rel}`);
      continue;
    }
    if (st.isDirectory()) {
      if (SKIP_DIRS.has(name)) continue;
      if (!walkSrc(root, abs, rel, depth + 1, max, budget, out, issues))
        return false;
      continue;
    }
    const overBytes = (n: number) => {
      if (budget.bytes + n <= budget.maxTotalBytes) return false;
      issues.push(
        `BUDGET_MAX_TOTAL_BYTES: total bytes exceed ${String(budget.maxTotalBytes)}: ${rel}`
      );
      return true;
    };
    if (overBytes(st.size)) return false;
    const r = readContained(root, abs, rel, max);
    if (r._tag === "Rejected") issues.push(r.issue);
    if (r._tag !== "Ok") continue;
    const bytes = Buffer.byteLength(r.text);
    if (overBytes(bytes)) return false;
    budget.bytes += bytes;
    out.push({ rel, text: r.text });
  }
  return true;
};

const findWorkspace = (
  crateRoot: string,
  ceiling: string | undefined
): Result.Result<
  { readonly dir: string; readonly toml: string } | undefined,
  string
> => {
  let cur = path.dirname(crateRoot);
  while (ceiling === undefined || within(ceiling, cur)) {
    if (lst(cur)?.isSymbolicLink() === true)
      return Result.fail(
        `Symlink rejected: ${posix(path.relative(crateRoot, cur))}`
      );
    const r = readContained(
      cur,
      path.join(cur, "Cargo.toml"),
      posix(path.relative(crateRoot, path.join(cur, "Cargo.toml"))),
      MAX_TOML_BYTES
    );
    if (r._tag === "Rejected") return Result.fail(r.issue);
    if (r._tag === "Ok" && hasWorkspace(r.text))
      return Result.succeed({ dir: cur, toml: r.text });
    const parent = path.dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
  return Result.succeed(undefined);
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

export class CrateAuditError extends S.TaggedError<
  CrateAuditError,
  { readonly brand: unique symbol }
>()("CrateAuditError", {
  code: S.Literals(["missing-cwd", "missing-crate", "not-directory", "stage"]),
  message: S.String,
}) {}
type AuditFailure = Pick<CrateAuditError, "code" | "message">;

interface Known {
  readonly crateName: string;
  readonly edition: "2021" | "2024";
  readonly workspaceRoot: string | null;
}
interface Plan {
  readonly _tag: "Plan";
  readonly base: CrateAuditReport;
  readonly known: Known;
  readonly crateRel: string;
  readonly workspaceTrimmed: boolean;
  readonly staged: ReadonlyArray<Staged>;
  readonly scope: CrateScope;
  readonly draft: ReadonlyArray<string>;
  readonly draftTargets: A.NonEmptyReadonlyArray<string>;
  readonly maxFileBytes: number | undefined;
}
type Planned =
  | Plan
  | { readonly _tag: "Report"; readonly report: CrateAuditReport };

const NO_TARGET = "NO_TARGET_FUNCTION: no valid Rust target function";
const excluded = (fns: ReadonlyArray<string>) =>
  A.filter(fns, (fn) => !S.is(RustTargetFunction)(fn));

const planAudit = (
  req: CrateAuditRequest
): Result.Result<Planned, AuditFailure> => {
  const absCwd = path.resolve(req.cwd);
  const realCwd = realOf(absCwd);
  if (realCwd === undefined || !lst(realCwd)?.isDirectory())
    return Result.fail({
      code: "missing-cwd",
      message: `Working directory does not exist: ${req.cwd}`,
    });
  const show = (p: string) =>
    within(realCwd, p) ? posix(path.relative(realCwd, p)) || "." : posix(p);
  const requested = path.resolve(absCwd, req.crateDir);
  const relIn = (base: string) =>
    within(base, requested) ? path.relative(base, requested) : undefined;
  const logical = relIn(absCwd) ?? relIn(realCwd);
  const target =
    logical === undefined ? requested : path.join(realCwd, logical);
  const label = show(target);
  const options: CrateAuditOptions = {
    trimWorkspace: req.trimWorkspace === true,
    excludeCfgTest: req.excludeCfgTest === true,
    maxFileBytes: req.maxFileBytes ?? DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES,
    maxFiles: req.maxFiles ?? DEFAULT_CRATE_AUDIT_MAX_FILES,
    maxTotalBytes: req.maxTotalBytes ?? DEFAULT_CRATE_AUDIT_MAX_TOTAL_BYTES,
    maxDepth: req.maxDepth ?? DEFAULT_CRATE_AUDIT_MAX_DEPTH,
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
    functions: [],
    targetFunctions: [],
    excludedFunctions: [],
    issues: [],
    diagnostics: [],
  };
  const reject = (
    issues: ReadonlyArray<string>,
    extra: Partial<CrateAuditReport> = {}
  ) =>
    Result.succeed<Planned>({
      _tag: "Report",
      report: {
        ...base,
        ...extra,
        issues,
        diagnostics:
          extra.diagnostics ??
          sortCrateDiagnostics(A.map(issues, classifyAuditIssue)),
      },
    });
  if (logical === undefined && req.allowExternal !== true)
    return reject([`Path escapes repo root: ${label}`]);
  const linked =
    logical === undefined ? undefined : linkedComponent(realCwd, logical);
  if (linked !== undefined) return reject([`Symlink rejected: ${linked}`]);
  const tst = lst(target);
  if (tst === undefined)
    return Result.fail({
      code: "missing-crate",
      message: `Crate directory does not exist: ${label}`,
    });
  if (tst.isSymbolicLink()) return reject([`Symlink rejected: ${label}`]);
  if (!tst.isDirectory())
    return Result.fail({
      code: "not-directory",
      message: `Crate path is not a directory: ${label}`,
    });
  const crateRoot = realOf(target);
  if (crateRoot === undefined) return reject([`Unresolvable path: ${label}`]);
  if (logical !== undefined && !within(realCwd, crateRoot))
    return reject([`Path escapes repo root: ${label}`]);
  const cargo = readContained(
    crateRoot,
    path.join(crateRoot, "Cargo.toml"),
    "Cargo.toml",
    MAX_TOML_BYTES
  );
  if (cargo._tag === "Rejected") return reject([cargo.issue]);
  if (cargo._tag === "Missing") return reject(["Missing Cargo.toml"]);
  const srcDir = path.join(crateRoot, "src");
  const sst = lst(srcDir);
  if (sst?.isSymbolicLink() === true) return reject(["Symlink rejected: src"]);
  if (sst === undefined || !sst.isDirectory())
    return reject(["Missing src directory"]);
  const srcReal = realOf(srcDir);
  if (srcReal === undefined || !within(crateRoot, srcReal))
    return reject(["Path escapes crate root: src"]);
  const crateName = cargoTomlString({
    toml: cargo.text,
    section: "package",
    key: "name",
  });
  if (crateName === undefined)
    return reject(["Unable to resolve crate name from Cargo.toml"]);
  const ceiling = within(realCwd, crateRoot) ? realCwd : undefined;
  const ws = hasWorkspace(cargo.text)
    ? Result.succeed(undefined)
    : findWorkspace(crateRoot, ceiling);
  if (Result.isFailure(ws)) return reject([ws.failure], { crateName });
  const wsInfo = ws.success;
  const wsEdition =
    wsInfo === undefined
      ? undefined
      : cargoTomlString({
          toml: wsInfo.toml,
          section: "workspace.package",
          key: "edition",
        });
  const known: Known = {
    crateName,
    edition:
      asEdition(
        cargoTomlString({
          toml: cargo.text,
          section: "package",
          key: "edition",
        })
      ) ??
      asEdition(wsEdition) ??
      "2024",
    workspaceRoot: wsInfo === undefined ? null : show(wsInfo.dir),
  };
  const crateRel =
    wsInfo === undefined ? "." : posix(path.relative(wsInfo.dir, crateRoot));
  const at = (rel: string) => (crateRel === "." ? rel : `${crateRel}/${rel}`);
  const wsDir = wsInfo?.dir ?? crateRoot;
  const closure = resolveCrateMembers({
    workspaceRoot: wsDir,
    crateRoot: crateRel,
    trim: options.trimWorkspace,
    excludeCfgTest: options.excludeCfgTest,
  });
  if (Result.isFailure(closure))
    return reject([`Path dependency rejected: ${closure.failure}`], known);
  const members = closure.success;
  const withMembers = { ...known, memberPaths: members };
  const staged: Array<Staged> = [];
  const issues: Array<string> = [];
  if (wsInfo !== undefined) {
    staged.push({ rel: "Cargo.toml", text: wsInfo.toml });
    const lock = readContained(
      wsInfo.dir,
      path.join(wsInfo.dir, "Cargo.lock"),
      "Cargo.lock",
      MAX_TOML_BYTES
    );
    if (lock._tag === "Ok") staged.push({ rel: "Cargo.lock", text: lock.text });
    else if (lock._tag === "Rejected") issues.push(lock.issue);
  }
  staged.push({ rel: at("Cargo.toml"), text: cargo.text });
  const extras: ReadonlyArray<readonly [string, number]> =
    wsInfo === undefined
      ? [
          ["build.rs", options.maxFileBytes],
          ["Cargo.lock", MAX_TOML_BYTES],
        ]
      : [["build.rs", options.maxFileBytes]];
  for (const [name, limit] of extras) {
    const r = readContained(crateRoot, path.join(crateRoot, name), name, limit);
    if (r._tag === "Ok") staged.push({ rel: at(name), text: r.text });
    else if (r._tag === "Rejected") issues.push(r.issue);
  }
  const srcFiles: Array<Staged> = [];
  const budget: Budget = {
    maxFiles: options.maxFiles,
    maxTotalBytes: options.maxTotalBytes,
    maxDepth: options.maxDepth,
    files: 0,
    bytes: 0,
  };
  walkSrc(
    crateRoot,
    srcDir,
    "src",
    1,
    options.maxFileBytes,
    budget,
    srcFiles,
    issues
  );
  const depFiles: Array<Staged> = [];
  for (const rel of issues.length > 0 ? [] : members) {
    if (rel === crateRel) continue;
    const under = (x: string) => (rel === "." ? x : `${rel}/${x}`);
    const link = linkedComponent(wsDir, rel);
    const depRoot =
      link === undefined ? realOf(path.join(wsDir, rel)) : undefined;
    if (link !== undefined) issues.push(`Symlink rejected: ${link}`);
    else if (depRoot === undefined || !within(wsDir, depRoot))
      issues.push(`Path escapes repo root: ${rel}`);
    else {
      const toml = readContained(
        depRoot,
        path.join(depRoot, "Cargo.toml"),
        under("Cargo.toml"),
        MAX_TOML_BYTES
      );
      if (toml._tag === "Rejected") issues.push(toml.issue);
      else if (toml._tag === "Missing")
        issues.push(`Missing Cargo.toml: ${rel}`);
      else if (rel !== ".")
        depFiles.push({ rel: under("Cargo.toml"), text: toml.text });
      const br = readContained(
        depRoot,
        path.join(depRoot, "build.rs"),
        under("build.rs"),
        options.maxFileBytes
      );
      if (br._tag === "Ok")
        depFiles.push({ rel: under("build.rs"), text: br.text });
      else if (br._tag === "Rejected") issues.push(br.issue);
      const depSrc = path.join(depRoot, "src");
      const dst = lst(depSrc);
      if (dst?.isSymbolicLink() === true)
        issues.push(`Symlink rejected: ${under("src")}`);
      else if (dst === undefined || !dst.isDirectory())
        issues.push(`Missing src directory: ${rel}`);
      else
        walkSrc(
          depRoot,
          depSrc,
          under("src"),
          1,
          options.maxFileBytes,
          budget,
          depFiles,
          issues
        );
    }
  }
  if (issues.length > 0) return reject(sorted(issues), withMembers);
  staged.push(
    ...A.map(srcFiles, (f) => ({ ...f, rel: at(f.rel) })),
    ...depFiles
  );
  const scoped = resolveCrateScope({
    crateRoot: crateRel,
    memberPaths: members,
    contents: new Map(A.map(staged, (x) => [x.rel, x.text] as const)),
    excludeCfgTest: options.excludeCfgTest,
    trim: options.trimWorkspace,
    workspaceToml: wsInfo?.toml,
  });
  if (Result.isFailure(scoped))
    return reject([crateScopeFailureMessage(scoped.failure)], withMembers);
  const scope = scoped.success;
  const wsToml = scope.workspaceToml;
  const stagedFinal = A.map(staged, (x) =>
    wsInfo !== undefined && wsToml !== undefined && x.rel === "Cargo.toml"
      ? { rel: x.rel, text: wsToml }
      : x
  );
  const draft = scope.qualifiedFunctions;
  const draftTargets = A.filter(draft, S.is(RustTargetFunction));
  if (!A.isReadonlyArrayNonEmpty(draftTargets))
    return reject([NO_TARGET], {
      ...withMembers,
      functions: draft,
      excludedFunctions: draft,
    });
  return Result.succeed<Planned>({
    _tag: "Plan",
    base: { ...base, ...withMembers },
    known,
    crateRel,
    workspaceTrimmed: wsInfo !== undefined && scope.workspaceTrimmed,
    staged: stagedFinal,
    scope,
    draft,
    draftTargets,
    maxFileBytes: req.maxFileBytes,
  });
};

const scrubStageRoot = (text: string, stageRoot: string): string =>
  Str.replaceAll(
    stageRoot,
    "."
  )(Str.replaceAll(`${stageRoot}${path.sep}`, "")(text));

const scrubDiagnostic = (
  d: CrateDiagnostic,
  stageRoot: string
): CrateDiagnostic =>
  makeCrateDiagnostic({
    code: d.code,
    severity: d.severity,
    category: d.category,
    message: scrubStageRoot(d.message, stageRoot),
    path: d.path === undefined ? undefined : scrubStageRoot(d.path, stageRoot),
    symbol:
      d.symbol === undefined ? undefined : scrubStageRoot(d.symbol, stageRoot),
    fieldPath: d.fieldPath,
    visibility: d.visibility,
    context: d.context,
    hint: d.hint,
  });

const validateStage = (p: Plan, stageRoot: string): CrateAuditReport => {
  const opts = p.base.options;
  const reject = (
    issues: ReadonlyArray<string>,
    extra: Partial<CrateAuditReport> = {}
  ): CrateAuditReport => ({
    ...p.base,
    ...extra,
    issues,
    diagnostics:
      extra.diagnostics ??
      sortCrateDiagnostics(A.map(issues, classifyAuditIssue)),
  });
  const validation = collectAndValidateRustCrateDetailed({
    workspaceRoot: stageRoot,
    aeneasModuleName: "ProofseamAuditCrate",
    manifest: {
      crateRoot: p.crateRel,
      crateName: p.known.crateName,
      edition: p.known.edition,
      targetFunctions: p.draftTargets,
      ...(opts.excludeCfgTest ? { excludeCfgTest: true } : {}),
      ...(opts.trimWorkspace ? { workspaceSubset: true } : {}),
      ...(p.maxFileBytes === undefined ? {} : { maxFileBytes: p.maxFileBytes }),
      leanBundle,
    },
  });
  if (Result.isFailure(validation)) {
    const scrubbed = scrubStageRoot(validation.failure.legacyReason, stageRoot);
    return reject([scrubbed], {
      functions: p.draft,
      targetFunctions: p.draftTargets,
      excludedFunctions: excluded(p.draft),
      diagnostics: [scrubDiagnostic(validation.failure.diagnostic, stageRoot)],
    });
  }
  const v = validation.success;
  const scoped = resolveCrateScope({
    crateRoot: p.crateRel,
    memberPaths: v.memberPaths,
    contents: v.contents,
    excludeCfgTest: opts.excludeCfgTest,
    strippedContents: v.strippedContents,
    reuse: p.scope,
  });
  if (Result.isFailure(scoped))
    return reject([crateScopeFailureMessage(scoped.failure)]);
  const fns = scoped.success.qualifiedFunctions;
  const targets = A.filter(fns, S.is(RustTargetFunction));
  const pass = A.isReadonlyArrayNonEmpty(targets);
  const deadCodeDiags = analyzeCrateDeadCode({
    scope: scoped.success,
    excludeCfgTest: opts.excludeCfgTest,
  });
  const issues = pass ? [] : [NO_TARGET];
  const diagnostics = sortCrateDiagnostics([
    ...A.map(issues, classifyAuditIssue),
    ...deadCodeDiags,
  ]);
  return {
    ...p.base,
    verdict: pass ? "pass" : "rejected",
    workspaceTrimmed: p.workspaceTrimmed,
    memberPaths: scoped.success.memberPaths,
    fileCount: v.files.length,
    crateSourceHash: v.crateSourceHash,
    functions: fns,
    targetFunctions: targets,
    excludedFunctions: excluded(fns),
    issues,
    diagnostics,
  };
};

const stageAndValidate = (p: Plan, stageRoot: string) =>
  E.gen(function* () {
    const wrote = yield* stageEphemeralFiles({
      files: A.map([...p.staged, ...leanFiles], (f) => ({
        path: path.join(stageRoot, f.rel),
        data: f.text,
      })),
      concurrency: 8,
    });
    if (!wrote)
      return yield* CrateAuditError.make({
        code: "stage",
        message: "Audit staging write failed",
      });
    return validateStage(p, stageRoot);
  });

export const auditRustCrate = (
  req: CrateAuditRequest
): E.Effect<CrateAuditReport, CrateAuditError> =>
  E.gen(function* () {
    const planned = planAudit(req);
    if (Result.isFailure(planned))
      return yield* CrateAuditError.make(planned.failure);
    const plan = planned.success;
    if (plan._tag === "Report") return plan.report;
    return yield* E.acquireUseRelease(
      E.try({
        try: () =>
          fs.mkdtempSync(path.join(isolatedTempRoot(), "proofseam-audit-")),
        catch: () =>
          CrateAuditError.make({
            code: "stage",
            message: "Unable to create audit stage",
          }),
      }),
      (root) => stageAndValidate(plan, root),
      (root) => E.sync(() => fs.rmSync(root, { recursive: true, force: true }))
    );
  });
