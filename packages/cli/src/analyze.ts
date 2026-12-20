import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/contract";
import * as W from "@proofseam/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  AnalyzeFix,
  applyTextEdits,
  planSourceFixes,
  type TextEdit,
} from "./analyze-fixes.ts";
import * as B from "./boundary-gate.ts";

export { AnalyzeFix, applyTextEdits, planSourceFixes };

const DEFAULT_BASELINE = "proofseam-baseline.json";
const SKIP_DIRS = new Set([".git", ".lake", "node_modules", "dist"]);
const SKIP_RE = /(?:^|[\\/])(?:\.git|\.lake|node_modules|dist)(?:[\\/]|$)/u;
const SRC_RE = /\.(?:lean|[cm]?[jt]sx?)$/u;

export const AnalyzeMode = S.Literals([
  "check",
  "preview",
  "fix",
  "baseline-init",
  "baseline-update",
]);
export type AnalyzeMode = typeof AnalyzeMode.Type;

export const DiagnosticRemediation = S.Struct({
  code: S.String,
  category: S.Literals(["verifier", "boundary", "baseline"]),
  title: S.String,
  summary: S.String,
  before: S.String,
  after: S.String,
});
export type DiagnosticRemediation = typeof DiagnosticRemediation.Type;

export const AnalyzeFinding = S.Struct({
  code: C.ProofseamDiagnosticCode,
  severity: S.Literals(["error", "warning"]),
  file: S.String,
  line: S.optionalKey(S.Number),
  message: S.String,
  fixable: S.Boolean,
  remediation: DiagnosticRemediation,
});
export type AnalyzeFinding = typeof AnalyzeFinding.Type;

export const AnalyzeCodeGroup = S.Struct({
  code: C.ProofseamDiagnosticCode,
  count: S.Number,
  files: S.Array(S.String),
  remediation: DiagnosticRemediation,
});
export type AnalyzeCodeGroup = typeof AnalyzeCodeGroup.Type;

export const AnalyzeBaselineSummary = S.Struct({
  path: S.String,
  action: S.Literals(["none", "init", "update", "check"]),
  existed: S.Boolean,
  wrote: S.Boolean,
  entryCount: S.Number,
  resolved: S.Array(S.String),
  addedUnsealed: S.Array(S.String),
});
export type AnalyzeBaselineSummary = typeof AnalyzeBaselineSummary.Type;

export const AnalyzeReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("analyze"),
  mode: AnalyzeMode,
  ok: S.Boolean,
  preview: S.Boolean,
  fix: S.Boolean,
  dryRun: S.Boolean,
  scannedFiles: S.Number,
  findings: S.Array(AnalyzeFinding),
  groupedByCode: S.Array(AnalyzeCodeGroup),
  fixes: S.Array(AnalyzeFix),
  appliedFixes: S.Number,
  regressions: S.Array(AnalyzeFinding),
  baseline: AnalyzeBaselineSummary,
  message: S.String,
});
export type AnalyzeReport = typeof AnalyzeReport.Type;

export const AnalyzeErrorKind = S.Literals(["usage", "io", "config", "schema"]);
export type AnalyzeErrorKind = typeof AnalyzeErrorKind.Type;

export class AnalyzeCliError extends S.TaggedError<
  AnalyzeCliError,
  { readonly brand: unique symbol }
>()("AnalyzeCliError", {
  code: AnalyzeErrorKind,
  message: S.String,
}) {}

const fail = (code: AnalyzeErrorKind, message: string) =>
  AnalyzeCliError.make({ code, message });

export interface AnalyzeOptions {
  readonly cwd: string;
  readonly preview?: boolean | undefined;
  readonly fix?: boolean | undefined;
  readonly dryRun?: boolean | undefined;
  readonly baselineMode?: "init" | "update" | undefined;
}

export const remediationForCode = (code: string): DiagnosticRemediation => {
  const hit = B.explainCliDiagnostic(code);
  if (Option.isSome(hit)) {
    return {
      code: hit.value.code,
      category: hit.value.category,
      title: hit.value.title,
      summary: hit.value.summary,
      before: hit.value.before,
      after: hit.value.after,
    };
  }
  return {
    code,
    category: "verifier",
    title: code,
    summary: code,
    before: "",
    after: "",
  };
};

const enrichFinding = (
  f: C.DiagnosticFinding,
  fixLines: ReadonlySet<string>
): AnalyzeFinding => ({
  code: f.code,
  severity: f.severity,
  file: f.file,
  ...(f.line === undefined ? {} : { line: f.line }),
  message: f.message,
  fixable:
    f.line !== undefined &&
    fixLines.has(`${f.file}:${String(f.line)}:${f.code}`),
  remediation: remediationForCode(f.code),
});

const groupByCode = (
  findings: ReadonlyArray<AnalyzeFinding>
): ReadonlyArray<AnalyzeCodeGroup> => {
  const map = new Map<C.ProofseamDiagnosticCode, Array<string>>();
  const counts = new Map<C.ProofseamDiagnosticCode, number>();
  for (const f of findings) {
    counts.set(f.code, (counts.get(f.code) ?? 0) + 1);
    const list = map.get(f.code) ?? [];
    list.push(f.file);
    map.set(f.code, list);
  }
  const codes = A.sort([...map.keys()], Order.String);
  return A.map(codes, (code) => ({
    code,
    count: counts.get(code) ?? 0,
    files: A.sort(A.dedupe(map.get(code) ?? []), Order.String),
    remediation: remediationForCode(code),
  }));
};

const toPosix = (rel: string) =>
  path.sep === "\\" ? Str.replaceAll("\\", "/")(rel) : rel;

const collectSourceFiles = E.fnUntraced(function* (rootReal: string) {
  const rootPre = Str.endsWith(path.sep)(rootReal)
    ? rootReal
    : `${rootReal}${path.sep}`;
  const inRoot = (x: string) => x === rootReal || Str.startsWith(rootPre)(x);
  const files: Array<{ readonly rel: string; readonly isSymlink: boolean }> =
    [];
  const ancestors = new Set<string>([rootReal]);
  const seenFiles = new Map<string, number>();
  const recordFile = (rel: string, abs: string, isSymlink: boolean) => {
    const real = fs.realpathSync.native(abs);
    const existingIdx = seenFiles.get(real);
    if (existingIdx !== undefined) {
      const existing = files[existingIdx];
      if (!isSymlink && existing?.isSymlink === true) {
        files[existingIdx] = { rel: toPosix(rel), isSymlink: false };
      }
      return;
    }
    seenFiles.set(real, files.length);
    files.push({ rel: toPosix(rel), isSymlink });
  };
  const walk = (dir: string, rel: string, viaSymlink: boolean): void => {
    const entries = fs.readdirSync(dir, { withFileTypes: true });
    const sorted = A.sort(
      entries,
      Order.combine(
        Order.mapInput(Order.Number, (e: fs.Dirent) =>
          e.isSymbolicLink() ? 1 : 0
        ),
        Order.mapInput(Order.String, (e: fs.Dirent) => e.name)
      )
    );
    for (const ent of sorted) {
      const name = ent.name;
      const nextRel = rel === "" ? name : path.join(rel, name);
      if (ent.isDirectory()) {
        if (SKIP_DIRS.has(name)) continue;
        walk(path.join(dir, name), nextRel, viaSymlink);
        continue;
      }
      if (ent.isSymbolicLink()) {
        if (SKIP_DIRS.has(name)) continue;
        const full = path.join(dir, name);
        const st = fs.statSync(full, { throwIfNoEntry: false });
        if (st === undefined) {
          if (SRC_RE.test(name)) fs.statSync(full);
          continue;
        }
        if (st.isDirectory()) {
          const targetReal = fs.realpathSync.native(full);
          if (!inRoot(targetReal))
            throw new Error(
              `Symlinked directory escapes root: ${toPosix(nextRel)}`
            );
          if (ancestors.has(targetReal)) continue;
          ancestors.add(targetReal);
          walk(full, nextRel, true);
          ancestors.delete(targetReal);
          continue;
        }
        if (st.isFile() && SRC_RE.test(name) && !SKIP_RE.test(nextRel))
          recordFile(nextRel, full, true);
        continue;
      }
      if (ent.isFile() && SRC_RE.test(name) && !SKIP_RE.test(nextRel))
        recordFile(nextRel, path.join(dir, name), viaSymlink);
    }
  };
  yield* E.try({
    try: () => walk(rootReal, "", false),
    catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
  });
  return A.sort(
    files,
    Order.mapInput(Order.String, (x: { readonly rel: string }) => x.rel)
  );
});

const writeAtomic = (
  file: string,
  data: string,
  options?: { readonly preserveMode?: boolean }
) => {
  const tmp = `${file}.tmp.${randomBytes(6).toString("hex")}`;
  return E.gen(function* () {
    const mode =
      options?.preserveMode === true
        ? yield* E.try({
            try: () => fs.statSync(file).mode & 0o7777,
            catch: (e) =>
              fail("io", e instanceof Error ? e.message : String(e)),
          })
        : 0o600;
    yield* E.acquireUseRelease(
      E.try({
        try: () => fs.openSync(tmp, "wx", 0o600),
        catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
      }),
      (fd) =>
        E.try({
          try: () => {
            fs.writeSync(fd, data, 0, "utf8");
            if (options?.preserveMode === true) fs.fchmodSync(fd, mode);
          },
          catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
        }),
      (fd) =>
        E.sync(() => {
          fs.closeSync(fd);
        })
    ).pipe(
      E.andThen(
        E.try({
          try: () => fs.renameSync(tmp, file),
          catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
        })
      ),
      E.onError(() =>
        E.sync(() => {
          fs.rmSync(tmp, { force: true });
        })
      )
    );
  });
};

const encBaseline = S.encodeEffect(S.fromJsonString(C.BaselineManifest));
const decBaseline = S.decodeUnknownEffect(S.fromJsonString(C.BaselineManifest));
const encReport = S.encodeEffect(S.fromJsonString(AnalyzeReport));

export const renderAnalyzeReport = (r: AnalyzeReport): string => {
  const lines: Array<string> = [r.message];
  if (r.fixes.length > 0) {
    const verb = r.fix && !r.dryRun ? "Applied" : "Planned";
    lines.push(`${verb} ${String(r.fixes.length)} mechanical fix(es):`);
    for (const fx of r.fixes) {
      lines.push(
        `  ${fx.file}:${String(fx.line)} [${fx.code}] ${fx.before} -> ${fx.after}`
      );
    }
  }
  if (r.groupedByCode.length > 0) {
    lines.push("Findings by code:");
    for (const g of r.groupedByCode) {
      lines.push(`  ${g.code} (${String(g.count)}): ${A.join(g.files, ", ")}`);
    }
  }
  return A.join(lines, "\n");
};

const formatFindingsSummary = (findings: ReadonlyArray<AnalyzeFinding>) =>
  findings.length === 0
    ? "No seam diagnostics found."
    : A.join(
        A.map(
          findings,
          (f) => `${f.code} ${f.file}:${String(f.line ?? 0)}: ${f.message}`
        ),
        "\n"
      );

export const resolveAnalyzeCliMode = (opts: AnalyzeOptions) =>
  E.gen(function* () {
    const preview = opts.preview === true;
    const fix = opts.fix === true;
    const dryRun = opts.dryRun === true;
    if (dryRun && !fix) return yield* fail("usage", "--dry-run requires --fix");
    if (fix && opts.baselineMode !== undefined)
      return yield* fail(
        "usage",
        "Mutually exclusive: --fix cannot be combined with --baseline init|update"
      );
    const operation = yield* W.resolveAnalyzeOperation({
      preview,
      baselineMode: opts.baselineMode,
    }).pipe(E.mapError((e) => fail("usage", e.message)));
    let mode: AnalyzeMode = "check";
    if (operation === "init") mode = "baseline-init";
    else if (operation === "update") mode = "baseline-update";
    else if (preview) mode = "preview";
    else if (fix) mode = "fix";
    return { operation, mode, preview, fix, dryRun };
  });

export const runAnalyzeReport = E.fn("Proofseam.runAnalyzeReport")(function* (
  opts: AnalyzeOptions
): E.fn.Return<
  { readonly report: AnalyzeReport; readonly exitCode: number },
  AnalyzeCliError
> {
  const { operation, mode, preview, fix, dryRun } =
    yield* resolveAnalyzeCliMode(opts);
  const rawCwd = path.resolve(opts.cwd);
  const st = yield* E.try({
    try: () => fs.statSync(rawCwd, { throwIfNoEntry: false }),
    catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
  });
  if (st?.isDirectory() !== true)
    return yield* fail("io", `Not a directory: ${rawCwd}`);
  const rootReal = yield* E.try({
    try: () => fs.realpathSync.native(rawCwd),
    catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
  });
  const baselinePath = path.resolve(rootReal, DEFAULT_BASELINE);
  const files = yield* collectSourceFiles(rootReal);

  const fileContents = new Map<string, string>();
  const fileSymlink = new Map<string, boolean>();
  yield* E.forEach(
    files,
    (entry) =>
      E.try({
        try: () => fs.readFileSync(path.resolve(rootReal, entry.rel), "utf8"),
        catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
      }).pipe(
        E.tap((content) =>
          E.sync(() => {
            fileContents.set(entry.rel, content);
            fileSymlink.set(entry.rel, entry.isSymlink);
          })
        )
      ),
    { concurrency: 1 }
  );

  const availableEdits = A.flatMap(files, (entry) =>
    fileSymlink.get(entry.rel) === true
      ? []
      : planSourceFixes({
          filename: entry.rel,
          source: fileContents.get(entry.rel) ?? "",
        })
  );

  const plannedEdits = fix ? availableEdits : [];

  const plannedFixes = A.map(plannedEdits, (e) => e.fix);
  let appliedFixes = 0;

  if (fix && !dryRun && plannedEdits.length > 0) {
    const byFile = new Map<string, Array<TextEdit>>();
    for (const edit of plannedEdits) {
      const list = byFile.get(edit.fix.file) ?? [];
      list.push(edit);
      byFile.set(edit.fix.file, list);
    }
    const checkedWrites = yield* E.forEach(
      [...byFile.entries()],
      ([rel, edits]) => {
        const current = fileContents.get(rel) ?? "";
        const next = applyTextEdits({
          filename: rel,
          source: current,
          edits,
        });
        if (Result.isFailure(next)) return E.fail(fail("config", next.failure));
        if (next.success === current) return E.succeed(null);
        return E.succeed({ rel, next: next.success, count: edits.length });
      },
      { concurrency: 1 }
    );
    const pendingWrites = A.filter(
      checkedWrites,
      (
        w
      ): w is {
        readonly rel: string;
        readonly next: string;
        readonly count: number;
      } => w !== null
    );
    yield* E.forEach(
      pendingWrites,
      (w) =>
        writeAtomic(path.resolve(rootReal, w.rel), w.next, {
          preserveMode: true,
        }).pipe(
          E.tap(() =>
            E.sync(() => {
              fileContents.set(w.rel, w.next);
              appliedFixes += w.count;
            })
          )
        ),
      { concurrency: 1 }
    );
  }

  const remainingEdits =
    fix && !dryRun
      ? A.flatMap(files, (entry) =>
          fileSymlink.get(entry.rel) === true
            ? []
            : planSourceFixes({
                filename: entry.rel,
                source: fileContents.get(entry.rel) ?? "",
              })
        )
      : availableEdits;
  const fixLines = new Set(
    A.map(
      remainingEdits,
      (e) => `${e.fix.file}:${String(e.fix.line)}:${e.fix.code}`
    )
  );

  const rawFindings = A.flatMap(files, (entry) =>
    W.collectDiagnostics({
      source: fileContents.get(entry.rel) ?? "",
      filename: entry.rel,
    })
  );
  const findings = A.map(rawFindings, (f) => enrichFinding(f, fixLines));
  const groupedByCode = groupByCode(findings);
  const hasBaseline = fs.existsSync(baselinePath);

  if (operation === "init") {
    if (hasBaseline) {
      const report: AnalyzeReport = {
        tool: "proofseam",
        command: "analyze",
        mode,
        ok: false,
        preview,
        fix,
        dryRun,
        scannedFiles: files.length,
        findings,
        groupedByCode,
        fixes: plannedFixes,
        appliedFixes,
        regressions: [],
        baseline: {
          path: DEFAULT_BASELINE,
          action: "init",
          existed: true,
          wrote: false,
          entryCount: 0,
          resolved: [],
          addedUnsealed: [],
        },
        message: `Baseline exists: ${baselinePath}`,
      };
      return { report, exitCode: 2 };
    }
    const manifest = yield* E.fromResult(
      C.makeBaselineManifest(
        A.map(rawFindings, (f) => ({ file: f.file, codes: [f.code] as const }))
      )
    ).pipe(E.mapError((e) => fail("schema", String(e))));
    const encoded = yield* encBaseline(manifest).pipe(
      E.mapError((e) => fail("schema", String(e)))
    );
    yield* writeAtomic(baselinePath, `${encoded}\n`);
    const report: AnalyzeReport = {
      tool: "proofseam",
      command: "analyze",
      mode,
      ok: true,
      preview,
      fix,
      dryRun,
      scannedFiles: files.length,
      findings,
      groupedByCode,
      fixes: plannedFixes,
      appliedFixes,
      regressions: [],
      baseline: {
        path: DEFAULT_BASELINE,
        action: "init",
        existed: false,
        wrote: true,
        entryCount: manifest.entries.length,
        resolved: [],
        addedUnsealed: [],
      },
      message: `Wrote ${baselinePath} (${String(manifest.entries.length)}).`,
    };
    return { report, exitCode: 0 };
  }

  if (operation === "update" || (operation === "check" && hasBaseline)) {
    if (!hasBaseline) {
      const report: AnalyzeReport = {
        tool: "proofseam",
        command: "analyze",
        mode,
        ok: false,
        preview,
        fix,
        dryRun,
        scannedFiles: files.length,
        findings,
        groupedByCode,
        fixes: plannedFixes,
        appliedFixes,
        regressions: [],
        baseline: {
          path: DEFAULT_BASELINE,
          action: operation === "update" ? "update" : "check",
          existed: false,
          wrote: false,
          entryCount: 0,
          resolved: [],
          addedUnsealed: [],
        },
        message: `Baseline not found: ${baselinePath}`,
      };
      return { report, exitCode: 2 };
    }
    const baselineRaw = yield* E.try({
      try: () => fs.readFileSync(baselinePath, "utf8"),
      catch: (e) => fail("io", e instanceof Error ? e.message : String(e)),
    });
    const baseline = yield* decBaseline(baselineRaw).pipe(
      E.mapError((e) => fail("schema", `Invalid baseline: ${String(e)}`))
    );
    const ratcheted = C.ratchetBaseline({ baseline, findings: rawFindings });
    const nextManifest = yield* E.fromResult(ratcheted.next).pipe(
      E.mapError((e) => fail("schema", String(e)))
    );
    const regressions = A.map(ratcheted.regressions, (f) =>
      enrichFinding(f, fixLines)
    );
    const shouldWrite = operation === "update" && ratcheted.ok;
    if (shouldWrite) {
      const encoded = yield* encBaseline(nextManifest).pipe(
        E.mapError((e) => fail("schema", String(e)))
      );
      yield* writeAtomic(baselinePath, `${encoded}\n`);
    }
    const ok = ratcheted.ok;
    const message = ok
      ? `Ratcheted: ${String(ratcheted.resolved.length)} resolved, ${String(nextManifest.entries.length)} remaining.`
      : formatFindingsSummary(regressions);
    const report: AnalyzeReport = {
      tool: "proofseam",
      command: "analyze",
      mode,
      ok,
      preview,
      fix,
      dryRun,
      scannedFiles: files.length,
      findings,
      groupedByCode,
      fixes: plannedFixes,
      appliedFixes,
      regressions,
      baseline: {
        path: DEFAULT_BASELINE,
        action: operation === "update" ? "update" : "check",
        existed: true,
        wrote: shouldWrite,
        entryCount: nextManifest.entries.length,
        resolved: ratcheted.resolved,
        addedUnsealed: ratcheted.addedUnsealed,
      },
      message,
    };
    return { report, exitCode: ok ? 0 : 2 };
  }

  const ok = preview || findings.length === 0;
  const report: AnalyzeReport = {
    tool: "proofseam",
    command: "analyze",
    mode,
    ok,
    preview,
    fix,
    dryRun,
    scannedFiles: files.length,
    findings,
    groupedByCode,
    fixes: plannedFixes,
    appliedFixes,
    regressions: [],
    baseline: {
      path: DEFAULT_BASELINE,
      action: "none",
      existed: hasBaseline,
      wrote: false,
      entryCount: 0,
      resolved: [],
      addedUnsealed: [],
    },
    message: formatFindingsSummary(findings),
  };
  return { report, exitCode: ok ? 0 : 2 };
});

export const encodeAnalyzeReport = (report: AnalyzeReport) =>
  encReport(report).pipe(E.mapError((e) => fail("schema", String(e))));
