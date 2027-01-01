import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Ord from "effect/Order";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { analyzeExec } from "./analyze-exec.ts";
import {
  AnalyzeFix,
  applyTextEdits,
  mayHaveFixCandidate,
  planSourceFixes,
  type TextEdit,
} from "./analyze-fixes.ts";
import type {
  AnalyzeBaselineSummary,
  AnalyzeCliError,
  AnalyzeFinding,
  AnalyzeMode,
  AnalyzeOptions,
  AnalyzeReport,
} from "./analyze-schema.ts";
import { analyzeHelpers, BASE, JS_RE } from "./analyze-schema.ts";
import { isDir, readUtf8Strict, requireUnlinkedPath } from "./cli-shared.ts";
import { readConfig } from "./config.ts";
import {
  describeConfig,
  inspectStrictZeroEnvironment,
  type StrictSnapshot,
} from "./strict-zero.ts";

export { AnalyzeFix, applyTextEdits, planSourceFixes };
export {
  AnalyzeBaselineSummary,
  AnalyzeCliError,
  AnalyzeCodeGroup,
  AnalyzeErrorKind,
  AnalyzeFinding,
  AnalyzeMode,
  AnalyzeReport,
  DiagnosticRemediation,
  encodeAnalyzeReport,
  remediationForCode,
} from "./analyze-schema.ts";
export type { AnalyzeOptions } from "./analyze-schema.ts";
export const AnalyzeLang = W.AnalyzeLang;
export type AnalyzeLang = W.AnalyzeLang;

const {
  baseSum,
  decBase,
  decodeMathPaths,
  enrich,
  fail,
  fmtSum,
  fxKey,
  groupByCode,
  io,
  saveBase,
  schemaFail,
  shouldSkipRelForLang,
  toPosix,
  writeAtomic,
} = analyzeHelpers;
const { buildStrictPreRefusal, finishStrictZeroPass, runWriteFixPass } =
  analyzeExec;

const ANALYZE_OPEN_FLAGS =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

export const readAnalyzeSourceNoFollow = (file: string): string => {
  const absolute = path.resolve(file);
  requireUnlinkedPath({
    targetPath: path.dirname(absolute),
    kind: "directory",
  });
  const fd = fs.openSync(absolute, ANALYZE_OPEN_FLAGS);
  try {
    if (!fs.fstatSync(fd).isFile())
      throw new Error(`Not a regular file: ${file}`);
    return readUtf8Strict(fd);
  } finally {
    fs.closeSync(fd);
  }
};

const resolveScope = E.fnUntraced(function* (
  root: string,
  opts: AnalyzeOptions,
  snapshot: StrictSnapshot | undefined
) {
  const flags = yield* W.decodeSourceScope(opts).pipe(
    E.mapError((e) => fail("usage", e.message))
  );
  const flagMathPaths = yield* decodeMathPaths(opts.mathPaths);
  const loaded =
    snapshot !== undefined
      ? snapshot.loaded
      : yield* readConfig(root, opts.config).pipe(
          E.mapError((e) => fail(e.code === "io" ? "io" : "config", e.message))
        );
  const { include, exclude, mathPaths, governedConfigModules, liveStateCalls } =
    loaded?.config.witness ?? {};
  return {
    scope: {
      ...(include === undefined ? {} : { include }),
      ...(exclude === undefined ? {} : { exclude }),
      ...flags,
    },
    math: {
      mathPaths: flagMathPaths ?? mathPaths,
      governedConfigModules,
      liveStateCalls,
    },
  };
});

const collectFiles = E.fnUntraced(function* (
  root: string,
  scope: C.SourceScope,
  mathPaths: ReadonlyArray<string> | undefined,
  lang: W.AnalyzeLang
) {
  const SRC_RE = W.sourceReForLang(lang);
  const skipDirs = W.skipDirsForLang(lang);
  const pre = T.endsWith(path.sep)(root) ? root : `${root}${path.sep}`;
  const escapes = (real: string) => real !== root && !T.startsWith(pre)(real);
  const files: Array<{ readonly rel: string; readonly sym: boolean }> = [];
  const mathFiles: Array<{ readonly rel: string; readonly real: string }> = [];
  const anc = new Set([root]);
  const seen = new Map<string, number>();
  const candidates: Array<string> = [];
  const matchesAnyMath = (rel: string) =>
    mathPaths !== undefined &&
    C.isMathPathMatch({ mathPaths, file: toPosix(rel) });
  const isCandidate = (name: string, next: string) =>
    SRC_RE.test(name) || matchesAnyMath(next);
  const add = (rel: string, abs: string, sym: boolean) => {
    if (escapes(fs.realpathSync.native(abs)))
      throw new Error(`Symlinked file escapes root: ${toPosix(rel)}`);
    candidates.push(toPosix(rel));
    if (!C.isInSourceScope({ scope, file: toPosix(rel) })) return;
    const real = fs.realpathSync.native(abs);
    const i = seen.get(real);
    if (matchesAnyMath(rel)) mathFiles.push({ rel: toPosix(rel), real });
    if (i !== undefined) {
      if (!sym && files[i]?.sym === true)
        files[i] = { rel: toPosix(rel), sym: false };
      return;
    }
    seen.set(real, files.length);
    files.push({ rel: toPosix(rel), sym });
  };
  const walk = (dir: string, rel: string, viaSym: boolean): void => {
    const ents = A.sort(
      fs.readdirSync(dir, { withFileTypes: true }),
      Ord.combine(
        Ord.mapInput(Ord.Number, (e: fs.Dirent) =>
          e.isSymbolicLink() ? 1 : 0
        ),
        Ord.mapInput(Ord.String, (e: fs.Dirent) => e.name)
      )
    );
    for (const ent of ents) {
      if (skipDirs.has(ent.name)) continue;
      const next = rel === "" ? ent.name : path.join(rel, ent.name);
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) walk(full, next, viaSym);
      else if (ent.isSymbolicLink()) {
        const st = fs.statSync(full, { throwIfNoEntry: false });
        if (
          st === undefined &&
          isCandidate(ent.name, next) &&
          !shouldSkipRelForLang(lang, next)
        )
          fs.statSync(full);
        else if (st?.isDirectory()) {
          const tgt = fs.realpathSync.native(full);
          if (escapes(tgt))
            throw new Error(
              `Symlinked directory escapes root: ${toPosix(next)}`
            );
          if (anc.has(tgt)) {
            const directory = toPosix(next);
            if (
              A.some(mathPaths ?? [], (glob) =>
                C.sourceGlobReaches({ glob, directory })
              )
            )
              throw new Error(
                `Symlink cycle inside a math path: ${toPosix(next)}`
              );
            continue;
          }
          anc.add(tgt);
          walk(full, next, true);
          anc.delete(tgt);
        } else if (
          st?.isFile() &&
          isCandidate(ent.name, next) &&
          !shouldSkipRelForLang(lang, next)
        )
          add(next, full, true);
        else if (st?.isFile() && shouldSkipRelForLang(lang, next)) continue;
        else if (st !== undefined && escapes(fs.realpathSync.native(full)))
          throw new Error(`Symlinked file escapes root: ${toPosix(next)}`);
      } else if (
        ent.isFile() &&
        isCandidate(ent.name, next) &&
        !shouldSkipRelForLang(lang, next)
      )
        add(next, full, viaSym);
    }
  };
  yield* io(() => walk(root, "", false));
  const refusal = C.sourceScopeRefusal({ scope, files: candidates });
  if (refusal !== undefined) return yield* fail("usage", refusal);
  if (mathPaths !== undefined) {
    const scopedRels = A.map(mathFiles, (f) => f.rel);
    const idleMath = C.idleMathPaths({ mathPaths, files: scopedRels });
    if (idleMath.length > 0)
      return yield* fail(
        "usage",
        `Math path glob matches no file in scope: ${A.join(idleMath, ", ")}`
      );
  }
  const byRel = Ord.mapInput(
    Ord.String,
    (x: { readonly rel: string }) => x.rel
  );
  const retained = new Set(A.map(files, (f) => f.rel));
  return {
    files: A.sort(files, byRel),
    mathAliases: A.sort(
      A.filter(mathFiles, (f) => !retained.has(f.rel)),
      byRel
    ),
  };
});

export const renderAnalyzeReport = (r: AnalyzeReport) => {
  const lines = [r.message];
  if (r.configDigest !== undefined)
    lines.push(
      describeConfig({
        configDigest: r.configDigest,
        configMode: r.configMode ?? null,
      })
    );
  lines.push(...C.describeSourceScan(r));
  if (r.fixes.length > 0) {
    lines.push(
      `${r.fix && !r.dryRun ? "Applied" : "Planned"} ${r.fixes.length} mechanical fix(es):`
    );
    for (const f of r.fixes)
      lines.push(`  ${f.file}:${f.line} [${f.code}] ${f.before} -> ${f.after}`);
  }
  if (r.groupedByCode.length > 0) {
    lines.push("Findings by code:");
    for (const g of r.groupedByCode)
      lines.push(`  ${g.code} (${g.count}): ${A.join(g.files, ", ")}`);
  }
  return A.join(lines, "\n");
};

export const resolveAnalyzeCliMode = (opts: AnalyzeOptions) =>
  E.gen(function* () {
    const preview = opts.preview === true;
    const fix = opts.fix === true;
    const dryRun = opts.dryRun === true;
    if (opts.strictZero === true) {
      if (opts.mathPaths !== undefined)
        return yield* fail(
          "usage",
          "--strict-zero cannot be combined with --math-path"
        );
      if (preview)
        return yield* fail(
          "usage",
          "--strict-zero cannot be combined with --preview"
        );
      if (fix)
        return yield* fail(
          "usage",
          "--strict-zero cannot be combined with --fix"
        );
      if (dryRun)
        return yield* fail(
          "usage",
          "--strict-zero cannot be combined with --dry-run"
        );
      if (opts.baselineMode !== undefined)
        return yield* fail(
          "usage",
          "--strict-zero cannot be combined with --baseline"
        );
      if (opts.include !== undefined && opts.include.length > 0)
        return yield* fail(
          "usage",
          "--strict-zero cannot be combined with --include"
        );
      if (opts.exclude !== undefined && opts.exclude.length > 0)
        return yield* fail(
          "usage",
          "--strict-zero cannot be combined with --exclude"
        );
    }
    if (dryRun && !fix) return yield* fail("usage", "--dry-run requires --fix");
    if (fix && opts.baselineMode !== undefined)
      return yield* fail(
        "usage",
        "Mutually exclusive: --fix cannot be combined with --baseline init|update"
      );
    const op = yield* W.resolveAnalyzeOperation({
      preview,
      baselineMode: opts.baselineMode,
    }).pipe(E.mapError((e) => fail("usage", e.message)));
    let mode: AnalyzeMode = "check";
    if (op === "init") mode = "baseline-init";
    else if (op === "update") mode = "baseline-update";
    else if (preview) mode = "preview";
    else if (fix) mode = "fix";
    return { operation: op, mode, preview, fix, dryRun };
  });

const runAnalysis = E.fn("Proofseam.runAnalyzeReport")(function* (
  opts: AnalyzeOptions,
  snapshot?: StrictSnapshot
): E.fn.Return<
  { readonly report: AnalyzeReport; readonly exitCode: number },
  AnalyzeCliError
> {
  if (opts.lang !== undefined && !S.is(W.AnalyzeLang)(opts.lang))
    return yield* fail(
      "usage",
      `Invalid --lang: ${String(opts.lang)} (expected ts, rust, or auto)`
    );
  if (
    opts.strictZero === true &&
    opts.lang !== undefined &&
    opts.lang !== "auto"
  )
    return yield* fail("usage", "--strict-zero requires --lang auto");
  const lang: W.AnalyzeLang =
    opts.lang ?? (opts.strictZero === true ? "auto" : "ts");
  const { operation, mode, preview, fix, dryRun } =
    yield* resolveAnalyzeCliMode(opts);
  const rawCwd = path.resolve(opts.cwd);
  if (!isDir(rawCwd)) return yield* fail("io", `Not a directory: ${rawCwd}`);
  const root = yield* io(() =>
    requireUnlinkedPath({ targetPath: rawCwd, kind: "directory" })
  );
  const basePath = path.resolve(root, BASE);
  const strictZero = opts.strictZero === true;
  const pre = strictZero
    ? (snapshot ??
      (yield* inspectStrictZeroEnvironment(
        root,
        opts.config,
        rawCwd,
        "analyze"
      ).pipe(
        E.mapError((e) => fail(e.code === "io" ? "io" : "config", e.message))
      )))
    : undefined;
  if (pre !== undefined && pre.refusals.length > 0)
    return buildStrictPreRefusal({ pre, mode, lang, preview, fix, dryRun });
  const { scope, math } = yield* resolveScope(root, opts, pre);
  const { files, mathAliases } = yield* collectFiles(
    root,
    scope,
    math.mathPaths,
    lang
  );
  if (
    W.needsRustAnalyzer({
      mathPaths: math.mathPaths,
      files: A.map([...files, ...mathAliases], (f) => f.rel),
    })
  )
    yield* E.promise(() => W.prepareRustAnalyzer());
  const src = new Map<string, string>();
  yield* io(() => {
    for (const f of files) {
      const target = f.sym
        ? fs.realpathSync.native(path.resolve(root, f.rel))
        : path.resolve(root, f.rel);
      src.set(f.rel, readAnalyzeSourceNoFollow(target));
    }
  });
  const collectFile = (
    file: { readonly rel: string },
    source: string,
    parsedAst: ReturnType<typeof W.parseJsSync> | undefined
  ) =>
    W.collectDiagnostics({
      source,
      filename: file.rel,
      parsed: parsedAst,
      lang,
      ...math,
    });
  const readAliased = () =>
    io(() =>
      A.map(mathAliases, (f) => ({
        filename: f.rel,
        source: readAnalyzeSourceNoFollow(f.real),
      }))
    );
  const canWrite = fix && !dryRun;
  let planned: ReadonlyArray<TextEdit> = [];
  let applied = 0;
  let fxLines: Set<string>;
  let fileRaw: Array<C.DiagnosticFinding>;
  let aliased: ReadonlyArray<{
    readonly filename: string;
    readonly source: string;
  }>;
  if (!canWrite) {
    aliased = yield* readAliased();
    const avail: Array<TextEdit> = [];
    fxLines = new Set<string>();
    fileRaw = [];
    for (const f of files) {
      const source = src.get(f.rel) ?? "";
      src.delete(f.rel);
      const parsed =
        !f.sym && JS_RE.test(f.rel) && mayHaveFixCandidate(source)
          ? W.parseJsSync({ filename: f.rel, source })
          : undefined;
      if (!f.sym) {
        for (const e of planSourceFixes({
          filename: f.rel,
          source,
          parsed,
        })) {
          avail.push(e);
          fxLines.add(fxKey(e.fix.file, e.fix.line, e.fix.code));
        }
      }
      for (const finding of collectFile(f, source, parsed))
        fileRaw.push(finding);
    }
    planned = fix ? avail : [];
  } else {
    const writeEdits = (
      writes: ReadonlyArray<{
        readonly rel: string;
        readonly next: string;
        readonly n: number;
      }>,
      parsedCache: Map<string, ReturnType<typeof W.parseJsSync>>
    ) =>
      E.forEach(
        writes,
        (w) =>
          writeAtomic(path.resolve(root, w.rel), w.next, true).pipe(
            E.tap(() =>
              E.sync(() => {
                src.set(w.rel, w.next);
                parsedCache.delete(w.rel);
                applied += w.n;
              })
            )
          ),
        { concurrency: 1 }
      );
    const pass = yield* runWriteFixPass({
      files,
      src,
      collectFile,
      readAliased,
      writeEdits,
    });
    planned = pass.planned;
    fxLines = pass.fxLines;
    aliased = pass.aliased;
    fileRaw = pass.fileRaw;
  }
  const raw = [
    ...fileRaw,
    ...A.flatMap(aliased, (f) =>
      W.collectFormulaDiagnostics({ ...f, ...math })
    ),
  ];
  const findings = A.map(raw, (f) => enrich(f, fxLines));
  const hasBase = yield* io(
    () => fs.lstatSync(basePath, { throwIfNoEntry: false }) !== undefined
  );
  const done = (
    ok: boolean,
    baseline: AnalyzeBaselineSummary,
    message: string,
    regressions: ReadonlyArray<AnalyzeFinding> = []
  ) => ({
    report: {
      ...pre?.identity,
      tool: "proofseam" as const,
      command: "analyze" as const,
      mode,
      ...(opts.lang === undefined && !strictZero ? {} : { lang }),
      preview,
      fix,
      dryRun,
      scannedFiles: files.length,
      ...(C.formatSourceScope(scope) === "" ? {} : { scope }),
      findings,
      groupedByCode: groupByCode(findings),
      fixes: A.map(planned, (e) => e.fix),
      appliedFixes: applied,
      ok,
      regressions,
      baseline,
      message,
    } satisfies AnalyzeReport,
    exitCode: ok ? 0 : 2,
  });
  const refusals = A.filter(findings, (f) => !C.isBaselinable(f));
  if (operation === "init") {
    if (refusals.length > 0)
      return done(
        false,
        baseSum("init", hasBase, false, 0),
        fmtSum(findings),
        refusals
      );
    if (hasBase)
      return done(
        false,
        baseSum("init", true, false, 0),
        `Baseline exists: ${basePath}`
      );
    const m = yield* E.fromResult(
      C.makeBaselineManifest(
        A.map(raw, (f) => ({ file: f.file, codes: [f.code] as const }))
      )
    ).pipe(E.mapError(schemaFail));
    yield* saveBase(basePath, m);
    return done(
      true,
      baseSum("init", false, true, m.entries.length),
      `Wrote ${basePath} (${m.entries.length}).`
    );
  }
  if (strictZero)
    return yield* finishStrictZeroPass({
      root,
      basePath,
      hasBase,
      findings,
      refusals,
      done,
    });
  if (operation === "update" || (operation === "check" && hasBase)) {
    const act = operation === "update" ? "update" : "check";
    if (!hasBase)
      return done(
        false,
        baseSum(act, false, false, 0),
        refusals.length > 0
          ? `Baseline not found: ${basePath}\n${fmtSum(findings)}`
          : `Baseline not found: ${basePath}`,
        refusals
      );
    const rawBase = yield* io(() => readUtf8Strict(basePath));
    const b = yield* decBase(rawBase).pipe(
      E.mapError((e) => fail("schema", `Invalid baseline: ${String(e)}`))
    );
    const langRe = W.sourceReForLang(lang);
    const foundFiles = new Set(
      A.map(raw, (f) => C.toSourcePath({ path: f.file, separator: path.sep }))
    );
    const inLang = (file: string) =>
      (langRe.test(file) && !shouldSkipRelForLang(lang, file)) ||
      (math.mathPaths !== undefined &&
        C.isMathPathMatch({ mathPaths: math.mathPaths, file })) ||
      foundFiles.has(file);
    const scopedEntries = A.filter(b.entries, (e) =>
      inLang(C.toSourcePath({ path: e.file, separator: path.sep }))
    );
    const preservedEntries = A.filter(
      b.entries,
      (e) => !inLang(C.toSourcePath({ path: e.file, separator: path.sep }))
    );
    const scopedBase = yield* E.fromResult(
      C.makeBaselineManifest(scopedEntries)
    ).pipe(E.mapError(schemaFail));
    const rat = C.ratchetBaseline({
      baseline: scopedBase,
      findings: raw,
      scope,
      separator: path.sep,
    });
    const ratNext = yield* E.fromResult(rat.next).pipe(E.mapError(schemaFail));
    const next = yield* E.fromResult(
      C.makeBaselineManifest([...ratNext.entries, ...preservedEntries])
    ).pipe(E.mapError(schemaFail));
    const regs = A.map(rat.regressions, (f) => enrich(f, fxLines));
    const wrote = operation === "update" && rat.ok;
    if (wrote) yield* saveBase(basePath, next);
    const msg = rat.ok
      ? `Ratcheted: ${rat.resolved.length} resolved, ${next.entries.length} remaining.`
      : fmtSum(refusals.length > 0 ? findings : regs);
    return done(
      rat.ok,
      baseSum(
        act,
        true,
        wrote,
        next.entries.length,
        rat.resolved,
        rat.addedUnsealed
      ),
      msg,
      regs
    );
  }
  return done(
    findings.length === 0 || (preview && refusals.length === 0),
    baseSum("none", hasBase, false, 0),
    fmtSum(findings),
    refusals
  );
});

export const runAnalyzeReport = (opts: AnalyzeOptions) => runAnalysis(opts);
export const runConfiguredMath = ({
  cwd,
  snapshot,
}: {
  cwd: string;
  snapshot: StrictSnapshot;
}) => runAnalysis({ cwd, strictZero: true }, snapshot);
