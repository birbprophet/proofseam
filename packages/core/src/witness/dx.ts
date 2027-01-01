import * as fs from "node:fs";
import * as p from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict, unlinkedPath } from "../strict-utf8.ts";
import { leanAdmitTacticLines } from "./admit-scan.ts";
import {
  type JsNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
  walkAst,
} from "./ast-walker.ts";
import { dxAnalyzeFsOps } from "./dx-analyze-fs.ts";
import {
  type AnalysisReport,
  type DiagnosticInput,
  dxAnalyzeOps,
  resolveAnalyzeOperation,
  type RunAnalyzeInput,
} from "./dx-analyze-support.ts";
import {
  dxLeanOps,
  type LeanInterpFrame,
  type LeanScanResult,
  type LeanToken,
  scanLeanTokens,
} from "./dx-lean.ts";
import type { JsParseResult } from "./js-parse.ts";
import {
  hasNondeterminismPotential,
  nondeterminismOffsets,
} from "./nondeterminism.ts";
import {
  analyzeObligations,
  type ObligationFindingKind,
} from "./obligation-tautology.ts";
import { collectRustStdDiagnostics } from "./rust-std-analyze.ts";

export {
  AnalysisReport,
  AnalyzeError,
  type AnalyzeOperation,
  resolveAnalyzeOperation,
  type RunAnalyzeInput,
} from "./dx-analyze-support.ts";
export {
  computeDagWaves,
  type DagNode,
  formatImportCycle,
  scheduleDag,
} from "./dx-dag.ts";
export {
  invalidSpecRoot,
  isCompilerAuxName,
  isImportOnlyLean,
  isVisibilityMovePair,
  type LeanScanResult,
  type LeanToken,
  matchesSpecRoot,
  moduleDeclaresSpecRoot,
  scanLeanTokens,
} from "./dx-lean.ts";

const JS_RE = /\.[cm]?[jt]sx?$/;

const INTERPOLATORS = new Set([
  "s",
  "m",
  "f",
  "v",
  "println",
  "reportIssue",
  "reportDbgIssue",
  "reportEMatchIssue",
]);
const traced = new Set(["trace", "trace_goal", "Macro.trace"]);
const messages = new Map([
  ["throwErrorAt", 1],
  ["throwNamedError", 1],
  ["throwNamedErrorAt", 2],
  ["logNamedError", 1],
  ["logNamedErrorAt", 2],
  ["logNamedWarning", 1],
  ["logNamedWarningAt", 2],
]);

const messageArgument = (
  tokens: ReadonlyArray<LeanToken>,
  depth: number,
  atLineStart: boolean
) => {
  if (atLineStart) return false;
  let args = 0;
  for (let i = tokens.length - 1; i >= 0; i -= 1) {
    const t = tokens[i];
    if (!t || t.depth < depth) break;
    if (t.depth > depth) continue;
    const need = messages.get(t.text);
    if (need !== undefined) return args === need;
    if (
      t.lineStart ||
      t.kind === "str" ||
      t.text === ";" ||
      t.text === "=" ||
      t.text === "," ||
      args >= 2
    )
      break;
    args += 1;
  }
  return false;
};

const scanLeanInterp = (src: string): LeanScanResult => {
  const frames: Array<LeanInterpFrame> = [];
  let literal = false;
  const cur = dxLeanOps.makeCursor();
  const n = src.length;
  const push = (
    text: string,
    kind: LeanToken["kind"],
    startLine: number,
    startCol: number,
    tokOffset: number
  ) => dxLeanOps.pushToken(cur, text, kind, startLine, startCol, tokOffset);
  while (cur.i < n) {
    const frame = frames.at(-1);
    if (frame && literal) {
      const from = cur.i;
      let i = cur.i;
      while (i < n && src[i] !== '"' && src[i] !== "{") {
        if (dxLeanOps.at(dxLeanOps.INTERP_TXT_Y, src, i))
          i = dxLeanOps.INTERP_TXT_Y.lastIndex;
        else i += 2;
      }
      cur.i = i;
      dxLeanOps.advanceCursor(cur, src, from, i);
      if (i >= n) break;
      literal = false;
      if (src[i] === '"') {
        frames.pop();
        const { line, col } = cur;
        if (frame.expand) push("", "str", line, col, i);
        else dxLeanOps.restoreInterpFrame(cur, src, frame, i);
        dxLeanOps.advanceCursor(cur, src, i, i + 1);
        cur.i = i + 1;
        continue;
      }
    } else if (frame && src[cur.i] === "}") {
      const { depth } = cur;
      if (depth === frame.depth + 1) literal = true;
    }
    const trivia = dxLeanOps.skipTrivia(cur, src);
    if (trivia === "skip") continue;
    if (trivia === "break") break;
    const [startLine, startCol] = [cur.line, cur.col];
    const c = src[cur.i] ?? "";
    const prev = cur.tokens.at(-1);
    const prefix = cur.tokens.at(-2);
    const bang =
      prev?.text === "!" &&
      prefix?.kind === "id" &&
      !Str.includes(".")(prefix.text) &&
      prefix.line === prev.line &&
      prefix.col + prefix.text.length === prev.col &&
      prev.line === startLine &&
      prev.col + 1 === startCol
        ? prefix
        : undefined;
    const expand =
      (bang !== undefined && INTERPOLATORS.has(bang.text)) ||
      (prev?.kind === "id" && prev.text === "throwError") ||
      prev?.text === "dbg_trace" ||
      (prev?.text === "]" && traced.has(cur.tokens.at(-4)?.text ?? "")) ||
      messageArgument(cur.tokens, cur.depth, cur.lineStart);
    if (c === '"' && (bang !== undefined || expand)) {
      frames.push(dxLeanOps.makeInterpFrame(cur, bang, expand));
      literal = true;
      dxLeanOps.advanceCursor(cur, src, cur.i, cur.i + 1);
      cur.i += 1;
      continue;
    }
    if (!dxLeanOps.scanCommonToken(cur, src, startLine, startCol)) break;
  }
  const outer = frames[0];
  return outer
    ? { tokens: cur.tokens, closed: false, unclosedLine: outer.line }
    : {
        tokens: cur.tokens,
        closed: cur.closed,
        unclosedLine: cur.unclosedLine,
      };
};

const lineOffsets = (src: string): ReadonlyArray<number> => {
  const out = [0];
  for (const match of Str.matchAll(src, /\r\n|[\n\r\u2028\u2029]/gu))
    out.push((match.index ?? 0) + match[0].length);
  return out;
};

const EFFECT_RUN_RE =
  /\b(?:runSync|runPromise|runFork|runSyncExit|runPromiseExit|runCallback)(?:With)?\b/u;
const mayHaveNdText = (s: string): boolean =>
  dxAnalyzeOps.mayHaveNonEffectNdText(s) || EFFECT_RUN_RE.test(s);

export interface JsProgramScanResult {
  readonly hasNd: boolean;
  readonly unsafeOffsets: ReadonlyArray<number>;
  readonly unhandled: ReadonlyArray<UnhandledAstNode<JsNode>>;
}

export const scanJsProgram = (root: unknown): JsProgramScanResult =>
  scanProgram(root, []);

const scanProgram = (
  root: unknown,
  unsafeOffsets: Array<number>
): JsProgramScanResult => {
  const seen = new Set<string>();
  let hasComputed = false;
  if (!dxAnalyzeOps.isRec(root) || A.isArray(root))
    return { hasNd: false, unsafeOffsets, unhandled: [] };
  const result = walkAst({
    adapter: TS_JS_WALKER_PRESET.adapter,
    classification: dxAnalyzeOps.DX_SCAN_CLASSIFICATION,
    handlers: dxAnalyzeOps.makeScanHandlers(seen, unsafeOffsets, () => {
      hasComputed = true;
    }),
    root,
  });
  return {
    hasNd: hasNondeterminismPotential(seen, hasComputed),
    unsafeOffsets,
    unhandled: result.unhandled,
  };
};

const OBLIGATION_CODES: Readonly<
  Record<ObligationFindingKind, C.ProofseamDiagnosticCode>
> = {
  "circular-alias": "PROOFSEAM_CIRCULAR_OBLIGATION",
  "constant-obligation": "PROOFSEAM_VACUOUS_OBLIGATION",
  "vacuous-guard": "PROOFSEAM_VACUOUS_OBLIGATION",
  "vacuous-property": "PROOFSEAM_VACUOUS_OBLIGATION",
  unresolved: "PROOFSEAM_UNRESOLVED_OBLIGATION",
};

const GATE_REFUSALS: ReadonlySet<C.ZeroMagicConstantViolationCode> = new Set([
  "analyzer-unavailable",
  "empty-math-scope",
  "invalid-input",
  "unparseable-source",
  "unsupported-target",
]);

export const collectFormulaDiagnostics = (
  i: DiagnosticInput
): ReadonlyArray<C.DiagnosticFinding> => {
  const out: Array<C.DiagnosticFinding> = [];
  const seen = new Set<string>();
  if (
    i.mathPaths === undefined ||
    !A.isReadonlyArrayNonEmpty(i.mathPaths) ||
    !C.isMathPathMatch({ mathPaths: i.mathPaths, file: i.filename })
  )
    return [];
  for (const finding of dxAnalyzeOps.collectZeroMagicFindings(i, i.mathPaths)) {
    const { line, msg, key } = dxAnalyzeOps.formatMagicFinding(finding);
    if (seen.has(key)) continue;
    seen.add(key);
    out.push({
      code: GATE_REFUSALS.has(finding.code)
        ? "PROOFSEAM_ANALYZER_REFUSAL"
        : "PROOFSEAM_MAGIC_CONSTANT",
      severity: "error",
      file: i.filename,
      line,
      message: msg,
    });
  }
  return out;
};

const RESERVED = new Set([
  "sorryAx",
  "ofReduceBool",
  "ofReduceNat",
  "trustCompiler",
  "native_decide",
  "bv_decide",
]);
const reservedName = (text: string) => {
  if (!Str.includes("«")(text) && !Str.includes(".")(text))
    return RESERVED.has(text);
  const { splitLeanSegs } = dxLeanOps;
  const [, parts] = splitLeanSegs(text);
  return A.some(parts, (part) => RESERVED.has(part));
};

export const collectDiagnostics = (
  i: DiagnosticInput
): ReadonlyArray<C.DiagnosticFinding> => {
  const out: Array<C.DiagnosticFinding> = [];
  const seen = new Set<string>();
  const { lineForOffset, makeFinding, sortFindings } = dxAnalyzeOps;
  const refuse = (line = 1, message = "Unresolved proof obligation") => {
    const key = `refusal:${String(line)}:${message}`;
    dxAnalyzeOps.pushRefusal({
      seen,
      out,
      file: i.filename,
      line,
      message,
      key,
    });
  };
  const record = (
    line: number,
    code: C.ProofseamDiagnosticCode,
    message?: string
  ) => {
    const key = `${String(line)}:${code}`;
    if (seen.has(key)) return;
    seen.add(key);
    try {
      if (message !== undefined)
        out.push({ ...makeFinding(i.filename, line, code), message });
      else out.push(makeFinding(i.filename, line, code));
    } catch {
      refuse();
      out.push({
        code,
        file: i.filename,
        line,
        severity: "error",
        message: "Diagnostic description unavailable",
      });
    }
  };
  const finish = (parsed?: JsParseResult) => {
    out.push(
      ...collectFormulaDiagnostics(parsed === undefined ? i : { ...i, parsed })
    );
    return sortFindings(out);
  };
  if (Str.endsWith(".lean")(i.filename)) {
    const base = scanLeanTokens(i.source);
    const interp = scanLeanInterp(i.source);
    const tacticAdmits = leanAdmitTacticLines(base.tokens);
    const checkToken = (tok: LeanToken) => {
      if (tok.kind !== "id") return;
      const pos = tok.offset;
      if (tok.text === "sorry" || tok.text === "debug.skipKernelTC")
        record(tok.line, "PROOFSEAM_FORBIDDEN_SYNTAX");
      else if (
        i.source[pos - 1] !== "`" &&
        reservedName(
          tok.text +
            (/[!?]/u.test(i.source[pos + tok.text.length] ?? "") ? "?" : "")
        )
      )
        record(
          tok.line,
          "PROOFSEAM_FORBIDDEN_SYNTAX",
          "This name is reserved in checked Lean files. Rename local uses of this name."
        );
    };
    for (const tok of base.tokens) {
      checkToken(tok);
      if (
        tok.kind === "id" &&
        tok.text === "admit" &&
        tacticAdmits.has(tok.line)
      )
        record(tok.line, "PROOFSEAM_FORBIDDEN_SYNTAX");
    }
    if (!base.closed)
      record(base.unclosedLine ?? 1, "PROOFSEAM_FORBIDDEN_SYNTAX");
    for (const tok of interp.tokens) checkToken(tok);
    return finish();
  }
  const recordNd = (parsed: JsParseResult, starts: ReadonlyArray<number>) => {
    for (const offset of nondeterminismOffsets(parsed.program))
      record(lineForOffset(starts, offset), "PROOFSEAM_NONDETERMINISM");
  };
  if (JS_RE.test(i.filename)) {
    const parsed = dxAnalyzeOps.parseJsInput(i);
    let cachedStarts: ReadonlyArray<number> | undefined;
    const startsOf = () => (cachedStarts ??= lineOffsets(i.source));
    const hasEscape = Str.includes("\\")(i.source);
    const mayNd = hasEscape || mayHaveNdText(i.source);
    const mayObl =
      Number.isNaN(i.obligationWorkLimit) ||
      parsed.errors.length > 0 ||
      hasEscape ||
      dxAnalyzeOps.mayHaveOblText(i.source);
    const unsafeOffsets: Array<number> = [];
    const recordUnsafe = () => {
      for (const start of unsafeOffsets)
        record(lineForOffset(startsOf(), start), "PROOFSEAM_UNSAFE_CODE");
    };
    try {
      const scan = scanProgram(parsed.program, unsafeOffsets);
      if (scan.unhandled.length > 0) {
        dxAnalyzeOps.appendUnhandledFindings({
          unhandled: scan.unhandled,
          starts: startsOf(),
          filename: i.filename,
          seen,
          out,
        });
      }
      if (mayNd && scan.hasNd) recordNd(parsed, startsOf());
      recordUnsafe();
    } catch {
      recordUnsafe();
      refuse();
    }
    if (mayObl) {
      const obligations = analyzeObligations({
        parsed,
        source: i.source,
        ...(i.obligationWorkLimit === undefined
          ? {}
          : { workLimit: i.obligationWorkLimit }),
      });
      if (obligations.length > 0) {
        const starts = startsOf();
        for (const obligation of obligations) {
          try {
            const { kind, offset, budget, refusal } = obligation;
            if (budget !== undefined) {
              dxAnalyzeOps.appendBudgetFinding({
                starts,
                offset,
                code: OBLIGATION_CODES[kind],
                budget,
                filename: i.filename,
                seen,
                out,
              });
              continue;
            }
            if (refusal === true) {
              const error = parsed.internalFailure
                ? parsed.errors[0]
                : undefined;
              refuse(
                lineForOffset(starts, error?.pos ?? offset),
                error?.pos === undefined ? undefined : error.message
              );
              continue;
            }
            record(lineForOffset(starts, offset), OBLIGATION_CODES[kind]);
          } catch {
            refuse();
          }
        }
      }
    }
    return finish(parsed);
  }
  if (
    (i.lang === "rust" || i.lang === "auto") &&
    Str.endsWith(".rs")(i.filename)
  ) {
    out.push(
      ...collectRustStdDiagnostics({ source: i.source, filename: i.filename })
    );
    return finish();
  }
  return finish();
};

export const decodeSourceScope = ({ include, exclude }: C.SourceScope) =>
  S.decodeUnknownEffect(dxAnalyzeOps.SourceScopeInput)({
    ...(include === undefined ? {} : { include }),
    ...(exclude === undefined ? {} : { exclude }),
  }).pipe(
    E.mapError((e) =>
      dxAnalyzeOps.scopeError(`Invalid include or exclude glob: ${e.message}`)
    )
  );

const SOURCE_OPEN_FLAGS =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

export const readSourceNoFollow = (file: string): string => {
  const absolute = p.resolve(file);
  unlinkedPath(p.dirname(absolute));
  const fd = fs.openSync(absolute, SOURCE_OPEN_FLAGS);
  try {
    if (!fs.fstatSync(fd).isFile())
      throw new Error(`Not a regular file: ${file}`);
    return readUtf8Strict(fd);
  } finally {
    fs.closeSync(fd);
  }
};

export const runAnalyze = E.fn("Witness.runAnalyze")(function* (
  o: RunAnalyzeInput,
  strictZero: boolean = false
) {
  const operation = yield* resolveAnalyzeOperation(o);
  const scope = yield* decodeSourceScope(o);
  const { lang, srcRe, skipDirs, root, bf, rootReal, rootPre } =
    yield* dxAnalyzeFsOps.prepareEnv(o, operation, strictZero);
  const inRoot = (x: string) => x === rootReal || Str.startsWith(rootPre)(x);
  const toDisp = (path: string) => C.toSourcePath({ path, separator: p.sep });
  const files = yield* dxAnalyzeFsOps.analyzeIo(() =>
    dxAnalyzeFsOps.walkProjectFiles({
      root,
      rootReal,
      lang,
      srcRe,
      skipDirs,
      toDisp,
      checkSymlink: (targetReal, st, nextRel) => {
        if (!inRoot(targetReal))
          throw new Error(
            `Symlinked ${st.isDirectory() ? "directory" : "file"} escapes root: ${toDisp(nextRel)}`
          );
        return targetReal;
      },
    })
  );
  const refusal = C.sourceScopeRefusal({ scope, files });
  if (refusal !== undefined) return yield* dxAnalyzeOps.scopeError(refusal);
  const scanned = A.filter(files, (file) => C.isInSourceScope({ scope, file }));
  const fs0 = yield* dxAnalyzeFsOps.scanScopedFiles({
    root,
    scanned,
    inRoot,
    collect: (file, target) =>
      collectDiagnostics({
        source: readSourceNoFollow(target),
        filename: file,
        lang,
      }),
  });
  const hasB = yield* dxAnalyzeFsOps.hasBaseline(bf);
  const done = (message: string, exitCode: number) => {
    const analysis: AnalysisReport = {
      tool: "proofseam-witness",
      command: "analyze",
      ok: exitCode === 0,
      message,
      scannedFiles: scanned.length,
      ...(o.lang === undefined && !strictZero ? {} : { lang }),
      ...(strictZero ? dxAnalyzeFsOps.strictZeroFields(hasB) : {}),
      ...(C.formatSourceScope(scope) === "" ? {} : { scope }),
      findings: fs0,
    };
    return {
      output: A.join([message, ...C.describeSourceScan(analysis)], "\n"),
      exitCode,
      analysis,
    };
  };
  const fmt = (selected: ReadonlyArray<C.DiagnosticFinding>) =>
    dxAnalyzeFsOps.formatFindings(operation === "init" ? fs0 : selected);
  const refusals = A.filter(fs0, (f) => !C.isBaselinable(f));
  if (strictZero && hasB)
    return done("Remove proofseam-baseline.json under --strict-zero", 2);
  if (operation === "init") {
    if (refusals.length > 0) return done(fmt(refusals), 2);
    if (hasB) return done(`Baseline exists: ${bf}`, 2);
    const m = yield* dxAnalyzeFsOps.writeInitBaseline(bf, fs0);
    return done(`Wrote ${bf} (${String(m.entries.length)}).`, 0);
  }
  if (operation === "update" || (operation === "check" && hasB)) {
    if (!hasB) {
      const missing = `Baseline not found: ${bf}`;
      return done(refusals.length > 0 ? `${missing}\n${fmt(fs0)}` : missing, 2);
    }
    const { scopedBase, preservedEntries } =
      yield* dxAnalyzeFsOps.loadScopedBaseline({ bf, fs0, lang, srcRe });
    const r = C.ratchetBaseline({
      baseline: scopedBase,
      findings: fs0,
      scope,
      separator: p.sep,
    });
    const nx = yield* dxAnalyzeFsOps.mergeBaselineEntries({
      bf,
      operation,
      r,
      preservedEntries,
    });
    return done(
      r.ok
        ? `Ratcheted: ${String(r.resolved.length)} resolved, ${String(nx.entries.length)} remaining.`
        : fmt(refusals.length > 0 ? fs0 : r.regressions),
      r.ok ? 0 : 2
    );
  }
  return done(
    fmt(fs0),
    fs0.length === 0 || (operation === "preview" && refusals.length === 0)
      ? 0
      : 2
  );
});

const AXIOM_RE =
  /^(?:[A-Za-z_][A-Za-z0-9_']*|«[^«»\r\n]+»)(?:\.(?:[A-Za-z_][A-Za-z0-9_']*|«[^«»\r\n]+»))*$/;
export const invalidAllowAxiom = (names?: ReadonlyArray<string>) => {
  const seen = new Set<string>();
  for (const name of names ?? []) {
    if (!AXIOM_RE.test(name)) return `Invalid --allow-axiom: ${name}`;
    if (seen.has(name)) return `Duplicate --allow-axiom: ${name}`;
    seen.add(name);
  }
  return undefined;
};
