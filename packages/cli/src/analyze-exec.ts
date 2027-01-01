import type * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";

import {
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
  AnalyzeReport,
} from "./analyze-schema.ts";
import { analyzeHelpers, JS_RE } from "./analyze-schema.ts";
import {
  finishBaseline,
  type StrictSnapshot,
  verifyAnalyzeResult,
} from "./strict-zero.ts";

const { baseSum, fail, fmtSum, fxKey, io } = analyzeHelpers;

const buildStrictPreRefusal = (input: {
  readonly pre: StrictSnapshot;
  readonly mode: AnalyzeMode;
  readonly lang: W.AnalyzeLang;
  readonly preview: boolean;
  readonly fix: boolean;
  readonly dryRun: boolean;
}) => {
  const { pre, mode, lang, preview, fix, dryRun } = input;
  const message = A.join(pre.refusals, "\n");
  return {
    report: {
      ...pre.identity,
      tool: "proofseam" as const,
      command: "analyze" as const,
      mode,
      lang,
      ok: false,
      preview,
      fix,
      dryRun,
      scannedFiles: 0,
      findings: [],
      groupedByCode: [],
      fixes: [],
      appliedFixes: 0,
      regressions: [],
      baseline: {
        ...baseSum("none", pre.baseline.existed, false, 0),
        ...pre.baseline,
      },
      message,
    } satisfies AnalyzeReport,
    exitCode: 2,
  };
};

const runWriteFixPass = (input: {
  readonly files: ReadonlyArray<{
    readonly rel: string;
    readonly sym: boolean;
  }>;
  readonly src: Map<string, string>;
  readonly collectFile: (
    file: { readonly rel: string },
    source: string,
    parsedAst: ReturnType<typeof W.parseJsSync> | undefined
  ) => ReadonlyArray<C.DiagnosticFinding>;
  readonly readAliased: () => E.Effect<
    ReadonlyArray<{ readonly filename: string; readonly source: string }>,
    AnalyzeCliError
  >;
  readonly writeEdits: (
    writes: ReadonlyArray<{
      readonly rel: string;
      readonly next: string;
      readonly n: number;
    }>,
    parsedCache: Map<string, ReturnType<typeof W.parseJsSync>>
  ) => E.Effect<unknown, AnalyzeCliError>;
}) =>
  E.gen(function* () {
    const { files, src, collectFile, readAliased, writeEdits } = input;
    const parsedCache = new Map<string, ReturnType<typeof W.parseJsSync>>();
    const parsedFor = (rel: string, source: string) => {
      if (!JS_RE.test(rel)) return undefined;
      const hit = parsedCache.get(rel);
      if (hit !== undefined) return hit;
      const next = W.parseJsSync({ filename: rel, source });
      parsedCache.set(rel, next);
      return next;
    };
    const planEdits = () =>
      A.flatMap(files, (f) => {
        if (f.sym) return [];
        const source = src.get(f.rel) ?? "";
        if (!JS_RE.test(f.rel) || !mayHaveFixCandidate(source)) return [];
        return planSourceFixes({
          filename: f.rel,
          source,
          parsed: parsedFor(f.rel, source),
        });
      });
    const planned = planEdits();
    if (planned.length > 0) {
      const byFile = new Map<string, Array<TextEdit>>();
      for (const e of planned)
        byFile.set(e.fix.file, [...(byFile.get(e.fix.file) ?? []), e]);
      const edits = yield* E.forEach(
        [...byFile.entries()],
        ([rel, list]) => {
          const cur = src.get(rel) ?? "";
          const next = applyTextEdits({
            filename: rel,
            source: cur,
            edits: list,
          });
          if (R.isFailure(next)) return E.fail(fail("config", next.failure));
          return E.succeed(
            next.success === cur
              ? null
              : { rel, next: next.success, n: list.length }
          );
        },
        { concurrency: 1 }
      );
      yield* writeEdits(
        A.filter(edits, (w): w is NonNullable<typeof w> => w !== null),
        parsedCache
      );
    }
    const rem = planEdits();
    const fxLines = new Set(
      A.map(rem, (e) => fxKey(e.fix.file, e.fix.line, e.fix.code))
    );
    const aliased = yield* readAliased();
    const fileRaw: Array<C.DiagnosticFinding> = [];
    for (const f of files) {
      const source = src.get(f.rel) ?? "";
      src.delete(f.rel);
      const parsed = parsedCache.get(f.rel);
      parsedCache.delete(f.rel);
      for (const finding of collectFile(f, source, parsed))
        fileRaw.push(finding);
    }
    return { planned, fxLines, aliased, fileRaw };
  });

const finishStrictZeroPass = (input: {
  readonly root: string;
  readonly basePath: string;
  readonly hasBase: boolean;
  readonly findings: ReadonlyArray<AnalyzeFinding>;
  readonly refusals: ReadonlyArray<AnalyzeFinding>;
  readonly done: (
    ok: boolean,
    baseline: AnalyzeBaselineSummary,
    message: string,
    regressions?: ReadonlyArray<AnalyzeFinding>
  ) => { readonly report: AnalyzeReport; readonly exitCode: number };
}) =>
  E.gen(function* () {
    const { root, basePath, hasBase, findings, refusals, done } = input;
    const observed = yield* io(() =>
      finishBaseline({ root, report: { baseline: { existed: hasBase } } })
    );
    const res = done(
      findings.length === 0 && !observed.existed,
      { ...baseSum("none", observed.existed, false, 0), ...observed },
      observed.existed
        ? `Baseline present under --strict-zero: ${basePath}`
        : fmtSum(findings),
      refusals
    );
    const strictRefusals = verifyAnalyzeResult(res.report);
    if (strictRefusals.length > 0) {
      const msg =
        res.report.message === "" ||
        res.report.message === "No seam diagnostics found."
          ? A.join(strictRefusals, "\n")
          : `${res.report.message}\n${A.join(strictRefusals, "\n")}`;
      return done(false, res.report.baseline, msg, refusals);
    }
    return res;
  });

export const analyzeExec = {
  buildStrictPreRefusal,
  finishStrictZeroPass,
  runWriteFixPass,
};
