import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as Ord from "effect/Order";
import * as S from "effect/Schema";

import { AnalyzeFix } from "./analyze-fixes.ts";
import * as B from "./boundary-gate.ts";
import { causeMsg } from "./cli-shared.ts";

export const BASE = "proofseam-baseline.json";
export const JS_RE = /\.[cm]?[jt]sx?$/u;
const StrArr = S.Array(S.String);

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
  refusal: S.optionalKey(S.Literal(true)),
  fixable: S.Boolean,
  remediation: DiagnosticRemediation,
});
export type AnalyzeFinding = typeof AnalyzeFinding.Type;

export const AnalyzeCodeGroup = S.Struct({
  code: C.ProofseamDiagnosticCode,
  count: S.Number,
  files: StrArr,
  remediation: DiagnosticRemediation,
});
export type AnalyzeCodeGroup = typeof AnalyzeCodeGroup.Type;

export const AnalyzeBaselineSummary = S.Struct({
  path: S.String,
  action: S.Literals(["none", "init", "update", "check"]),
  existed: S.Boolean,
  read: S.optionalKey(S.Boolean),
  wrote: S.Boolean,
  entryCount: S.Number,
  resolved: StrArr,
  addedUnsealed: StrArr,
});
export type AnalyzeBaselineSummary = typeof AnalyzeBaselineSummary.Type;

const AnalyzeScope = S.Struct({
  include: S.optionalKey(StrArr),
  exclude: S.optionalKey(StrArr),
});

export const AnalyzeReport = S.Struct({
  configDigest: S.optionalKey(S.NullOr(C.Sha256Digest)),
  configMode: S.optionalKey(S.NullOr(C.ProofseamMode)),
  tool: S.Literal("proofseam"),
  command: S.Literal("analyze"),
  mode: AnalyzeMode,
  lang: S.optionalKey(W.AnalyzeLang),
  ok: S.Boolean,
  preview: S.Boolean,
  fix: S.Boolean,
  dryRun: S.Boolean,
  scannedFiles: S.Number,
  scope: S.optionalKey(AnalyzeScope),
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
>()("AnalyzeCliError", { code: AnalyzeErrorKind, message: S.String }) {}

export interface AnalyzeOptions {
  readonly cwd: string;
  readonly config?: string | undefined;
  readonly lang?: W.AnalyzeLang | undefined;
  readonly preview?: boolean | undefined;
  readonly fix?: boolean | undefined;
  readonly dryRun?: boolean | undefined;
  readonly baselineMode?: "init" | "update" | undefined;
  readonly include?: ReadonlyArray<string> | undefined;
  readonly exclude?: ReadonlyArray<string> | undefined;
  readonly mathPaths?: ReadonlyArray<string> | undefined;
  readonly strictZero?: boolean | undefined;
}

const fail = (code: AnalyzeErrorKind, message: string) =>
  AnalyzeCliError.make({ code, message });
const io = <X>(f: () => X) =>
  E.try({ try: f, catch: (e) => fail("io", causeMsg(e)) });
const schemaFail = (e: unknown) => fail("schema", String(e));
const fxKey = (file: string, line: number, code: string) =>
  `${file}:${line}:${code}`;
const toPosix = (rel: string) =>
  C.toSourcePath({ path: rel, separator: path.sep });

export const remediationForCode = (code: string): DiagnosticRemediation => {
  const hit = B.explainCliDiagnostic(code);
  if (O.isSome(hit)) {
    const { code: c, category, title, summary, before, after } = hit.value;
    return { code: c, category, title, summary, before, after };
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

const enrich = (
  f: C.DiagnosticFinding,
  fx: ReadonlySet<string>
): AnalyzeFinding => ({
  code: f.code,
  severity: f.severity,
  file: f.file,
  ...(f.line === undefined ? {} : { line: f.line }),
  message: f.message,
  ...(f.refusal === true ? { refusal: true } : {}),
  fixable: f.line !== undefined && fx.has(fxKey(f.file, f.line, f.code)),
  remediation: remediationForCode(f.code),
});

const groupByCode = (fsList: ReadonlyArray<AnalyzeFinding>) => {
  const m = new Map<C.ProofseamDiagnosticCode, Array<string>>();
  for (const f of fsList) m.set(f.code, [...(m.get(f.code) ?? []), f.file]);
  return A.map(A.sort([...m.keys()], Ord.String), (code) => {
    const files = m.get(code) ?? [];
    return {
      code,
      count: files.length,
      files: A.sort(A.dedupe(files), Ord.String),
      remediation: remediationForCode(code),
    };
  });
};

const decodeMathPaths = (
  raw: ReadonlyArray<string> | undefined
): E.Effect<ReadonlyArray<string> | undefined, AnalyzeCliError> =>
  raw === undefined
    ? E.undefined
    : S.decodeUnknownEffect(C.SourceGlobs)(raw).pipe(
        E.mapError((e) =>
          fail("usage", `Invalid --math-path glob: ${e.message}`)
        )
      );

const shouldSkipRelForLang = (lang: W.AnalyzeLang, rel: string): boolean =>
  lang === "auto"
    ? W.skipReForLang("ts").test(rel) ||
      (W.sourceReForLang("rust").test(rel) && W.skipReForLang("rust").test(rel))
    : W.skipReForLang(lang).test(rel);

const writeAtomic = (file: string, data: string, keepMode = false) => {
  const tmp = `${file}.tmp.${randomBytes(6).toString("hex")}`;
  return E.gen(function* () {
    const mode = keepMode
      ? yield* io(() => fs.statSync(file).mode & 0o7777)
      : 0o600;
    yield* E.acquireUseRelease(
      io(() => fs.openSync(tmp, "wx", 0o600)),
      (fd) =>
        io(() => {
          fs.writeSync(fd, data, 0, "utf8");
          if (keepMode) fs.fchmodSync(fd, mode);
        }),
      (fd) => E.sync(() => fs.closeSync(fd))
    ).pipe(
      E.andThen(io(() => fs.renameSync(tmp, file))),
      E.onError(() => E.sync(() => fs.rmSync(tmp, { force: true })))
    );
  });
};

const encBase = S.encodeEffect(S.fromJsonString(C.BaselineManifest));
const decBase = S.decodeUnknownEffect(S.fromJsonString(C.BaselineManifest));
const encRep = S.encodeEffect(S.fromJsonString(AnalyzeReport));

const saveBase = (file: string, m: C.BaselineManifest) =>
  encBase(m).pipe(
    E.mapError(schemaFail),
    E.flatMap((s) => writeAtomic(file, `${s}\n`))
  );

const fmtSum = (fsList: ReadonlyArray<AnalyzeFinding>) =>
  fsList.length === 0
    ? "No seam diagnostics found."
    : A.join(
        A.map(
          fsList,
          (f) => `${f.code} ${f.file}:${f.line ?? 0}: ${f.message}`
        ),
        "\n"
      );

const baseSum = (
  action: AnalyzeBaselineSummary["action"],
  existed: boolean,
  wrote: boolean,
  entryCount: number,
  resolved: ReadonlyArray<string> = [],
  addedUnsealed: ReadonlyArray<string> = []
): AnalyzeBaselineSummary => ({
  path: BASE,
  action,
  existed,
  wrote,
  entryCount,
  resolved,
  addedUnsealed,
});

export const encodeAnalyzeReport = (r: AnalyzeReport) =>
  encRep(r).pipe(E.mapError(schemaFail));

export const analyzeHelpers = {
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
};
