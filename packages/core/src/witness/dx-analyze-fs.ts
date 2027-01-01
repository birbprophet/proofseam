import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as p from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict, unlinkedPath } from "../strict-utf8.ts";
import {
  AnalyzeError,
  type AnalyzeOperation,
  dxAnalyzeOps,
  type RunAnalyzeInput,
} from "./dx-analyze-support.ts";
import {
  AnalyzeLang,
  shouldSkipRelForLang,
  skipDirsForLang,
  sourceReForLang,
} from "./rust-std-analyze.ts";

const encB = S.encodeEffect(S.fromJsonString(C.BaselineManifest));
const decB = S.decodeUnknownEffect(S.fromJsonString(C.BaselineManifest));

const wr = (file: string, data: string) =>
  E.sync(() => {
    const tmp = `${file}.tmp.${randomBytes(6).toString("hex")}`;
    const fd = fs.openSync(tmp, "wx", 0o600);
    fs.writeSync(fd, data, 0, "utf8");
    fs.closeSync(fd);
    fs.renameSync(tmp, file);
  });

const analyzeIo = <X>(read: () => X) =>
  E.try({
    try: read,
    catch: (e) => AnalyzeError.make({ code: "io", message: String(e) }),
  });

const formatFindings = (fs0: ReadonlyArray<C.DiagnosticFinding>) =>
  fs0.length === 0
    ? "No seam diagnostics found."
    : A.join(
        A.map(
          fs0,
          (f) => `${f.code} ${f.file}:${String(f.line ?? 0)}: ${f.message}`
        ),
        "\n"
      );

const walkProjectFiles = (args: {
  readonly root: string;
  readonly rootReal: string;
  readonly lang: AnalyzeLang;
  readonly srcRe: RegExp;
  readonly skipDirs: ReadonlySet<string>;
  readonly toDisp: (path: string) => string;
  readonly checkSymlink: (
    targetReal: string,
    st: fs.Stats,
    nextRel: string
  ) => void;
}): Array<string> => {
  const files: Array<string> = [];
  const ancestors = new Set<string>([args.rootReal]);
  const walk = (dir: string, rel: string, curReal: string) => {
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const name = ent.name;
      const nextRel = rel === "" ? name : p.join(rel, name);
      if (ent.isDirectory()) {
        if (args.skipDirs.has(name)) continue;
        const nextReal = p.join(curReal, name);
        ancestors.add(nextReal);
        walk(p.join(dir, name), nextRel, nextReal);
        ancestors.delete(nextReal);
        continue;
      }
      if (ent.isSymbolicLink()) {
        if (args.skipDirs.has(name)) continue;
        const full = p.join(dir, name);
        const st = fs.statSync(full, { throwIfNoEntry: false });
        if (st === undefined) {
          if (
            args.srcRe.test(name) &&
            !shouldSkipRelForLang({ lang: args.lang, rel: nextRel })
          )
            fs.statSync(full);
          continue;
        }
        const targetReal = fs.realpathSync.native(full);
        if (
          st.isFile() &&
          shouldSkipRelForLang({ lang: args.lang, rel: nextRel })
        )
          continue;
        args.checkSymlink(targetReal, st, nextRel);
        if (st.isDirectory()) {
          if (ancestors.has(targetReal)) continue;
          ancestors.add(targetReal);
          walk(full, nextRel, targetReal);
          ancestors.delete(targetReal);
          continue;
        }
        if (
          st.isFile() &&
          args.srcRe.test(name) &&
          !shouldSkipRelForLang({ lang: args.lang, rel: nextRel })
        )
          files.push(args.toDisp(nextRel));
        continue;
      }
      if (
        ent.isFile() &&
        args.srcRe.test(name) &&
        !shouldSkipRelForLang({ lang: args.lang, rel: nextRel })
      )
        files.push(args.toDisp(nextRel));
    }
  };
  walk(args.root, "", args.rootReal);
  return files;
};

const strictZeroFields = (hasB: boolean) =>
  ({
    mode: "check",
    preview: false,
    dryRun: false,
    fix: false,
    regressions: [],
    baseline: {
      path: "proofseam-baseline.json",
      action: "none",
      existed: hasB,
      read: false,
      wrote: false,
    },
  }) as const;

const validateAnalyzeLang = (
  o: RunAnalyzeInput,
  operation: AnalyzeOperation,
  strictZero: boolean
): E.Effect<AnalyzeLang, AnalyzeError> => {
  if (o.lang !== undefined && !S.is(AnalyzeLang)(o.lang))
    return E.fail(
      AnalyzeError.make({
        code: "invalid-lang",
        message: `Invalid --lang: ${String(o.lang)} (expected ts, rust, or auto)`,
      })
    );
  if (
    strictZero &&
    (operation !== "check" || (o.lang !== undefined && o.lang !== "auto"))
  )
    return E.fail(
      dxAnalyzeOps.scopeError(
        "--strict-zero requires check mode and --lang auto"
      )
    );
  return E.succeed(o.lang ?? (strictZero ? "auto" : "ts"));
};

const prepareEnv = (
  o: RunAnalyzeInput,
  operation: AnalyzeOperation,
  strictZero: boolean
) =>
  E.gen(function* () {
    const lang = yield* validateAnalyzeLang(o, operation, strictZero);
    const srcRe = sourceReForLang(lang);
    const skipDirs = skipDirsForLang(lang);
    const root = p.resolve(o.cwd);
    const bf = p.resolve(root, "proofseam-baseline.json");
    const rootReal = yield* analyzeIo(() => unlinkedPath(root));
    const rootPre = Str.endsWith(p.sep)(rootReal)
      ? rootReal
      : `${rootReal}${p.sep}`;
    return { lang, srcRe, skipDirs, root, bf, rootReal, rootPre };
  });

const scanScopedFiles = (args: {
  readonly root: string;
  readonly scanned: ReadonlyArray<string>;
  readonly inRoot: (x: string) => boolean;
  readonly collect: (
    file: string,
    target: string
  ) => ReadonlyArray<C.DiagnosticFinding>;
}) =>
  analyzeIo(() =>
    A.flatMap(A.sort(Order.String)(args.scanned), (file) => {
      const target = fs.realpathSync.native(p.resolve(args.root, file));
      if (!args.inRoot(target))
        throw new Error(`Symlinked file escapes root: ${file}`);
      return args.collect(file, target);
    })
  );

const hasBaseline = (bf: string) =>
  analyzeIo(() => fs.lstatSync(bf, { throwIfNoEntry: false }) !== undefined);

const writeInitBaseline = (
  bf: string,
  fs0: ReadonlyArray<C.DiagnosticFinding>
) =>
  E.gen(function* () {
    const m = yield* E.fromResult(
      C.makeBaselineManifest(
        A.map(fs0, (f) => ({ file: f.file, codes: [f.code] as const }))
      )
    );
    yield* wr(bf, `${yield* encB(m)}\n`);
    return m;
  });

const loadScopedBaseline = (args: {
  readonly bf: string;
  readonly fs0: ReadonlyArray<C.DiagnosticFinding>;
  readonly lang: AnalyzeLang;
  readonly srcRe: RegExp;
}) =>
  E.gen(function* () {
    const baseline = yield* analyzeIo(() => readUtf8Strict(args.bf));
    const decodedBase = yield* decB(baseline);
    const foundFiles = new Set(
      A.map(args.fs0, (f) => C.toSourcePath({ path: f.file, separator: p.sep }))
    );
    const inLang = (file: string) =>
      (args.srcRe.test(file) &&
        !shouldSkipRelForLang({ lang: args.lang, rel: file })) ||
      foundFiles.has(file);
    const scopedEntries = A.filter(decodedBase.entries, (e) =>
      inLang(C.toSourcePath({ path: e.file, separator: p.sep }))
    );
    const preservedEntries = A.filter(
      decodedBase.entries,
      (e) => !inLang(C.toSourcePath({ path: e.file, separator: p.sep }))
    );
    const scopedBase = yield* E.fromResult(
      C.makeBaselineManifest(scopedEntries)
    );
    return { scopedBase, preservedEntries };
  });

const mergeBaselineEntries = (args: {
  readonly bf: string;
  readonly operation: AnalyzeOperation;
  readonly r: ReturnType<typeof C.ratchetBaseline>;
  readonly preservedEntries: ReadonlyArray<C.BaselineEntry>;
}) =>
  E.gen(function* () {
    const rNext = yield* E.fromResult(args.r.next);
    const nx = yield* E.fromResult(
      C.makeBaselineManifest([...rNext.entries, ...args.preservedEntries])
    );
    if (args.operation === "update" && args.r.ok)
      yield* wr(args.bf, `${yield* encB(nx)}\n`);
    return nx;
  });

export const dxAnalyzeFsOps = {
  analyzeIo,
  formatFindings,
  walkProjectFiles,
  strictZeroFields,
  prepareEnv,
  scanScopedFiles,
  hasBaseline,
  writeInitBaseline,
  loadScopedBaseline,
  mergeBaselineEntries,
};
