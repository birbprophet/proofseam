import * as A from "effect/Array";
import * as Ord from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import { coverageRustLexOps } from "./coverage/rust-lex.ts";
import {
  coverageRustParseOps,
  type RustAttrSummary,
  type RustBlockFrame,
} from "./coverage/rust-parse.ts";
import {
  COVERAGE_SCHEMA_VERSION,
  type CoverageBoundaryResult,
  CoverageConfig,
  type CoverageDiscoveredExport,
  type CoverageExportKind,
  type CoverageGroupSummary,
  type CoverageIssue,
  type CoverageReport,
  type CoverageSeamRef,
  coverageSchemaOps,
  DEFAULT_COVERAGE_EXPORT_KINDS,
  type EvaluateCoverageInput,
  type LocatedExport,
} from "./coverage/schemas.ts";
import { coverageSeamsReportOps } from "./coverage/seams-report.ts";
import { coverageTsOps } from "./coverage/ts-extract.ts";

export {
  COVERAGE_SCHEMA_VERSION,
  COVERAGE_SKIP_DIRS,
  CoverageBoundaryResult,
  CoverageBoundaryRule,
  CoverageConfig,
  CoverageDiscoveredExport,
  CoverageExportKind,
  CoverageGroupSummary,
  CoverageIssue,
  CoverageIssueCode,
  CoverageReport,
  CoverageSeamDeclaration,
  CoverageSeamMatch,
  CoverageSeamRef,
  DEFAULT_COVERAGE_EXPORT_KINDS,
  type EvaluateCoverageInput,
} from "./coverage/schemas.ts";

const hasForbiddenKey = coverageSchemaOps.hasForbiddenKey;
export const matchesSymbolPattern = coverageSchemaOps.matchesSymbolPattern;
export const isTsCoverageFile = coverageSchemaOps.isTsCoverageFile;
export const isRustCoverageFile = coverageSchemaOps.isRustCoverageFile;
export const extractTsExports = coverageTsOps.extractTsExports;
export const computeCoverageVerdictDigest =
  coverageSeamsReportOps.computeCoverageVerdictDigest;
export const renderCoverageReport = coverageSeamsReportOps.renderCoverageReport;

export const decodeCoverageConfigUnknown = (
  raw: unknown
): R.Result<CoverageConfig, string> => {
  const polluted = hasForbiddenKey(raw);
  if (polluted !== undefined) return R.fail(polluted);
  const decoded = S.decodeUnknownResult(CoverageConfig)(raw, {
    onExcessProperty: "error",
  });
  if (R.isFailure(decoded)) return R.fail(decoded.failure.message);
  return R.succeed(decoded.success);
};

export const decodeCoverageConfigJson = (
  raw: string
): R.Result<CoverageConfig, string> =>
  R.flatMap(
    R.mapError(C.parseStrictJson(raw), (e) => e.message),
    decodeCoverageConfigUnknown
  );

export const extractRustExports = (input: {
  readonly file: string;
  readonly source: string;
}): R.Result<ReadonlyArray<CoverageDiscoveredExport>, string> => {
  const file = coverageSchemaOps.normalizeRepoFile(input.file);
  const lexed = coverageRustLexOps.lexRust(file, input.source);
  if (R.isFailure(lexed)) return R.fail(lexed.failure);
  const tokens = lexed.success;
  const found: Array<LocatedExport> = [];
  const stack: Array<RustBlockFrame> = [
    { kind: "mod", name: null, visible: true },
  ];
  let attrs: RustAttrSummary = {
    wasmBindgen: false,
    noMangle: false,
    cfgTest: false,
  };
  const resetAttrs = (): void => {
    attrs = { wasmBindgen: false, noMangle: false, cfgTest: false };
  };
  const currentFrame = (): RustBlockFrame =>
    stack[stack.length - 1] ?? { kind: "mod", name: null, visible: true };
  const inScannable = (): boolean => currentFrame().kind !== "skip";
  const isPunct = coverageRustParseOps.isPunct;
  const isIdent = coverageRustParseOps.isIdent;

  let i = 0;
  let atStmtStart = true;

  while (i < tokens.length) {
    const tok = tokens[i];
    if (tok === undefined) break;

    if (isPunct(tok, "}")) {
      if (stack.length > 1) stack.pop();
      resetAttrs();
      atStmtStart = true;
      i += 1;
      continue;
    }

    if (isPunct(tok, ";")) {
      resetAttrs();
      atStmtStart = true;
      i += 1;
      continue;
    }

    if (isPunct(tok, "{")) {
      stack.push({ kind: "skip", visible: false });
      resetAttrs();
      atStmtStart = true;
      i += 1;
      continue;
    }

    if (!inScannable()) {
      i += 1;
      continue;
    }

    if (atStmtStart && isPunct(tok, "#")) {
      const isInner = isPunct(tokens[i + 1], "!");
      const bracketIdx = isInner ? i + 2 : i + 1;
      if (isPunct(tokens[bracketIdx], "[")) {
        const end = coverageRustParseOps.skipBalanced(
          tokens,
          bracketIdx,
          "[",
          "]"
        );
        if (end < 0)
          return R.fail(
            `Lex error in ${file}:${String(tok.line)}: unterminated attribute`
          );
        const inner = tokens.slice(bracketIdx + 1, end - 1);
        if (!isInner) {
          attrs = {
            wasmBindgen:
              attrs.wasmBindgen ||
              coverageRustParseOps.isWasmBindgenAttr(inner),
            noMangle:
              attrs.noMangle || coverageRustParseOps.isNoMangleAttr(inner),
            cfgTest:
              attrs.cfgTest || coverageRustParseOps.isCfgTestTokens(inner),
          };
        }
        i = end;
        continue;
      }
    }

    if (!atStmtStart) {
      i += 1;
      continue;
    }

    const curAttrs = attrs;
    let j = i;
    let isExternalPub = false;
    let isRestrictedPub = false;

    if (isIdent(tokens[j], "pub")) {
      if (isPunct(tokens[j + 1], "(")) {
        const end = coverageRustParseOps.skipBalanced(tokens, j + 1, "(", ")");
        if (end < 0)
          return R.fail(
            `Lex error in ${file}:${String(tokens[j]?.line ?? 1)}: unterminated pub(...) modifier`
          );
        isRestrictedPub = true;
        j = end;
      } else {
        isExternalPub = true;
        j += 1;
      }
    }

    while (j < tokens.length) {
      if (
        isIdent(tokens[j], "async") ||
        isIdent(tokens[j], "unsafe") ||
        isIdent(tokens[j], "default")
      ) {
        j += 1;
        continue;
      }
      if (
        isIdent(tokens[j], "const") &&
        (isIdent(tokens[j + 1], "fn") ||
          isIdent(tokens[j + 1], "unsafe") ||
          isIdent(tokens[j + 1], "extern"))
      ) {
        j += 1;
        continue;
      }
      if (isIdent(tokens[j], "extern")) {
        j += 1;
        if (tokens[j]?.kind === "string") j += 1;
        continue;
      }
      break;
    }

    const kw = tokens[j];
    const parentVisible = currentFrame().visible;
    const effectiveExternalPub = isExternalPub && parentVisible;
    const inWasmImpl = currentFrame().kind === "wasm_impl" && isExternalPub;
    const shouldExport =
      (effectiveExternalPub ||
        curAttrs.wasmBindgen ||
        curAttrs.noMangle ||
        inWasmImpl) &&
      !curAttrs.cfgTest;

    if (isIdent(kw, "mod")) {
      const nameTok = tokens[j + 1];
      let k = j + 2;
      while (
        k < tokens.length &&
        !isPunct(tokens[k], "{") &&
        !isPunct(tokens[k], ";")
      )
        k += 1;
      if (isPunct(tokens[k], "{")) {
        const modName = nameTok?.kind === "ident" ? nameTok.value : null;
        if (curAttrs.cfgTest) {
          stack.push({ kind: "skip", visible: false });
        } else {
          stack.push({
            kind: "mod",
            name: modName,
            visible: parentVisible && isExternalPub,
          });
        }
        resetAttrs();
        atStmtStart = true;
        i = k + 1;
        continue;
      }
      if (nameTok !== undefined) {
        resetAttrs();
        atStmtStart = true;
        i = isPunct(tokens[k], ";") ? k + 1 : k;
        continue;
      }
    }

    const handled = coverageRustParseOps.handleRustItem({
      file,
      tokens,
      j,
      stack,
      found,
      curAttrs,
      isExternalPub,
      isRestrictedPub,
      effectiveExternalPub,
      shouldExport,
    });
    if (handled !== undefined) {
      resetAttrs();
      atStmtStart = handled.atStmtStart;
      i = handled.nextI;
      continue;
    }

    resetAttrs();
    atStmtStart = false;
    i += 1;
  }
  return R.succeed(coverageSchemaOps.dedupeExports(found));
};

export const extractExportsForFile = (input: {
  readonly file: string;
  readonly source: string;
}): R.Result<ReadonlyArray<CoverageDiscoveredExport>, string> => {
  if (isTsCoverageFile(input.file)) return extractTsExports(input);
  if (isRustCoverageFile(input.file)) return extractRustExports(input);
  return R.fail(`Unsupported boundary source file type: ${input.file}`);
};

const matchesExportKinds = (
  allowed: ReadonlySet<CoverageExportKind>,
  exp: CoverageDiscoveredExport
): boolean =>
  allowed.has(exp.kind) ||
  (allowed.has("rust_wasm_bindgen") &&
    exp.attributes.includes("wasm_bindgen")) ||
  (allowed.has("rust_no_mangle") && exp.attributes.includes("no_mangle"));

export const extractSeamsFromSpecsJson = (
  raw: string
): R.Result<ReadonlyArray<CoverageSeamRef>, string> => {
  const parsed = C.parseStrictJson(raw);
  if (R.isFailure(parsed))
    return R.fail(`Invalid specs.json: ${parsed.failure.message}`);
  const polluted = hasForbiddenKey(parsed.success);
  if (polluted !== undefined) return R.fail(`Invalid specs.json: ${polluted}`);
  return coverageSeamsReportOps.parseSpecsEntries(parsed.success);
};

export const extractSeamsFromManifestJson = (
  raw: string
): R.Result<ReadonlyArray<CoverageSeamRef>, string> => {
  const parsed = C.parseStrictJson(raw);
  if (R.isFailure(parsed))
    return R.fail(`Invalid seam manifest: ${parsed.failure.message}`);
  const polluted = hasForbiddenKey(parsed.success);
  if (polluted !== undefined)
    return R.fail(`Invalid seam manifest: ${polluted}`);
  return coverageSeamsReportOps.parseManifestEntries(parsed.success);
};

export const evaluateCoverage = (
  input: EvaluateCoverageInput
): CoverageReport => {
  const { config } = input;
  const allFiles = A.sort([...input.files.keys()], Ord.String);
  const allSeams = [
    ...coverageSeamsReportOps.seamsFromConfig(config),
    ...input.seams,
  ];
  const parsedCache = new Map<
    string,
    R.Result<ReadonlyArray<CoverageDiscoveredExport>, string>
  >();
  const exportsFor = (file: string) => {
    const hit = parsedCache.get(file);
    if (hit !== undefined) return hit;
    const source = input.files.get(file) ?? "";
    const next = extractExportsForFile({ file, source });
    parsedCache.set(file, next);
    return next;
  };
  const boundaryNames = A.sort(Rec.keys(config.boundaries), Ord.String);
  const scannedSet = new Set<string>();
  const results: Array<CoverageBoundaryResult> = [];
  const groups: Array<CoverageGroupSummary> = [];
  const issues: Array<CoverageIssue> = [];

  for (const boundary of boundaryNames) {
    const rule = config.boundaries[boundary];
    if (rule === undefined) continue;
    const minSeams = rule.minSeams ?? 1;
    const requiredKinds = A.sort(
      A.dedupe(rule.requiredSeamKinds ?? []),
      Ord.String
    );
    const allowedKinds = new Set<CoverageExportKind>(
      rule.exportKinds ?? DEFAULT_COVERAGE_EXPORT_KINDS
    );
    const seamMatch = rule.seamMatch ?? "file-or-symbol";
    const includeHitFiles = new Set<string>();
    const excludeGlobs = rule.exclude ?? [];
    let groupHasIssue = false;

    for (const glob of rule.include) {
      let matched = 0;
      for (const file of allFiles) {
        if (!C.matchesSourceGlob({ glob, file })) continue;
        if (
          A.some(excludeGlobs, (ex) => C.matchesSourceGlob({ glob: ex, file }))
        )
          continue;
        includeHitFiles.add(file);
        matched += 1;
      }
      if (matched === 0 && rule.allowEmptyFiles !== true) {
        groupHasIssue = true;
        issues.push({
          code: "empty-glob",
          boundary,
          message: `Include glob "${glob}" matched 0 files in boundary "${boundary}"`,
        });
      }
    }

    const matchedFiles = A.sort([...includeHitFiles], Ord.String);
    let groupTotal = 0;
    let groupCovered = 0;

    for (const file of matchedFiles) {
      scannedSet.add(file);
      const exRes = exportsFor(file);
      if (R.isFailure(exRes)) {
        groupHasIssue = true;
        issues.push({
          code: "parse-error",
          boundary,
          file,
          message: exRes.failure,
        });
        continue;
      }
      const matchedExports = A.filter(
        exRes.success,
        (exp) =>
          matchesExportKinds(allowedKinds, exp) &&
          coverageSchemaOps.matchesAnySymbolPattern(
            rule.symbolPatterns,
            exp.symbol
          )
      );
      for (const exp of matchedExports) {
        groupTotal += 1;
        const seamKeys = new Set<string>();
        const seamKinds = new Set<string>();
        for (const s of allSeams) {
          if (s.boundary !== undefined && s.boundary !== boundary) continue;
          if (s.file !== exp.file) continue;
          if (s.symbol !== undefined) {
            if (s.symbol !== exp.symbol) continue;
          } else if (seamMatch === "symbol-only") {
            continue;
          }
          seamKeys.add(`${s.kind}:${s.id}`);
          seamKinds.add(s.kind);
        }
        const matchedSeams = A.sort([...seamKeys], Ord.String);
        const matchedSeamKinds = A.sort([...seamKinds], Ord.String);
        const missingSeamKinds = A.filter(
          requiredKinds,
          (k) => !seamKinds.has(k)
        );
        const seamCount = matchedSeams.length;
        const covered = seamCount >= minSeams && missingSeamKinds.length === 0;
        if (covered) groupCovered += 1;
        else {
          groupHasIssue = true;
          if (seamCount < minSeams) {
            issues.push({
              code: "uncovered-boundary",
              boundary,
              file: exp.file,
              symbol: exp.symbol,
              line: exp.line,
              message: `Boundary ${boundary} ${exp.file}:${String(exp.line)} ${exp.symbol} has ${String(seamCount)} seam(s), requires at least ${String(minSeams)}`,
            });
          }
          if (missingSeamKinds.length > 0) {
            issues.push({
              code: "missing-seam-kind",
              boundary,
              file: exp.file,
              symbol: exp.symbol,
              line: exp.line,
              message: `Boundary ${boundary} ${exp.file}:${String(exp.line)} ${exp.symbol} is missing required seam kind(s): ${A.join(missingSeamKinds, ", ")}`,
            });
          }
        }
        results.push({
          boundary,
          file: exp.file,
          symbol: exp.symbol,
          kind: exp.kind,
          line: exp.line,
          seamCount,
          minSeams,
          matchedSeams,
          matchedSeamKinds,
          missingSeamKinds,
          status: covered ? "covered" : "uncovered",
        });
      }
    }

    if (groupTotal === 0 && rule.allowEmptySymbols !== true) {
      groupHasIssue = true;
      issues.push({
        code: "empty-boundary",
        boundary,
        message: `Boundary "${boundary}" matched 0 exported symbols`,
      });
    }

    groups.push({
      boundary,
      matchedFiles: matchedFiles.length,
      totalBoundaries: groupTotal,
      coveredBoundaries: groupCovered,
      uncoveredBoundaries: groupTotal - groupCovered,
      minSeams,
      ok: !groupHasIssue && groupCovered === groupTotal,
    });
  }

  const sortedResults = A.sort(results, coverageSchemaOps.byResult);
  const blindSpots = A.filter(sortedResults, (r) => r.status === "uncovered");
  const sortedIssues = A.sort(issues, coverageSchemaOps.byIssue);
  const totalBoundaries = sortedResults.length;
  const coveredBoundaries = totalBoundaries - blindSpots.length;
  const uncoveredBoundaries = blindSpots.length;
  const ok = sortedIssues.length === 0 && uncoveredBoundaries === 0;
  const body = {
    schemaVersion: COVERAGE_SCHEMA_VERSION,
    ok,
    config: input.configPath,
    specs: input.specsPath,
    seamManifest: input.seamManifestPath,
    scannedFiles: scannedSet.size,
    totalBoundaries,
    coveredBoundaries,
    uncoveredBoundaries,
    groups,
    boundaries: sortedResults,
    blindSpots,
    issues: sortedIssues,
  };
  return {
    tool: "proofseam",
    command: "coverage",
    ...body,
    verdictDigest: computeCoverageVerdictDigest(body),
  };
};
