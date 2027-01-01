import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import {
  COVERAGE_SCHEMA_VERSION,
  CoverageBoundaryResult,
  type CoverageConfig,
  CoverageGroupSummary,
  CoverageIssue,
  type CoverageReport,
  type CoverageSeamRef,
  coverageSchemaOps,
} from "./schemas.ts";

const parseSpecsEntries = (
  root: unknown
): R.Result<ReadonlyArray<CoverageSeamRef>, string> => {
  if (!coverageSchemaOps.isRec(root))
    return R.fail("Invalid specs.json: expected JSON object");
  const out: Array<CoverageSeamRef> = [];
  const readSection = (
    sectionName: "mbt" | "specs",
    kind: "mbt" | "formal-spec"
  ): R.Result<void, string> => {
    const section = root[sectionName];
    if (section === undefined) return R.succeed(undefined);
    if (!coverageSchemaOps.isRec(section))
      return R.fail(`Invalid specs.json: ${sectionName} must be an object`);
    for (const [key, entry] of Rec.toEntries(section)) {
      if (!coverageSchemaOps.isValidTextField(key))
        return R.fail(
          `Invalid specs.json: ${sectionName} key must be non-blank without NUL`
        );
      if (!coverageSchemaOps.isRec(entry))
        return R.fail(
          `Invalid specs.json: ${sectionName} entry "${key}" must be an object`
        );
      const covers = entry["covers"];
      if (!A.isArray(covers))
        return R.fail(
          `Invalid specs.json: ${sectionName} entry "${key}" must declare covers array`
        );
      for (let idx = 0; idx < covers.length; idx += 1) {
        const file = covers[idx];
        if (
          !coverageSchemaOps.isValidTextField(file) ||
          !coverageSchemaOps.isConfinedPath(file)
        )
          return R.fail(
            `Invalid specs.json: ${sectionName} entry "${key}" covers[${String(idx)}] must be a valid confined path`
          );
        out.push({
          id: key,
          kind,
          file: coverageSchemaOps.normalizeRepoFile(file),
        });
      }
    }
    return R.succeed(undefined);
  };
  const mbtRes = readSection("mbt", "mbt");
  if (R.isFailure(mbtRes)) return R.fail(mbtRes.failure);
  const specsRes = readSection("specs", "formal-spec");
  if (R.isFailure(specsRes)) return R.fail(specsRes.failure);
  return R.succeed(out);
};

const parseManifestEntries = (
  root: unknown
): R.Result<ReadonlyArray<CoverageSeamRef>, string> => {
  if (!coverageSchemaOps.isRec(root))
    return R.fail("Invalid seam manifest: expected JSON object");
  if (
    root["manifest"] !== undefined &&
    !coverageSchemaOps.isRec(root["manifest"])
  )
    return R.fail("Invalid seam manifest: manifest must be an object");
  const manifestObj = coverageSchemaOps.isRec(root["manifest"])
    ? root["manifest"]
    : root;
  const seams = manifestObj["seams"];
  if (!A.isArray(seams))
    return R.fail("Invalid seam manifest: expected seams array");
  const out: Array<CoverageSeamRef> = [];
  for (let idx = 0; idx < seams.length; idx += 1) {
    const entry = seams[idx];
    if (!coverageSchemaOps.isRec(entry))
      return R.fail(
        `Invalid seam manifest: seams[${String(idx)}] must be an object`
      );
    const id = entry["id"];
    if (!coverageSchemaOps.isValidTextField(id))
      return R.fail(
        `Invalid seam manifest: seams[${String(idx)}].id must be non-blank without NUL`
      );
    const entrypoints = entry["entrypoints"];
    if (entrypoints !== undefined) {
      if (!A.isArray(entrypoints))
        return R.fail(
          `Invalid seam manifest: seams[${String(idx)}].entrypoints must be an array`
        );
      for (let epIdx = 0; epIdx < entrypoints.length; epIdx += 1) {
        const ep = entrypoints[epIdx];
        if (!coverageSchemaOps.isRec(ep))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].entrypoints[${String(epIdx)}] must be an object`
          );
        const file = ep["file"];
        const symbol = ep["symbol"];
        if (
          !coverageSchemaOps.isValidTextField(file) ||
          !coverageSchemaOps.isConfinedPath(file)
        )
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].entrypoints[${String(epIdx)}].file must be a valid confined path`
          );
        if (!coverageSchemaOps.isValidTextField(symbol))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].entrypoints[${String(epIdx)}].symbol must be non-blank without NUL`
          );
        out.push({
          id,
          kind: "seam-manifest",
          file: coverageSchemaOps.normalizeRepoFile(file),
          symbol,
        });
      }
    }
    const parity = entry["parity"];
    if (parity !== undefined) {
      if (!A.isArray(parity))
        return R.fail(
          `Invalid seam manifest: seams[${String(idx)}].parity must be an array`
        );
      for (let pIdx = 0; pIdx < parity.length; pIdx += 1) {
        const p = parity[pIdx];
        if (!coverageSchemaOps.isRec(p))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}] must be an object`
          );
        const stream = p["stream"];
        const rustFile = p["rustFile"];
        const tsFile = p["tsFile"];
        if (!coverageSchemaOps.isValidTextField(stream))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}].stream must be non-blank without NUL`
          );
        if (
          !coverageSchemaOps.isValidTextField(rustFile) ||
          !coverageSchemaOps.isConfinedPath(rustFile)
        )
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}].rustFile must be a valid confined path`
          );
        if (
          !coverageSchemaOps.isValidTextField(tsFile) ||
          !coverageSchemaOps.isConfinedPath(tsFile)
        )
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}].tsFile must be a valid confined path`
          );
        out.push({
          id,
          kind: "seam-manifest",
          file: coverageSchemaOps.normalizeRepoFile(rustFile),
        });
        out.push({
          id,
          kind: "seam-manifest",
          file: coverageSchemaOps.normalizeRepoFile(tsFile),
        });
      }
    }
  }
  return R.succeed(out);
};

const seamsFromConfig = (
  config: CoverageConfig
): ReadonlyArray<CoverageSeamRef> =>
  A.map(config.seams ?? [], (s) => ({
    id: s.id,
    kind: s.kind ?? "explicit",
    ...(s.boundary === undefined ? {} : { boundary: s.boundary }),
    file: coverageSchemaOps.normalizeRepoFile(s.file),
    ...(s.symbol === undefined ? {} : { symbol: s.symbol }),
  }));

const encReportBody = S.encodeSync(
  S.fromJsonString(
    S.Struct({
      schemaVersion: S.Literal(COVERAGE_SCHEMA_VERSION),
      ok: S.Boolean,
      config: S.NullOr(S.String),
      specs: S.NullOr(S.String),
      seamManifest: S.NullOr(S.String),
      scannedFiles: S.Int,
      totalBoundaries: S.Int,
      coveredBoundaries: S.Int,
      uncoveredBoundaries: S.Int,
      groups: S.Array(CoverageGroupSummary),
      boundaries: S.Array(CoverageBoundaryResult),
      blindSpots: S.Array(CoverageBoundaryResult),
      issues: S.Array(CoverageIssue),
    })
  )
);

const computeCoverageVerdictDigest = (
  body: Omit<CoverageReport, "tool" | "command" | "verdictDigest">
): C.Sha256Digest => C.sha256Digest(encReportBody(body));

const renderCoverageReport = (report: CoverageReport): string => {
  const head = `proofseam coverage: ${report.ok ? "PASS" : "FAIL"} | boundaries ${String(report.coveredBoundaries)}/${String(report.totalBoundaries)} covered | blind spots ${String(report.uncoveredBoundaries)} | ${report.verdictDigest}`;
  const lines: Array<string> = [head];
  for (const g of report.groups) {
    lines.push(
      `  ${g.boundary}: ${g.ok ? "PASS" : "FAIL"} (${String(g.coveredBoundaries)}/${String(g.totalBoundaries)} covered across ${String(g.matchedFiles)} file(s), minSeams=${String(g.minSeams)})`
    );
  }
  for (const spot of report.blindSpots) {
    const missing =
      spot.missingSeamKinds.length === 0
        ? ""
        : ` [missing kinds: ${A.join(spot.missingSeamKinds, ", ")}]`;
    lines.push(
      `  BLIND_SPOT [${spot.boundary}] ${spot.file}:${String(spot.line)} ${spot.symbol} (${spot.kind}): ${String(spot.seamCount)}/${String(spot.minSeams)} seam(s)${missing}`
    );
  }
  for (const issue of report.issues) {
    if (
      issue.code === "uncovered-boundary" ||
      issue.code === "missing-seam-kind"
    )
      continue;
    const loc =
      issue.file === undefined
        ? ""
        : ` ${issue.file}${issue.line === undefined ? "" : `:${String(issue.line)}`}`;
    lines.push(
      `  ${Str.toUpperCase(issue.code)} [${issue.boundary}]${loc}: ${issue.message}`
    );
  }
  return A.join(lines, "\n");
};

export const coverageSeamsReportOps = {
  computeCoverageVerdictDigest,
  parseManifestEntries,
  parseSpecsEntries,
  renderCoverageReport,
  seamsFromConfig,
};
