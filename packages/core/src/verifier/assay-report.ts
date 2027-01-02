import * as Arr from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";

export const VacuityVerdict = S.Literals(["sound", "vacuous", "inconclusive"]);
export type VacuityVerdict = typeof VacuityVerdict.Type;

export const AssayReport = S.Struct({
  target: C.WellFormedString,
  verdict: VacuityVerdict,
  total: S.Int,
  killed: S.Int,
  holes: S.Int,
  untested: S.Int,
  equivalent: S.Int,
  timedOut: S.Int,
  stillborn: S.Int,
  holeMessages: S.Array(S.String),
  warnings: S.Array(S.String),
});
export type AssayReport = typeof AssayReport.Type;

const EmissionReport = S.Struct({
  entry: C.WellFormedString,
  seed: S.Int,
  artifactDigest: C.Sha256Digest,
  outputDigest: C.Sha256Digest,
});
export type EmissionReport = typeof EmissionReport.Type;

export const ModuleAssayReport = S.Struct({
  moduleName: C.WellFormedString,
  specHash: C.Sha256Digest,
  reports: S.Array(AssayReport),
  emission: S.optionalKey(EmissionReport),
});
export type ModuleAssayReport = typeof ModuleAssayReport.Type;

const ASSAY_SUMMARY_RE =
  /^(\d+)\s+mutants?:\s+(\d+)\s+killed,\s+(\d+)\s+holes?,\s+(\d+)\s+untested,\s+(\d+)\s+equivalent,\s+(\d+)\s+timed\s+out,\s+(\d+)\s+stillborn$/u;
const ASSAY_HOLE_RE = /\b(?:error|warning):\s+hole:\s+(.+)$/iu;
const ASSAY_WARN_RE = /\bwarning:\s*(?!hole:)(.*)$/iu;
const ASSAY_OTHER_ERR_RE = /\berror:\s*(?!hole:)(.*)$/iu;

const inconclusiveAssay = (
  target: string,
  holeMessages: ReadonlyArray<string> = [],
  warnings: ReadonlyArray<string> = []
): AssayReport => ({
  target,
  verdict: holeMessages.length > 0 ? "vacuous" : "inconclusive",
  total: 0,
  killed: 0,
  holes: holeMessages.length,
  untested: 0,
  equivalent: 0,
  timedOut: 0,
  stillborn: 0,
  holeMessages,
  warnings,
});

const collectMatches = (
  lines: ReadonlyArray<string>,
  re: RegExp
): ReadonlyArray<string> =>
  Arr.flatMap(lines, (line) => {
    const match = re.exec(line);
    if (match === null) return [];
    const captured = Str.trim(match[1] ?? "");
    return [captured === "" ? line : captured];
  });

export const parseAssayOutput = ({
  target,
  output,
}: {
  readonly target: string;
  readonly output: string;
}): AssayReport => {
  const lines = Arr.map(Str.split(output, "\n"), (line) => Str.trim(line));
  const holeMessages = collectMatches(lines, ASSAY_HOLE_RE);
  const warnings = [
    ...collectMatches(lines, ASSAY_WARN_RE),
    ...collectMatches(lines, ASSAY_OTHER_ERR_RE),
  ];
  const summaries = Arr.flatMap(lines, (line) => {
    const match = ASSAY_SUMMARY_RE.exec(line);
    return match === null ? [] : [match];
  });
  const [summary] = summaries;
  if (summary === undefined || summaries.length !== 1)
    return inconclusiveAssay(target, holeMessages, warnings);
  const total = Number(summary[1]);
  const killed = Number(summary[2]);
  const holes = Number(summary[3]);
  const untested = Number(summary[4]);
  const equivalent = Number(summary[5]);
  const timedOut = Number(summary[6]);
  const stillborn = Number(summary[7]);
  const sum = killed + holes + untested + equivalent + timedOut + stillborn;
  if (!Number.isSafeInteger(total) || total <= 0 || sum !== total)
    return inconclusiveAssay(target, holeMessages, warnings);
  let verdict: VacuityVerdict = "sound";
  if (holes > 0 || holeMessages.length > 0) verdict = "vacuous";
  else if (untested > 0 || timedOut > 0 || killed === 0 || warnings.length > 0)
    verdict = "inconclusive";
  return {
    target,
    verdict,
    total,
    killed,
    holes,
    untested,
    equivalent,
    timedOut,
    stillborn,
    holeMessages,
    warnings,
  };
};

const isSoundAssayReport = (r: AssayReport): boolean => {
  const counts = [
    r.total,
    r.killed,
    r.holes,
    r.untested,
    r.equivalent,
    r.timedOut,
    r.stillborn,
  ];
  if (!Arr.every(counts, (n) => Number.isSafeInteger(n) && n >= 0))
    return false;
  const sum =
    r.killed + r.holes + r.untested + r.equivalent + r.timedOut + r.stillborn;
  return (
    r.total > 0 &&
    sum === r.total &&
    r.verdict === "sound" &&
    r.holes === 0 &&
    r.holeMessages.length === 0 &&
    r.untested === 0 &&
    r.timedOut === 0 &&
    r.killed > 0 &&
    r.warnings.length === 0
  );
};

export const assayGatePassed = (reports: ReadonlyArray<AssayReport>): boolean =>
  reports.length > 0 && Arr.every(reports, isSoundAssayReport);

export const finalizeProbeReport = ({
  target,
  out,
  err,
  code,
}: {
  readonly target: string;
  readonly out: string;
  readonly err: string;
  readonly code: number;
}): AssayReport => {
  const combined = `${out}\n${err}`;
  const baseReport = parseAssayOutput({ target, output: combined });
  const extraStderr = Arr.filter(
    Arr.map(Str.split(err, "\n"), (l) => Str.trim(l)),
    (l) =>
      l !== "" &&
      !ASSAY_HOLE_RE.test(l) &&
      !ASSAY_WARN_RE.test(l) &&
      !ASSAY_OTHER_ERR_RE.test(l) &&
      !ASSAY_SUMMARY_RE.test(l)
  );
  const withStderr: AssayReport =
    extraStderr.length === 0
      ? baseReport
      : {
          ...baseReport,
          warnings: [...baseReport.warnings, ...extraStderr],
          verdict:
            baseReport.verdict === "vacuous" ? "vacuous" : "inconclusive",
        };
  if (code !== 0 && withStderr.verdict === "sound")
    return { ...withStderr, verdict: "inconclusive" };
  return withStderr;
};
