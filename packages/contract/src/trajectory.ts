import * as Arr from "effect/Array";
import * as DateTime from "effect/DateTime";
import * as Option from "effect/Option";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { MAX_CEGIS_ROUNDS, ProbeId } from "./receipt.ts";
import { WellFormedString, WellFormedText } from "./text.ts";

const NE = WellFormedString;
const ge = (n: number) => S.Int.check(S.isGreaterThanOrEqualTo(n));
const isIsoUtc = (s: string): boolean => {
  if (!Str.endsWith("Z")(s)) return false;
  const parsed = DateTime.make(s);
  if (Option.isNone(parsed)) return false;
  const iso = DateTime.formatIso(parsed.value);
  const base = Str.slice(0, 19)(iso);
  return (
    s === `${base}Z` ||
    s === iso ||
    (Str.startsWith(`${base}.`)(s) && /^\.\d+Z$/u.test(Str.slice(19)(s)))
  );
};
export const TrajectoryId = NE.pipe(S.brand("TrajectoryId"));
export const TrajectoryRunId = NE.pipe(S.brand("RunId"));
const Round = S.Struct({
  round: ge(1),
  probeId: ProbeId,
  chosenOutcomeJson: NE,
  candidatesBefore: ge(2),
  candidatesAfter: ge(1),
  compilerDiagnostics: S.Array(WellFormedText),
}).check(S.makeFilter((r) => r.candidatesAfter < r.candidatesBefore || "n"));
export const CegisTrajectoryRecord = S.Struct({
  schemaVersion: S.Literal("trajectory/1"),
  trajectoryId: TrajectoryId,
  runId: TrajectoryRunId,
  moduleName: NE,
  promptHash: NE,
  initialCandidates: ge(1),
  rounds: S.Array(Round).check(S.isMaxLength(MAX_CEGIS_ROUNDS)),
  outcome: S.Literals(["sealed", "exhausted", "rejected"]),
  sealedSpecHash: S.NullOr(NE),
  vacuousFiltered: ge(0),
  tcbLoc: ge(0),
  recordedAtIso: NE.check(
    S.makeFilter((s) => isIsoUtc(s) || "invalid ISO UTC timestamp")
  ),
}).check(
  S.makeFilter((t) => {
    const rs = t.rounds;
    const cap = (i: number) =>
      rs[i - 1]?.candidatesAfter ?? t.initialCandidates;
    const last = cap(rs.length);
    const ok =
      (t.outcome === "sealed") === (t.sealedSpecHash !== null) &&
      (t.outcome !== "sealed" || last === 1) &&
      (t.outcome !== "exhausted" || last > 1) &&
      Arr.every(
        rs,
        (r, i) => r.round === i + 1 && r.candidatesBefore <= cap(i)
      );
    return ok || "invalid trajectory";
  })
);
export type CegisTrajectoryRecord = typeof CegisTrajectoryRecord.Type;
