import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import type * as Effect from "effect/Effect";
import type * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import { meetsPercent } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { CandidateId, CounterexampleProbe } from "./receipt.ts";
import { WellFormedString } from "./text.ts";

const Str = WellFormedString;
const NonNeg = S.Int.check(S.isGreaterThanOrEqualTo(0));
export const VacuityReport = S.Struct({
  candidateId: CandidateId,
  preAndPostSat: S.Boolean,
  preAndNotPostSat: S.Boolean,
  mutantsTotal: NonNeg,
  mutantsKilled: NonNeg,
}).check(S.makeFilter((r) => r.mutantsKilled <= r.mutantsTotal || "bad"));
export type VacuityReport = typeof VacuityReport.Type;
const MIN_KILL_PERCENT = 90;
export const isNonVacuous = (r: VacuityReport): boolean =>
  r.preAndPostSat &&
  r.preAndNotPostSat &&
  Number.isSafeInteger(r.mutantsTotal) &&
  Number.isSafeInteger(r.mutantsKilled) &&
  r.mutantsTotal > 0 &&
  r.mutantsKilled >= 0 &&
  r.mutantsKilled <= r.mutantsTotal &&
  meetsPercent(r.mutantsKilled, r.mutantsTotal, MIN_KILL_PERCENT);
export const CegisCandidate = S.Struct({
  candidateId: CandidateId,
  specHash: Str,
  leanSource: Str,
  vacuity: VacuityReport,
  eliminated: S.Boolean,
}).check(S.makeFilter((c) => c.vacuity.candidateId === c.candidateId || "id"));
export type CegisCandidate = typeof CegisCandidate.Type;
export const ProbePartition = S.Struct({
  probe: CounterexampleProbe,
  buckets: S.NonEmptyArray(
    S.Struct({ outcomeJson: Str, candidateIds: S.NonEmptyArray(CandidateId) })
  ),
}).check(
  S.makeFilter((p) => {
    const exp = new Set<string>(p.probe.candidateIds);
    const ids = Arr.flatMap(p.buckets, (b) => b.candidateIds);
    const outs = new Set(Arr.map(p.buckets, (b) => b.outcomeJson));
    return (
      (outs.size === p.buckets.length &&
        exp.size === p.probe.candidateIds.length &&
        ids.length === exp.size &&
        new Set<string>(ids).size === exp.size &&
        Arr.every(ids, (id) => exp.has(id))) ||
      "invalid partition"
    );
  })
);
export type ProbePartition = typeof ProbePartition.Type;
const probeOrder = Order.mapInput(
  Order.Tuple([Order.Number, Order.Number, Order.String]),
  (p: ProbePartition) => {
    const ns = Arr.map(p.buckets, (b) => b.candidateIds.length);
    const sq = Arr.reduce(ns, 0, (a, n) => a + n * n);
    return [
      Arr.reduce(ns, 0, (a, n) => (a > n ? a : n)),
      sq,
      p.probe.probeId,
    ] as const;
  }
);
export const selectBestProbe = (
  ps: ReadonlyArray<ProbePartition>
): Option.Option<ProbePartition> => {
  const max = Math.max(0, ...Arr.map(ps, (p) => p.probe.candidateIds.length));
  const ok = (p: ProbePartition) =>
    p.buckets.length >= 2 && p.probe.candidateIds.length === max;
  return Arr.head(Arr.sort(Arr.filter(ps, ok), probeOrder));
};

const Pos = S.Int.check(S.isGreaterThan(0));
const NEA = S.NonEmptyArray;
const UA = S.Literal("untrusted-ai");
const SK = [
  "candidate-proposer",
  "vacuity-filter",
  "probe-synthesizer",
] as const;
export class AiScaffoldSlotError extends S.TaggedError<
  AiScaffoldSlotError,
  { readonly brand: unique symbol }
>()("AiScaffoldSlotError", { slot: S.Literals(SK), message: Str }) {}
type E = AiScaffoldSlotError;
type Svc<K extends string, I extends S.Top, O extends S.Top> = {
  readonly provenance: "untrusted-ai";
} & { readonly [P in K]: (r: I["Type"]) => Effect.Effect<O["Type"], E> };
const req = <F extends S.Struct.Fields>(f: F) =>
  S.Struct({ moduleName: Str, ...f });
const res = <F extends S.Struct.Fields>(f: F) =>
  S.Struct({ provenance: UA, ...f });
const PC = res({
  candidateId: CandidateId,
  specHash: Sha256Digest,
  leanSource: Str,
});
const P1 = req({
  promptHash: Sha256Digest,
  specificationContext: Str,
  maxCandidates: Pos,
});
const P2 = res({ candidates: NEA(PC) });
const V1 = req({ candidates: NEA(PC) });
const V2 = res({ reports: NEA(VacuityReport) });
const S1 = req({ candidates: NEA(CegisCandidate), maxProbes: Pos });
const S2 = res({ partitions: S.Array(ProbePartition) });
export {
  PC as ProposedCandidate,
  P1 as ProposeCandidatesRequest,
  P2 as ProposeCandidatesResponse,
  V1 as VacuityFilterRequest,
  V2 as VacuityFilterResponse,
  S1 as SynthesizeProbesRequest,
  S2 as SynthesizeProbesResponse,
};
export class CandidateProposer extends Context.Service<
  CandidateProposer,
  Svc<"propose", typeof P1, typeof P2>
>()("@proofseam/contract/cegis/CandidateProposer") {}
export class VacuityFilter extends Context.Service<
  VacuityFilter,
  Svc<"evaluate", typeof V1, typeof V2>
>()("@proofseam/contract/cegis/VacuityFilter") {}
export class ProbeSynthesizer extends Context.Service<
  ProbeSynthesizer,
  Svc<"synthesize", typeof S1, typeof S2>
>()("@proofseam/contract/cegis/ProbeSynthesizer") {}
