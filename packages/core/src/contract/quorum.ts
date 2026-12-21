import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as S from "effect/Schema";

import {
  Nat,
  Sha256Digest as H,
  WellFormedString as NE,
  decodeStrict,
  isUnique,
  kit,
} from "./text.ts";

const { Struct: St, Array: A, Literals: Lit } = S;
export const QuorumCheckerVerdict = Lit([
  "accept",
  "reject",
  "timeout",
  "error",
]);
export type QuorumCheckerVerdict = typeof QuorumCheckerVerdict.Type;
const LayerV = Lit(["passed", "failed", "missing"]);
const Outcome = Lit(["proven", "rejected", "disagreement", "inconclusive"]);
type QuorumOutcome = typeof Outcome.Type;
export const QuorumCheckerResult = St({
  kernelId: NE,
  verdict: QuorumCheckerVerdict,
});
export type QuorumCheckerResult = typeof QuorumCheckerResult.Type;
type Results = ReadonlyArray<QuorumCheckerResult>;
type Req = ReadonlyArray<string>;
const hasResult = (rs: Results, k: string, v: QuorumCheckerVerdict) =>
  Arr.some(rs, (r) => r.kernelId === k && r.verdict === v);
const hasVote = (req: Req, rs: Results, v: QuorumCheckerVerdict) =>
  Arr.some(req, (c) => hasResult(rs, c, v));
const unanimous = (required: Req, results: Results) =>
  required.length > 0 &&
  Arr.every(
    required,
    (c) =>
      hasResult(results, c, "accept") &&
      !hasResult(results, c, "reject") &&
      !hasResult(results, c, "timeout") &&
      !hasResult(results, c, "error")
  );
export const evalQuorum: {
  (results: Results): (required: Req) => QuorumOutcome;
  (required: Req, results: Results): QuorumOutcome;
} = dual(2, (required: Req, results: Results): QuorumOutcome => {
  if (hasVote(required, results, "reject"))
    return hasVote(required, results, "accept") ? "disagreement" : "rejected";
  return unanimous(required, results) ? "proven" : "inconclusive";
});
export const QuorumKernelSpec = St({
  kernelId: NE,
  kernelFamily: NE,
  toolchain: NE,
});
export type QuorumKernelSpec = typeof QuorumKernelSpec.Type;
const Policy = St({
  allowedKernels: A(QuorumKernelSpec),
  minDistinctKernels: Nat,
});
export const KernelAttestation = St({
  kernelId: NE,
  verdict: QuorumCheckerVerdict,
  specHash: H,
  toolchain: NE,
});
export type KernelAttestation = typeof KernelAttestation.Type;
export const KernelQuorumInput = St({
  specHash: H,
  policy: Policy,
  layers: St({
    primary: LayerV,
    vacuity: LayerV,
    mutantScore: S.NullOr(Nat),
    mutantFloor: Nat,
  }),
  attestations: A(KernelAttestation),
});
export type KernelQuorumInput = typeof KernelQuorumInput.Type;
export const decodeKernelQuorumInput = decodeStrict(KernelQuorumInput);
const CHECKS = [
  "primary-layer",
  "vacuity-layer",
  "mutant-floor",
  "independent-kernels",
  "known-kernels",
  "unique-attestations",
  "spec-binding",
  "toolchain-pin",
  "unanimous-accept",
] as const;
type CheckId = (typeof CHECKS)[number];
export const QuorumVerdict = St({
  verdict: Outcome,
  accepted: S.Boolean,
  refusals: A(St({ check: Lit(CHECKS), reason: S.String })),
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.refusals.length === 0) &&
    v.accepted === (v.verdict === "proven")
      ? undefined
      : "accepted iff no refusals iff proven"
  )
);
export type QuorumVerdict = typeof QuorumVerdict.Type;
const off = (label: string, xs: ReadonlyArray<string>) =>
  xs.length === 0 ? undefined : `${label} ${Arr.join(Arr.dedupe(xs), ",")}`;
const ids = (xs: ReadonlyArray<{ readonly kernelId: string }>) =>
  Arr.map(xs, (x) => x.kernelId);
const specFor = (p: typeof Policy.Type, k: string) =>
  Arr.findFirst(p.allowedKernels, (s) => s.kernelId === k);
const layerErr = (n: string, v: typeof LayerV.Type) =>
  v === "passed" ? undefined : `${n} ${v}`;
const failures: Record<CheckId, (q: KernelQuorumInput) => string | undefined> =
  {
    "primary-layer": (q) => layerErr("primary", q.layers.primary),
    "vacuity-layer": (q) => layerErr("vacuity", q.layers.vacuity),
    "mutant-floor": (q) => {
      const score = q.layers.mutantScore;
      if (score === null) return "missing mutant score";
      return q.layers.mutantFloor <= score
        ? undefined
        : "mutant score below floor";
    },
    "independent-kernels": ({ policy: p }) => {
      const specs = p.allowedKernels;
      const ks = ids(specs);
      if (!isUnique(ks)) return "duplicate kernel ids in policy";
      if (ks.length < p.minDistinctKernels)
        return `distinct kernels ${String(ks.length)} below ${String(p.minDistinctKernels)}`;
      return Arr.some(specs, (a) =>
        Arr.some(
          specs,
          (b) => a.kernelId !== b.kernelId && a.kernelFamily !== b.kernelFamily
        )
      )
        ? undefined
        : "no two distinct kernel families";
    },
    "known-kernels": (q) =>
      off(
        "unknown kernels",
        Arr.filter(
          ids(q.attestations),
          (k) => specFor(q.policy, k)._tag === "None"
        )
      ),
    "unique-attestations": (q) => {
      const seen = new Set<string>();
      return off(
        "duplicate attestations",
        Arr.filter(ids(q.attestations), (k) => {
          const dup = seen.has(k);
          seen.add(k);
          return dup;
        })
      );
    },
    "spec-binding": (q) =>
      off(
        "spec hash mismatch",
        ids(Arr.filter(q.attestations, (a) => a.specHash !== q.specHash))
      ),
    "toolchain-pin": (q) =>
      off(
        "toolchain mismatch",
        ids(
          Arr.filter(q.attestations, (a) => {
            const spec = specFor(q.policy, a.kernelId);
            return spec._tag === "Some" && spec.value.toolchain !== a.toolchain;
          })
        )
      ),
    "unanimous-accept": (q) => {
      const o = evalQuorum(ids(q.policy.allowedKernels), q.attestations);
      return o === "proven" ? undefined : `quorum ${o}`;
    },
  };
export const evaluateKernelQuorum = (
  input: KernelQuorumInput
): QuorumVerdict => {
  const refusals = kit.refusals(CHECKS, (c) => failures[c](input));
  const gated = Arr.some(refusals, (r) => r.check !== "unanimous-accept");
  return {
    verdict: gated
      ? "inconclusive"
      : evalQuorum(ids(input.policy.allowedKernels), input.attestations),
    accepted: refusals.length === 0,
    refusals,
  };
};
