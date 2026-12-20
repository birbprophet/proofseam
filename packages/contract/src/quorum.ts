import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Option from "effect/Option";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { Sha256Digest, sha256Digest } from "./merkle.ts";
import { WellFormedString, WellFormedText } from "./text.ts";
import { lengthFrame } from "./transcript.ts";

const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));

export const QuorumCheckerVerdict = S.Literals([
  "accept",
  "reject",
  "timeout",
  "error",
]);
export type QuorumCheckerVerdict = typeof QuorumCheckerVerdict.Type;

export const QuorumLayerVerdict = S.Literals(["passed", "failed", "missing"]);
export type QuorumLayerVerdict = typeof QuorumLayerVerdict.Type;

export const QuorumOutcome = S.Literals([
  "proven",
  "rejected",
  "disagreement",
  "inconclusive",
]);
export type QuorumOutcome = typeof QuorumOutcome.Type;

export const QuorumCheckerResult = S.Struct({
  kernelId: WellFormedString,
  verdict: QuorumCheckerVerdict,
});
export type QuorumCheckerResult = typeof QuorumCheckerResult.Type;

const hasResult = (
  results: ReadonlyArray<QuorumCheckerResult>,
  kernelId: string,
  verdict: QuorumCheckerVerdict
) => Arr.some(results, (r) => r.kernelId === kernelId && r.verdict === verdict);

const hasVote = (
  required: ReadonlyArray<string>,
  results: ReadonlyArray<QuorumCheckerResult>,
  verdict: QuorumCheckerVerdict
) => Arr.some(required, (c) => hasResult(results, c, verdict));

type Results = ReadonlyArray<QuorumCheckerResult>;
type Required = ReadonlyArray<string>;

export const isUnanimous: {
  (results: Results): (required: Required) => boolean;
  (required: Required, results: Results): boolean;
} = dual(
  2,
  (required: Required, results: Results): boolean =>
    required.length > 0 &&
    Arr.every(
      required,
      (c) =>
        hasResult(results, c, "accept") &&
        !hasResult(results, c, "reject") &&
        !hasResult(results, c, "timeout") &&
        !hasResult(results, c, "error")
    )
);

export const evalQuorum: {
  (results: Results): (required: Required) => QuorumOutcome;
  (required: Required, results: Results): QuorumOutcome;
} = dual(2, (required: Required, results: Results): QuorumOutcome => {
  if (hasVote(required, results, "reject"))
    return hasVote(required, results, "accept") ? "disagreement" : "rejected";
  return isUnanimous(required, results) ? "proven" : "inconclusive";
});

export const QuorumKernelSpec = S.Struct({
  kernelId: WellFormedString,
  kernelFamily: WellFormedString,
  toolchain: WellFormedString,
});
export type QuorumKernelSpec = typeof QuorumKernelSpec.Type;

export const QuorumPolicy = S.Struct({
  allowedKernels: S.Array(QuorumKernelSpec),
  minDistinctKernels: Nat,
});
export type QuorumPolicy = typeof QuorumPolicy.Type;

export const QuorumLayerChecks = S.Struct({
  primary: QuorumLayerVerdict,
  vacuity: QuorumLayerVerdict,
  mutantScore: S.NullOr(Nat),
  mutantFloor: Nat,
});
export type QuorumLayerChecks = typeof QuorumLayerChecks.Type;

export const KernelAttestation = S.Struct({
  kernelId: WellFormedString,
  verdict: QuorumCheckerVerdict,
  specHash: Sha256Digest,
  toolchain: WellFormedString,
});
export type KernelAttestation = typeof KernelAttestation.Type;

export const KernelQuorumInput = S.Struct({
  specHash: Sha256Digest,
  policy: QuorumPolicy,
  layers: QuorumLayerChecks,
  attestations: S.Array(KernelAttestation),
});
export type KernelQuorumInput = typeof KernelQuorumInput.Type;

export const decodeKernelQuorumInput = (input: unknown) =>
  S.decodeUnknownResult(KernelQuorumInput)(input, {
    onExcessProperty: "error",
  });

const layerBPassed = (l: QuorumLayerChecks) =>
  l.vacuity === "passed" &&
  l.mutantScore !== null &&
  l.mutantFloor <= l.mutantScore;

const distinct = (xs: ReadonlyArray<string>) => new Set(xs).size;

const isIndependent = (specs: ReadonlyArray<QuorumKernelSpec>) =>
  distinct(Arr.map(specs, (s) => s.kernelId)) === specs.length &&
  Arr.some(specs, (a) =>
    Arr.some(
      specs,
      (b) => a.kernelId !== b.kernelId && a.kernelFamily !== b.kernelFamily
    )
  );

export const threeLayerVerdict: {
  (
    specs: ReadonlyArray<QuorumKernelSpec>,
    results: Results
  ): (layers: QuorumLayerChecks) => QuorumOutcome;
  (
    layers: QuorumLayerChecks,
    specs: ReadonlyArray<QuorumKernelSpec>,
    results: Results
  ): QuorumOutcome;
} = dual(
  3,
  (
    layers: QuorumLayerChecks,
    specs: ReadonlyArray<QuorumKernelSpec>,
    results: Results
  ): QuorumOutcome =>
    layers.primary === "passed" && layerBPassed(layers) && isIndependent(specs)
      ? evalQuorum(
          Arr.map(specs, (s) => s.kernelId),
          results
        )
      : "inconclusive"
);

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
export const QUORUM_CHECKS = CHECKS;
export const QuorumCheckId = S.Literals(CHECKS);
export type QuorumCheckId = typeof QuorumCheckId.Type;

export const QuorumCheckResult = S.Struct({
  check: QuorumCheckId,
  passed: S.Boolean,
  reason: S.String,
});
export type QuorumCheckResult = typeof QuorumCheckResult.Type;

export const QuorumRefusal = S.Struct({
  check: QuorumCheckId,
  reason: S.String,
});
export type QuorumRefusal = typeof QuorumRefusal.Type;

export const QuorumVerdict = S.Struct({
  verdict: QuorumOutcome,
  accepted: S.Boolean,
  refusals: S.Array(QuorumRefusal),
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.refusals.length === 0) &&
    v.accepted === (v.verdict === "proven")
      ? undefined
      : "accepted iff no refusals iff proven"
  )
);
export type QuorumVerdict = typeof QuorumVerdict.Type;

const listed = (xs: ReadonlyArray<string>) => Arr.join(Arr.dedupe(xs), ",");

const offenders = (
  label: string,
  xs: ReadonlyArray<string>
): string | undefined =>
  xs.length === 0 ? undefined : `${label} ${listed(xs)}`;

const specFor = (p: QuorumPolicy, kernelId: string) =>
  Arr.findFirst(p.allowedKernels, (k) => k.kernelId === kernelId);

const ids = (xs: ReadonlyArray<{ readonly kernelId: string }>) =>
  Arr.map(xs, (x) => x.kernelId);

const failures = {
  "primary-layer": (q) =>
    q.layers.primary === "passed" ? undefined : `primary ${q.layers.primary}`,
  "vacuity-layer": (q) =>
    q.layers.vacuity === "passed" ? undefined : `vacuity ${q.layers.vacuity}`,
  "mutant-floor": (q) => {
    const score = q.layers.mutantScore;
    if (score === null) return "missing mutant score";
    return q.layers.mutantFloor <= score
      ? undefined
      : "mutant score below floor";
  },
  "independent-kernels": (q) => {
    const specs = q.policy.allowedKernels;
    const n = distinct(ids(specs));
    if (n !== specs.length) return "duplicate kernel ids in policy";
    if (n < q.policy.minDistinctKernels)
      return `distinct kernels ${String(n)} below ${String(q.policy.minDistinctKernels)}`;
    return isIndependent(specs) ? undefined : "no two distinct kernel families";
  },
  "known-kernels": (q) =>
    offenders(
      "unknown kernels",
      Arr.filter(
        ids(q.attestations),
        (k) => specFor(q.policy, k)._tag === "None"
      )
    ),
  "unique-attestations": (q) => {
    const seen = new Set<string>();
    const dup = Arr.filter(ids(q.attestations), (k) => {
      const again = seen.has(k);
      seen.add(k);
      return again;
    });
    return offenders("duplicate attestations", dup);
  },
  "spec-binding": (q) =>
    offenders(
      "spec hash mismatch",
      ids(Arr.filter(q.attestations, (a) => a.specHash !== q.specHash))
    ),
  "toolchain-pin": (q) =>
    offenders(
      "toolchain mismatch",
      ids(
        Arr.filter(q.attestations, (a) => {
          const spec = specFor(q.policy, a.kernelId);
          return spec._tag === "Some" && spec.value.toolchain !== a.toolchain;
        })
      )
    ),
  "unanimous-accept": (q) => {
    const outcome = evalQuorum(ids(q.policy.allowedKernels), q.attestations);
    return outcome === "proven" ? undefined : `quorum ${outcome}`;
  },
} satisfies Record<QuorumCheckId, (q: KernelQuorumInput) => string | undefined>;

export const evaluateQuorumChecks = (
  input: KernelQuorumInput
): ReadonlyArray<QuorumCheckResult> =>
  Arr.map(CHECKS, (check) => {
    const reason = failures[check](input);
    return reason === undefined
      ? { check, passed: true, reason: "ok" }
      : { check, passed: false, reason };
  });

export const evaluateKernelQuorum = (
  input: KernelQuorumInput
): QuorumVerdict => {
  const refusals = Arr.map(
    Arr.filter(evaluateQuorumChecks(input), (c) => !c.passed),
    (c) => ({ check: c.check, reason: c.reason })
  );
  const gated = Arr.some(refusals, (r) => r.check !== "unanimous-accept");
  return {
    verdict: gated
      ? "inconclusive"
      : evalQuorum(ids(input.policy.allowedKernels), input.attestations),
    accepted: refusals.length === 0,
    refusals,
  };
};

const codePointOrder = (a: string, b: string): number => {
  let i = 0;
  let j = 0;
  while (i < a.length && j < b.length) {
    const ca = Option.getOrElse(Str.codePointAt(i)(a), () => 0);
    const cb = Option.getOrElse(Str.codePointAt(j)(b), () => 0);
    if (ca !== cb) return ca - cb;
    i += ca > 0xffff ? 2 : 1;
    j += cb > 0xffff ? 2 : 1;
  }
  return a.length - i - (b.length - j);
};

export const QuorumReceipt = S.Struct({
  moduleHash: WellFormedText,
  axiomSet: S.Array(WellFormedText),
  sortedCheckerDigests: S.Array(WellFormedText),
  verdict: QuorumOutcome,
}).check(
  S.makeFilter(
    (r) =>
      Arr.every(
        r.sortedCheckerDigests,
        (d, i) =>
          i === 0 || codePointOrder(r.sortedCheckerDigests[i - 1] ?? "", d) <= 0
      ) || "checker digests unsorted"
  )
);
export type QuorumReceipt = typeof QuorumReceipt.Type;

const pack = (xs: ReadonlyArray<string>): string =>
  Arr.reduceRight(xs, lengthFrame("nil", ""), (rest, s) =>
    lengthFrame("cons", lengthFrame(s, rest))
  );

export const encodeQuorumReceipt = (r: QuorumReceipt): string =>
  pack([
    r.moduleHash,
    pack(r.axiomSet),
    pack(r.sortedCheckerDigests),
    r.verdict,
  ]);

export const quorumReceiptDigest = (r: QuorumReceipt): Sha256Digest =>
  sha256Digest(encodeQuorumReceipt(r));
