import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

const h = C.sha256Digest;

type Q = C.KernelQuorumInput;
const layer =
  (p: Partial<Q["layers"]>) =>
  (q: Q): Q => ({
    ...q,
    layers: { ...q.layers, ...p },
  });
const kernels =
  (p: Partial<C.QuorumKernelSpec>, kept = 0) =>
  (q: Q): Q => ({
    ...q,
    policy: {
      ...q.policy,
      allowedKernels: Arr.flatMap(q.policy.allowedKernels, (k) => [
        ...Arr.take([k], kept),
        { ...k, ...p },
      ]),
    },
  });
const vote =
  (p: Partial<C.KernelAttestation>, kept = 0) =>
  (q: Q): Q => ({
    ...q,
    attestations: Arr.flatMap(q.attestations, (v, i) =>
      i > 0 ? [v] : [...Arr.take([v], kept), { ...v, ...p }]
    ),
  });
const FAULTS: ReadonlyArray<readonly [string, (q: Q) => Q]> = [
  ["primary-layer", layer({ primary: "failed" })],
  ["vacuity-layer", layer({ vacuity: "missing" })],
  ["mutant-floor", layer({ mutantScore: null })],
  ["mutant-floor", layer({ mutantFloor: 101 })],
  [
    "independent-kernels",
    (q) => ({ ...q, policy: { ...q.policy, minDistinctKernels: 9 } }),
  ],
  ["independent-kernels", kernels({}, 1)],
  ["independent-kernels", kernels({ kernelFamily: "f" })],
  ["unanimous-accept", vote({ verdict: "timeout" })],
  ["unanimous-accept", vote({ verdict: "error" })],
  ["unanimous-accept", vote({ verdict: "reject" })],
  ["known-kernels", vote({ kernelId: "ghost" }, 1)],
  ["unique-attestations", vote({}, 1)],
  ["spec-binding", vote({ specHash: h("other") })],
  ["toolchain-pin", vote({ toolchain: "other" })],
];

const { literals } = C.QuorumCheckerVerdict;
const VOTES = Arr.flatMap(literals, (v) => [v, "accept" as const]);

describe("KernelQuorum MBT oracle", () => {
  it.effect(
    "enforces independent-family quorum, dissent, timeout, and pin invariants",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x9001_beef,
          runs: 120,
          gen: (t) => {
            const tag = String(t.int(1, 500));
            const floor = t.int(50, 95);
            const goodScore = t.int(floor, 100);
            const tc = `tc-${tag}`;
            const specHash = h(`spec-${tag}`);
            const kA = `kA-${tag}`;
            const kB = `kB-${tag}`;
            const fA = `fA-${tag}`;
            const fB = `fB-${tag}`;
            const layers = {
              primary: "passed" as const,
              vacuity: "passed" as const,
              mutantScore: goodScore,
              mutantFloor: floor,
            };
            const policy = {
              allowedKernels: [
                { kernelId: kA, kernelFamily: fA, toolchain: tc },
                { kernelId: kB, kernelFamily: fB, toolchain: tc },
              ],
              minDistinctKernels: 2,
            };
            const attA: C.KernelAttestation = {
              kernelId: kA,
              verdict: "accept",
              specHash,
              toolchain: tc,
            };
            const attB: C.KernelAttestation = {
              kernelId: kB,
              verdict: "accept",
              specHash,
              toolchain: tc,
            };
            return {
              base: {
                specHash,
                policy,
                layers,
                attestations: [attA, attB],
              } satisfies C.KernelQuorumInput,
              faults: Arr.filter(FAULTS, () => t.int(0, 5) === 0),
              results: Arr.makeBy(t.int(1, 6), () => ({
                kernelId: t.pick([kA, kB]) ?? kA,
                verdict: t.pick(VOTES) ?? "accept",
              })),
              required: t.pick([[kA, kB], [kA], []]) ?? [],
            };
          },
          prop: ({ base, faults, results, required }) =>
            Effect.sync(() => {
              const input = Arr.reduce(faults, base as Q, (q, [, f]) => f(q));
              const v = C.evaluateKernelQuorum(input);
              assert.sameMembers(
                Arr.map(v.refusals, (r) => r.check),
                Arr.dedupe(Arr.map(faults, ([check]) => check))
              );
              assert.strictEqual(v.accepted, faults.length === 0);
              assert.strictEqual(v.verdict === "proven", faults.length === 0);
              const ballots = Arr.map(required, (k) =>
                Arr.filter(results, (r) => r.kernelId === k)
              );
              const cast = Arr.map(Arr.flatten(ballots), (r) => r.verdict);
              const complete = !Arr.some(
                [required, ...ballots],
                (b) => b.length === 0
              );
              let want = "inconclusive";
              if (cast.includes("reject"))
                want = cast.includes("accept") ? "disagreement" : "rejected";
              else if (complete && Arr.every(cast, (c) => c === "accept"))
                want = "proven";
              assert.strictEqual(C.evalQuorum(required, results), want);
              assert.isTrue(
                C.decodeKernelQuorumInput(base)._tag === "Success" &&
                  C.decodeKernelQuorumInput({ ...base, extra: 1 })._tag ===
                    "Failure" &&
                  !S.is(C.QuorumVerdict)({
                    verdict: "proven",
                    accepted: false,
                    refusals: [],
                  }) &&
                  !S.is(C.QuorumVerdict)({
                    ...v,
                    accepted: true,
                    verdict: v.accepted ? "rejected" : "proven",
                  })
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
