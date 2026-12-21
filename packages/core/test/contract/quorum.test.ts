import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

const h = C.sha256Digest;

const refused = (q: C.KernelQuorumInput, check: string) => {
  const v = C.evaluateKernelQuorum(q);
  assert.isTrue(!v.accepted && Arr.some(v.refusals, (r) => r.check === check));
};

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
            const badScore = t.int(0, floor - 1);
            const tc = `tc-${tag}`;
            const specHash = h(`spec-${tag}`);
            const otherHash = h(`other-${tag}`);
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
              kA,
              kB,
              fA,
              tc,
              badScore,
              otherHash,
              attA,
              attB,
            };
          },
          prop: ({ base, kA, kB, fA, tc, badScore, otherHash, attA, attB }) =>
            Effect.sync(() => {
              const clean = C.evaluateKernelQuorum(base);
              assert.isTrue(clean.accepted && clean.verdict === "proven");
              refused(
                { ...base, layers: { ...base.layers, mutantScore: badScore } },
                "mutant-floor"
              );
              refused(
                {
                  ...base,
                  policy: {
                    allowedKernels: [
                      { kernelId: kA, kernelFamily: fA, toolchain: tc },
                      { kernelId: kB, kernelFamily: fA, toolchain: tc },
                    ],
                    minDistinctKernels: 2,
                  },
                },
                "independent-kernels"
              );
              refused(
                {
                  ...base,
                  attestations: [{ ...attA, specHash: otherHash }, attB],
                },
                "spec-binding"
              );
              refused(
                {
                  ...base,
                  attestations: [{ ...attA, toolchain: `${tc}-alt` }, attB],
                },
                "toolchain-pin"
              );
              assert.strictEqual(
                C.evalQuorum(
                  [kA, kB],
                  [
                    { kernelId: kA, verdict: "reject" },
                    { kernelId: kB, verdict: "accept" },
                  ]
                ),
                "disagreement"
              );
              assert.strictEqual(
                C.evalQuorum([kA, kB], [{ kernelId: kA, verdict: "reject" }]),
                "rejected"
              );
              assert.strictEqual(
                C.evalQuorum(
                  [kA, kB],
                  [
                    { kernelId: kA, verdict: "accept" },
                    { kernelId: kA, verdict: "timeout" },
                    { kernelId: kB, verdict: "accept" },
                  ]
                ),
                "inconclusive"
              );
              assert.strictEqual(
                C.evalQuorum(
                  [kA, kB],
                  [
                    { kernelId: kA, verdict: "accept" },
                    { kernelId: kB, verdict: "accept" },
                  ]
                ),
                "proven"
              );
              assert.notStrictEqual(C.evalQuorum([], []), "proven");
              assert.isTrue(
                C.decodeKernelQuorumInput(base)._tag === "Success" &&
                  C.decodeKernelQuorumInput({ ...base, extra: 1 })._tag ===
                    "Failure" &&
                  !S.is(C.QuorumVerdict)({
                    verdict: "proven",
                    accepted: false,
                    refusals: [],
                  })
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
