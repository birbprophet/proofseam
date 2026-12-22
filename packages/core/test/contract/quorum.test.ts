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
  ["mutant-floor", layer({ mutantScore: 0 })],
  ["mutant-floor", (q) => layer({ mutantScore: q.layers.mutantFloor - 1 })(q)],
  [
    "independent-kernels",
    (q) => ({ ...q, policy: { ...q.policy, minDistinctKernels: 3 } }),
  ],
  ["independent-kernels", kernels({}, 1)],
  ["independent-kernels", kernels({ kernelFamily: "f" })],
  [
    "unanimous-accept",
    (q) => ({ ...q, attestations: Arr.drop(q.attestations, 1) }),
  ],
  ["unanimous-accept", vote({ verdict: "timeout" })],
  ["unanimous-accept", vote({ verdict: "error" })],
  ["unanimous-accept", vote({ verdict: "reject" })],
  ["known-kernels", vote({ kernelId: "ghost" }, 1)],
  ["unique-attestations", vote({}, 1)],
  ["spec-binding", vote({ specHash: h("other") })],
  ["toolchain-pin", vote({ toolchain: "other" })],
];

const ballots = Arr.reduce(
  C.QuorumCheckerVerdict.literals,
  [[]] as ReadonlyArray<ReadonlyArray<C.QuorumCheckerVerdict>>,
  (sets, v) => Arr.flatMap(sets, (s) => [s, [...s, v]])
);

describe("KernelQuorum MBT oracle", () => {
  it.effect(
    "enforces independent-family quorum, dissent, timeout, and pin invariants",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x9001_beef,
          runs: 60,
          gen: (t) => {
            const tag = String(t.int(1, 500));
            const floor = t.int(50, 95);
            const tc = `tc-${tag}`;
            const specHash = h(`spec-${tag}`);
            const kA = `kA-${tag}`;
            const kB = `kB-${tag}`;
            const fA = `fA-${tag}`;
            const fB = `fB-${tag}`;
            const layers = {
              primary: "passed" as const,
              vacuity: "passed" as const,
              mutantScore: floor,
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
              above: t.int(floor + 1, 100),
            };
          },
          prop: ({ base, faults, above }) =>
            Effect.sync(() => {
              const higher = layer({ mutantScore: above })(base);
              for (const start of [base, higher])
                for (const chosen of [
                  [],
                  ...Arr.map(FAULTS, (f) => [f]),
                  faults,
                ]) {
                  const v = C.evaluateKernelQuorum(
                    Arr.reduce(chosen, start, (q, [, f]) => f(q))
                  );
                  assert.sameMembers(
                    Arr.map(v.refusals, (r) => r.check),
                    Arr.dedupe(Arr.map(chosen, ([check]) => check))
                  );
                  assert.strictEqual(v.accepted, chosen.length === 0);
                  assert.strictEqual(v.verdict === "proven", v.accepted);
                }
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
                    verdict: "rejected",
                    accepted: true,
                    refusals: [],
                  }) &&
                  !S.is(C.QuorumVerdict)({
                    verdict: "proven",
                    accepted: true,
                    refusals: [{ check: "primary-layer", reason: "no" }],
                  })
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );

  it.effect("settles every possible election between two kernels", () =>
    Effect.gen(function* () {
      const pending = new Set(
        Arr.flatMap(ballots, (a) =>
          Arr.flatMap(ballots, (b) => [
            { a, b, required: [] },
            { a, b, required: ["a"] },
            { a, b, required: ["a", "b"] },
          ])
        )
      );
      const verdict = yield* checkTape({
        seed: 0x9001_e1ec,
        runs: pending.size,
        gen: (t) => t.pick([...pending]),
        prop: (election) =>
          Effect.sync(() => {
            assert.isDefined(election);
            const { a, b, required } = election;
            const votes = [
              ...Arr.map(a, (verdict) => ({ kernelId: "a", verdict })),
              ...Arr.map(b, (verdict) => ({ kernelId: "b", verdict })),
            ];
            const seen = Arr.take([a, b], required.length);
            const cast = new Set(Arr.flatten(seen));
            const unanimous =
              seen.length > 0 &&
              Arr.every(seen, (s) => Arr.join(s, ",") === "accept");
            let want = unanimous ? "proven" : "inconclusive";
            if (cast.has("reject"))
              want = cast.has("accept") ? "disagreement" : "rejected";
            assert.strictEqual(C.evalQuorum(required, votes), want);
            pending.delete(election);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(pending.size, 0);
    })
  );
});
