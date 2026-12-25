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

describe("KernelQuorum MBT oracle", () => {
  it.effect(
    "enforces independent-family quorum, dissent, timeout, and pin invariants",
    () =>
      Effect.gen(function* () {
        let completed = 0;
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
              faults: Arr.filter(FAULTS, () => t.int(0, 5) === 0),
              above: t.int(floor + 1, 100),
            };
          },
          prop: ({
            base,
            kA,
            kB,
            fA,
            tc,
            badScore,
            otherHash,
            attA,
            attB,
            faults,
            above,
          }) =>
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
              const { mutantFloor } = base.layers;
              const starts = [
                base,
                layer({ mutantScore: mutantFloor })(base),
                layer({ mutantScore: above })(base),
              ];
              for (const start of starts)
                for (const chosen of [
                  [],
                  ...Arr.map(FAULTS, (x) => [x]),
                  faults,
                ]) {
                  const v = C.evaluateKernelQuorum(
                    Arr.reduce(chosen, start, (q, [, fault]) => fault(q))
                  );
                  assert.sameMembers(
                    Arr.map(v.refusals, (r) => r.check),
                    Arr.dedupe(Arr.map(chosen, ([check]) => check))
                  );
                  assert.strictEqual(v.accepted, chosen.length === 0);
                  assert.strictEqual(v.verdict === "proven", v.accepted);
                }
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
      }),
    30_000
  );

  it.effect(
    "settles every short election between two kernels",
    () =>
      Effect.gen(function* () {
        const votes = Arr.flatMap(["a", "b"], (kernelId) =>
          Arr.map(C.QuorumCheckerVerdict.literals, (verdict) => ({
            kernelId,
            verdict,
          }))
        );
        type Votes = ReadonlyArray<(typeof votes)[number]>;
        const extend = (all: ReadonlyArray<Votes>) =>
          Arr.flatMap(all, (cast) => Arr.map(votes, (v) => [...cast, v]));
        const none: ReadonlyArray<Votes> = [[]];
        const [one, two] = [extend(none), extend(extend(none))];
        const pending = new Set(
          Arr.flatMap([...none, ...one, ...two, ...extend(two)], (cast) =>
            Arr.map([[], ["a"], ["b"], ["a", "b"], ["b", "a"]], (required) => ({
              cast,
              required,
            }))
          )
        );
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x9001_e1ec,
          runs: pending.size,
          gen: (t) => {
            const election = t.pick([...pending]);
            const longer = Arr.makeBy(t.int(4, 9), () => t.pick(votes));
            return {
              election,
              longer: Arr.filter(longer, (v) => v !== undefined),
            };
          },
          prop: ({ election, longer }) =>
            Effect.sync(() => {
              assert.isDefined(election);
              const { cast, required } = election;
              for (const all of [cast, longer]) {
                const seen = Arr.map(
                  required,
                  (k) =>
                    new Set(
                      Arr.map(
                        Arr.filter(all, (v) => v.kernelId === k),
                        (v) => v.verdict
                      )
                    )
                );
                const has = (v: C.QuorumCheckerVerdict) =>
                  Arr.some(seen, (s) => s.has(v));
                const unanimous =
                  seen.length > 0 &&
                  Arr.every(seen, (s) => s.size === 1 && s.has("accept"));
                let want = unanimous ? "proven" : "inconclusive";
                if (has("reject"))
                  want = has("accept") ? "disagreement" : "rejected";
                assert.strictEqual(C.evalQuorum(required, all), want);
              }
              pending.delete(election);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 2925);
        assert.strictEqual(pending.size, 0);
      }),
    30_000
  );
});
