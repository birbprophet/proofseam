import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";

import {
  assertShadowKnobsRejected,
  assertValidReport,
  isJsonRecord,
  policySensitivityOps,
} from "./fixtures.fake.ts";

const { assertAllSensitive, assertDeadFieldRejected, hasCode, mergeRecord } =
  policySensitivityOps;

const quorumEvaluator: C.PolicySensitivityEvaluator = (policy, input) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = C.decodeKernelQuorumInput(mergeRecord(input, { policy }));
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateKernelQuorum(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "proven" }
    : {
        status: "reject",
        diagnosticCode: verdict.refusals[0]?.check ?? verdict.verdict,
      };
};

const antiTheaterEvaluator: C.PolicySensitivityEvaluator = (policy, input) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const rawSurface = input["surface"];
  const rawRatio = input["ratio"];
  if (!isJsonRecord(rawSurface) || !isJsonRecord(rawRatio))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const candidate = mergeRecord(input, {
    premise: policy["premise"],
    kind: policy["kind"],
    source: policy["source"],
    baseHash: policy["baseHash"],
    surface: mergeRecord(rawSurface, {
      productionEntries: policy["productionEntries"],
      liveSinks: policy["liveSinks"],
    }),
    ratio: mergeRecord(rawRatio, {
      minPct: policy["minPct"],
    }),
  });
  const decoded = C.decodeAntiTheaterReceipt(candidate);
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.acceptAntiTheaterReceipt(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.refusals[0]?.check ?? "refused",
      };
};

export const registerQuorumAndAntiTheater = (): void => {
  it.effect(
    "proves evaluateKernelQuorum policy fields are causally sensitive and rejects dead/shadow knobs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0001,
          runs: 40,
          gen: (t) => ({
            tag: String(t.int(1, 500)),
            floor: t.int(50, 90),
          }),
          prop: ({ tag, floor }) =>
            Effect.sync(() => {
              const tc = `tc-${tag}`;
              const specHash = C.sha256Digest(`quorum-spec-${tag}`);
              const kA = `kA-${tag}`;
              const kB = `kB-${tag}`;
              const fA = `fA-${tag}`;
              const fB = `fB-${tag}`;
              const basePolicy = {
                allowedKernels: [
                  { kernelId: kA, kernelFamily: fA, toolchain: tc },
                  { kernelId: kB, kernelFamily: fB, toolchain: tc },
                ],
                minDistinctKernels: 2,
              } satisfies Record<string, S.Json>;
              const input: S.Json = {
                specHash,
                layers: {
                  primary: "passed",
                  vacuity: "passed",
                  mutantScore: floor + 5,
                  mutantFloor: floor,
                },
                attestations: [
                  {
                    kernelId: kA,
                    verdict: "accept",
                    specHash,
                    toolchain: tc,
                  },
                  {
                    kernelId: kB,
                    verdict: "accept",
                    specHash,
                    toolchain: tc,
                  },
                ],
              };
              const req: C.PolicySensitivityInput = {
                declaredFields: ["allowedKernels", "minDistinctKernels"],
                perturbations: [
                  {
                    id: "p-allowedKernels-family",
                    field: "allowedKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedKernels: [
                        { kernelId: kA, kernelFamily: fA, toolchain: tc },
                        { kernelId: kB, kernelFamily: fA, toolchain: tc },
                      ],
                    },
                    input,
                  },
                  {
                    id: "p-minDistinctKernels-raise",
                    field: "minDistinctKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      minDistinctKernels: 3,
                    },
                    input,
                  },
                ],
                evaluator: quorumEvaluator,
              };
              assertAllSensitive(req, {
                allowedKernels: "independent-kernels",
                minDistinctKernels: "independent-kernels",
              });
              assertDeadFieldRejected(req, "deadQuorumKnob", 1, 2);
              assertShadowKnobsRejected(req);

              const confounded = C.checkPolicySensitivity({
                declaredFields: req.declaredFields,
                perturbations: [
                  {
                    id: "p-confounded",
                    field: "minDistinctKernels",
                    basePolicy,
                    perturbedPolicy: {
                      allowedKernels: [
                        { kernelId: kA, kernelFamily: fA, toolchain: tc },
                      ],
                      minDistinctKernels: 3,
                    },
                    input,
                  },
                ],
                evaluator: quorumEvaluator,
              });
              assertValidReport(confounded);
              assert.isFalse(confounded.accepted);
              assert.isTrue(
                hasCode(
                  confounded,
                  "confounded-perturbation",
                  "minDistinctKernels"
                )
              );

              const inert = C.checkPolicySensitivity({
                declaredFields: req.declaredFields,
                perturbations: [
                  {
                    id: "p-allowed-valid",
                    field: "allowedKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedKernels: [
                        { kernelId: kA, kernelFamily: fA, toolchain: tc },
                        { kernelId: kB, kernelFamily: fA, toolchain: tc },
                      ],
                    },
                    input,
                  },
                  {
                    id: "p-minDistinct-inert",
                    field: "minDistinctKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      minDistinctKernels: 1,
                    },
                    input,
                  },
                ],
                evaluator: quorumEvaluator,
              });
              assertValidReport(inert);
              assert.isFalse(inert.accepted);
              assert.deepStrictEqual(inert.deadFields, ["minDistinctKernels"]);
              assert.isTrue(
                hasCode(inert, "dead-policy-field", "minDistinctKernels")
              );
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 40);
      }),
    30_000
  );

  it.effect(
    "proves acceptAntiTheaterReceipt gate parameters are causally sensitive and rejects dead/shadow knobs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0002,
          runs: 40,
          gen: (t) => {
            const id = t.int(1, 50);
            const total = t.int(20, 100);
            const minPct = t.int(50, 80);
            const killed = Math.min(
              total - 1,
              Math.ceil((total * minPct) / 100)
            );
            return { id, total, minPct, killed, hashTag: t.int(1, 999) };
          },
          prop: ({ id, total, minPct, killed, hashTag }) =>
            Effect.sync(() => {
              const hash = `h-${String(hashTag)}`;
              const basePolicy = {
                baseHash: hash,
                kind: "universal",
                liveSinks: [3],
                minPct,
                premise: [id, id + 1],
                productionEntries: [0],
                source: "kernel",
              } satisfies Record<string, S.Json>;
              const input: S.Json = {
                witness: id,
                surface: {
                  calls: [[0, 1]],
                  verifiedFunction: 1,
                  verifiedOutputField: 2,
                  flows: [[2, 3]],
                },
                ratio: {
                  mutantsKilled: killed,
                  mutantsTotal: total,
                },
                observed: "proven",
                claimed: "proven",
                ledger: {
                  entries: [{ id, active: true }],
                  differentialWitnesses: [id],
                  humanSignOffs: [],
                },
                replayDigest: `replay-${String(id)}`,
                headHash: hash,
              };
              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "baseHash",
                  "kind",
                  "liveSinks",
                  "minPct",
                  "premise",
                  "productionEntries",
                  "source",
                ],
                perturbations: [
                  {
                    id: "p-baseHash",
                    field: "baseHash",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, baseHash: `${hash}-x` },
                    input,
                  },
                  {
                    id: "p-kind",
                    field: "kind",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, kind: "groundRfl" },
                    input,
                  },
                  {
                    id: "p-liveSinks",
                    field: "liveSinks",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, liveSinks: [99] },
                    input,
                  },
                  {
                    id: "p-minPct",
                    field: "minPct",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, minPct: 100 },
                    input,
                  },
                  {
                    id: "p-premise",
                    field: "premise",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, premise: [id + 10] },
                    input,
                  },
                  {
                    id: "p-productionEntries",
                    field: "productionEntries",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, productionEntries: [99] },
                    input,
                  },
                  {
                    id: "p-source",
                    field: "source",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, source: "static" },
                    input,
                  },
                ],
                evaluator: antiTheaterEvaluator,
              };
              assertAllSensitive(req, {
                baseHash: "digest-integrity",
                kind: "universal-statement",
                liveSinks: "callgraph-binding",
                minPct: "mutant-floor",
                premise: "non-vacuity",
                productionEntries: "callgraph-binding",
                source: "kernel-replay",
              });
              assertDeadFieldRejected(req, "ignoredReceiptNote", "a", "b");
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 40);
      }),
    30_000
  );
};
