import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import type * as S from "effect/Schema";

import {
  checkPolicySensitivity,
  type PolicySensitivityEvaluator,
  type PolicySensitivityInput,
} from "../policy-sensitivity.ts";
import {
  assertValidReport,
  callUntyped,
  isJsonObject,
  parseJsonUnknown,
  policySensitivityOps,
} from "./fixtures.fake.ts";

const { hasCode } = policySensitivityOps;

export const registerEvaluatorFaultTests = () => {
  it.effect(
    "fails closed on nondeterminism, throws, mutations, invalid verdicts, and malformed inputs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0xbad_e7a1,
          runs: 40,
          gen: (t) => ({ val: t.int(1, 30) }),
          prop: ({ val }) =>
            Effect.sync(() => {
              const baseReq = (
                evaluator: PolicySensitivityEvaluator
              ): PolicySensitivityInput => ({
                declaredFields: ["alpha"],
                perturbations: [
                  {
                    id: "p-alpha",
                    field: "alpha",
                    basePolicy: { alpha: val },
                    perturbedPolicy: { alpha: val + 10 },
                    input: { nested: { items: [1, 2] }, zero: 0 },
                  },
                ],
                evaluator,
              });

              let toggle1 = 0;
              const r1 = checkPolicySensitivity(
                baseReq(() => {
                  toggle1 += 1;
                  return toggle1 % 2 === 0
                    ? { status: "accept" }
                    : { status: "reject" };
                })
              );
              assertValidReport(r1);
              assert.isTrue(hasCode(r1, "nondeterministic-evaluator", "alpha"));
              assert.isTrue(hasCode(r1, "dead-policy-field", "alpha"));

              let toggle2 = 0;
              const r2 = checkPolicySensitivity(
                baseReq(() => {
                  toggle2 += 1;
                  return toggle2 <= 2
                    ? { status: "accept" }
                    : { status: "reject" };
                })
              );
              assertValidReport(r2);
              assert.isTrue(hasCode(r2, "nondeterministic-evaluator", "alpha"));

              let detailFlip = 0;
              const rDetail = checkPolicySensitivity(
                baseReq((policy) => {
                  detailFlip += 1;
                  return {
                    status: policy["alpha"] === val ? "accept" : "reject",
                    detail: `run-${String(detailFlip)}`,
                  };
                })
              );
              assertValidReport(rDetail);
              assert.isTrue(
                hasCode(rDetail, "nondeterministic-evaluator", "alpha")
              );

              const rThrow = checkPolicySensitivity(
                baseReq(() => {
                  throw new Error("boom");
                })
              );
              assertValidReport(rThrow);
              assert.isTrue(hasCode(rThrow, "evaluator-threw", "alpha"));

              const rThrowPrim = checkPolicySensitivity(
                baseReq((policy) => {
                  if (policy["alpha"] !== val) throw new TypeError("bad");
                  return { status: "accept" };
                })
              );
              assertValidReport(rThrowPrim);
              assert.isTrue(hasCode(rThrowPrim, "evaluator-threw", "alpha"));

              const mutateNested: PolicySensitivityEvaluator = (_p, i) => {
                if (isJsonObject(i)) {
                  const nested = i["nested"];
                  if (isJsonObject(nested)) {
                    const items = nested["items"];
                    if (Arr.isArray(items))
                      Object.defineProperty(items, items.length, {
                        value: 99,
                        enumerable: true,
                        writable: true,
                        configurable: true,
                      });
                  }
                }
                return { status: "accept" };
              };
              const mutateThenThrow: PolicySensitivityEvaluator = (_p, i) => {
                if (isJsonObject(i))
                  Object.defineProperty(i, "zero", { value: 1 });
                throw new Error("mutated then threw");
              };

              const mutators: ReadonlyArray<PolicySensitivityEvaluator> = [
                (_p, i) => {
                  if (isJsonObject(i))
                    Object.defineProperty(i, "zero", { value: -0 });
                  return { status: "accept" };
                },
                mutateNested,
                (p) => {
                  Object.defineProperty(p, "alpha", { value: 9999 });
                  return { status: "accept" };
                },
                (_p, i) => {
                  if (typeof i === "object" && i !== null)
                    Object.defineProperty(i, "sneaky", {
                      value: 1,
                      enumerable: false,
                    });
                  return { status: "accept" };
                },
                (_p, i) => {
                  if (typeof i === "object" && i !== null)
                    Object.defineProperty(i, Symbol("s"), { value: 1 });
                  return { status: "accept" };
                },
                (_p, i) => {
                  if (typeof i === "object" && i !== null)
                    Object.setPrototypeOf(i, null);
                  return { status: "accept" };
                },
                (_p, i) => {
                  if (typeof i === "object" && i !== null)
                    Object.defineProperty(i, "self", {
                      value: i,
                      enumerable: true,
                      writable: true,
                      configurable: true,
                    });
                  return { status: "accept" };
                },
                mutateThenThrow,
              ];
              for (const mut of mutators) {
                const rm = checkPolicySensitivity(baseReq(mut));
                assertValidReport(rm);
                assert.isFalse(rm.accepted);
                assert.isTrue(hasCode(rm, "input-mutated", "alpha"));
              }
              const mutThrowReport = checkPolicySensitivity(
                baseReq(mutateThenThrow)
              );
              assert.isTrue(
                hasCode(mutThrowReport, "evaluator-threw", "alpha")
              );

              const origReq = baseReq(mutateNested);
              const origInputCopy = parseJsonUnknown(
                JSON.stringify(origReq.perturbations[0]?.input)
              );
              const origMut = checkPolicySensitivity(origReq);
              assertValidReport(origMut);
              assert.deepStrictEqual(
                origReq.perturbations[0]?.input,
                origInputCopy
              );

              const getterVerdict = {};
              Object.defineProperty(getterVerdict, "status", {
                get: () => "accept",
                enumerable: true,
              });
              const badVerdictFns: ReadonlyArray<() => unknown> = [
                () => null,
                () => ({ status: "maybe" }),
                () => ({ status: "accept", extra: true }),
                () => ({ status: "reject", diagnosticCode: "   " }),
                () => getterVerdict,
              ];
              for (const bv of badVerdictFns) {
                const rbv = callUntyped({
                  declaredFields: ["alpha"],
                  perturbations: [
                    {
                      id: "p-alpha",
                      field: "alpha",
                      basePolicy: { alpha: val },
                      perturbedPolicy: { alpha: val + 10 },
                      input: null,
                    },
                  ],
                  evaluator: bv,
                });
                assertValidReport(rbv);
                assert.isFalse(rbv.accepted);
                assert.isTrue(hasCode(rbv, "invalid-verdict", "alpha"));
              }

              const invalidReports = [
                callUntyped(null),
                callUntyped({
                  declaredFields: "bad",
                  perturbations: [],
                  evaluator: () => ({ status: "accept" }),
                }),
                callUntyped({
                  declaredFields: ["alpha"],
                  perturbations: "bad",
                  evaluator: () => ({ status: "accept" }),
                }),
                callUntyped({
                  declaredFields: ["alpha"],
                  perturbations: [
                    {
                      id: "p1",
                      field: "alpha",
                      basePolicy: { alpha: 1 },
                      perturbedPolicy: { alpha: 2 },
                      input: null,
                    },
                  ],
                  evaluator: "nope",
                }),
                checkPolicySensitivity({
                  declaredFields: ["alpha", "bad*", "a b", "__proto__", ""],
                  perturbations: [
                    {
                      id: "bad-id",
                      field: "alpha",
                      basePolicy: { alpha: -0 },
                      perturbedPolicy: { alpha: 1 },
                      input: "\uD800",
                    },
                  ],
                  evaluator: () => ({ status: "accept" }),
                }),
              ];
              for (const ir of invalidReports) {
                assertValidReport(ir);
                assert.isFalse(ir.accepted);
                assert.isTrue(hasCode(ir, "invalid-input"));
              }

              const deepObj = (): S.Json => {
                let node: S.Json = 1;
                for (let i = 0; i < 70; i += 1) node = { n: node };
                return node;
              };
              interface CyclicObj {
                self?: unknown;
              }
              const cyclic: CyclicObj = {};
              cyclic.self = cyclic;
              const edgeJsonReport = callUntyped({
                declaredFields: ["alpha"],
                perturbations: [
                  {
                    id: "p-deep",
                    field: "alpha",
                    basePolicy: { alpha: 1 },
                    perturbedPolicy: { alpha: 2 },
                    input: deepObj(),
                  },
                  {
                    id: "p-cyclic",
                    field: "alpha",
                    basePolicy: { alpha: 1 },
                    perturbedPolicy: { alpha: 2 },
                    input: cyclic,
                  },
                  {
                    id: "p-nan",
                    field: "alpha",
                    basePolicy: { alpha: Number.NaN },
                    perturbedPolicy: { alpha: 2 },
                    input: null,
                  },
                ],
                evaluator: () => ({ status: "accept" }),
              });
              assertValidReport(edgeJsonReport);
              assert.isFalse(edgeJsonReport.accepted);
              assert.isTrue(hasCode(edgeJsonReport, "invalid-input"));

              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 40);
      }),
    30_000
  );
};
