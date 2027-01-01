import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  checkPolicySensitivity,
  decodePolicySensitivityReport,
  PolicyFieldName,
  PolicySensitivityChangeKind,
  type PolicySensitivityInput,
  PolicySensitivityReport,
  PolicySensitivityWitnessPair,
  PolicyVerdict,
  PolicyVerdictStatus,
} from "../policy-sensitivity.ts";
import {
  assertValidReport,
  expectedKindForMode,
  FIELD_POOL,
  modeFromIndex,
  parseJsonRecord,
  policySensitivityOps,
} from "./fixtures.fake.ts";

const { hasCode, makeBasePolicy, makeFlipEvaluator, makePerturbations } =
  policySensitivityOps;

export const registerSensitivityAndStructuralTests = () => {
  it.effect(
    "accepts sensitive suites and preserves canonical digests across input orderings",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_cafe,
          runs: 80,
          gen: (t) => {
            const count = t.int(1, FIELD_POOL.length);
            const fields = FIELD_POOL.slice(0, count);
            const baseSeed = t.int(1, 50);
            const mode = modeFromIndex(t.int(0, 2));
            const extraInert = t.int(0, 1) === 1;
            const dropCount = t.int(0, Math.min(2, count));
            const dropped = fields.slice(count - dropCount);
            return { fields, baseSeed, mode, extraInert, dropped };
          },
          prop: ({ fields, baseSeed, mode, extraInert, dropped }) =>
            Effect.sync(() => {
              const basePolicy = makeBasePolicy(fields, baseSeed);
              const perturbations = makePerturbations(
                fields,
                basePolicy,
                extraInert
              );
              const droppedSet = new Set<string>(dropped);
              const activeSet = new Set<string>(
                Arr.filter(fields, (f) => !droppedSet.has(f))
              );
              const evaluator = makeFlipEvaluator(activeSet, mode);
              const req: PolicySensitivityInput = {
                declaredFields: fields,
                perturbations,
                evaluator,
              };
              const report = checkPolicySensitivity(req);
              assertValidReport(report);
              const expectedDead = Arr.sort([...dropped], Order.String);
              const expectedCovered = Arr.sort(
                Arr.filter(fields, (f) => !droppedSet.has(f)),
                Order.String
              );
              assert.deepStrictEqual(report.deadFields, expectedDead);
              assert.deepStrictEqual(report.coveredFields, expectedCovered);
              assert.strictEqual(report.accepted, dropped.length === 0);
              for (const f of dropped)
                assert.isTrue(hasCode(report, "dead-policy-field", f));
              const expectedChangeKind = expectedKindForMode(mode);
              for (const w of report.witnesses) {
                assert.isTrue(S.is(PolicySensitivityWitnessPair)(w));
                assert.isTrue(S.is(PolicyFieldName)(w.field));
                assert.isTrue(S.is(PolicyVerdict)(w.baseVerdict));
                assert.isTrue(S.is(PolicyVerdictStatus)(w.baseVerdict.status));
                assert.isTrue(S.is(PolicySensitivityChangeKind)(w.changeKind));
                assert.strictEqual(w.changeKind, expectedChangeKind);
                assert.isFalse(
                  S.is(PolicySensitivityWitnessPair)({
                    ...w,
                    perturbedValue: w.baseValue,
                  })
                );
                assert.isFalse(
                  S.is(PolicySensitivityWitnessPair)({
                    ...w,
                    perturbedVerdict: w.baseVerdict,
                  })
                );
              }
              const reversed = checkPolicySensitivity({
                declaredFields: [...fields].reverse(),
                perturbations: [...perturbations].reverse(),
                evaluator,
              });
              assertValidReport(reversed);
              assert.deepStrictEqual(reversed, report);
              assert.strictEqual(reversed.reportDigest, report.reportDigest);
              assert.isTrue(
                Result.isFailure(
                  decodePolicySensitivityReport({ ...report, extra: true })
                )
              );
              assert.isFalse(
                S.is(PolicySensitivityReport)({
                  ...report,
                  accepted: !report.accepted,
                })
              );
              assert.isFalse(
                S.is(PolicySensitivityReport)({
                  ...report,
                  declaredFields:
                    report.declaredFields.length > 1
                      ? [...report.declaredFields].reverse()
                      : ["zField", "aField"],
                })
              );
              assert.isFalse(
                S.is(PolicySensitivityReport)({
                  ...report,
                  reportDigest: `sha256:${Str.repeat(64)("0")}`,
                })
              );
              assert.isFalse(
                S.is(PolicySensitivityReport)({
                  ...report,
                  diagnostics: [
                    ...report.diagnostics,
                    { code: "dead-policy-field", field: "x", message: "fake" },
                  ],
                })
              );
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 80);
      }),
    30_000
  );

  it.effect(
    "fails closed on undeclared, shadow, missing, confounded, noop, duplicate, and empty suites",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0xdead_c0de,
          runs: 60,
          gen: (t) => ({
            a: t.int(1, 20),
            b: t.int(1, 20),
            c: t.int(1, 20),
          }),
          prop: ({ a, b, c }) =>
            Effect.sync(() => {
              const fields = ["alpha", "beta"];
              const base = { alpha: a, beta: b };
              const evalFn = makeFlipEvaluator(new Set(fields), "both");

              const shadow = { alpha: a, beta: b };
              Object.defineProperty(shadow, "hidden", {
                value: c,
                enumerable: false,
                writable: true,
                configurable: true,
              });
              const symShadow = { alpha: a, beta: b };
              Object.defineProperty(symShadow, Symbol("shadow"), {
                value: c,
                enumerable: true,
              });
              const protoJson = parseJsonRecord(
                `{"alpha":${String(a)},"beta":${String(b)},"__proto__":true}`
              );
              const accessorShadow = { alpha: a, beta: b };
              Object.defineProperty(accessorShadow, "getter", {
                get: () => c,
                enumerable: true,
              });
              const declaredAccessor = { alpha: a };
              Object.defineProperty(declaredAccessor, "beta", {
                get: () => b,
                enumerable: true,
              });

              const shadowReport = checkPolicySensitivity({
                declaredFields: fields,
                perturbations: [
                  {
                    id: "p-enum-undeclared",
                    field: "alpha",
                    basePolicy: { alpha: a, beta: b, extra: c },
                    perturbedPolicy: { alpha: a + 10, beta: b },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-non-enum",
                    field: "alpha",
                    basePolicy: shadow,
                    perturbedPolicy: { alpha: a + 10, beta: b },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-sym",
                    field: "alpha",
                    basePolicy: symShadow,
                    perturbedPolicy: { alpha: a + 10, beta: b },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-proto",
                    field: "alpha",
                    basePolicy: protoJson,
                    perturbedPolicy: { alpha: a + 10, beta: b },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-accessor",
                    field: "alpha",
                    basePolicy: accessorShadow,
                    perturbedPolicy: { alpha: a + 10, beta: b },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-declared-accessor",
                    field: "beta",
                    basePolicy: declaredAccessor,
                    perturbedPolicy: { alpha: a, beta: b + 10 },
                    input: { target: "beta", threshold: b + 5 },
                  },
                ],
                evaluator: evalFn,
              });
              assertValidReport(shadowReport);
              assert.isFalse(shadowReport.accepted);
              assert.isTrue(
                hasCode(shadowReport, "undeclared-policy-field", "extra")
              );
              assert.isTrue(
                hasCode(shadowReport, "undeclared-policy-field", "hidden")
              );
              assert.isTrue(
                hasCode(
                  shadowReport,
                  "undeclared-policy-field",
                  "Symbol(shadow)"
                )
              );
              assert.isTrue(
                hasCode(shadowReport, "undeclared-policy-field", "__proto__")
              );
              assert.isTrue(
                hasCode(shadowReport, "undeclared-policy-field", "getter")
              );
              assert.isTrue(
                hasCode(shadowReport, "undeclared-policy-field", "beta")
              );

              const structuralReport = checkPolicySensitivity({
                declaredFields: fields,
                perturbations: [
                  {
                    id: "p-missing",
                    field: "alpha",
                    basePolicy: { alpha: a },
                    perturbedPolicy: { alpha: a + 10, beta: b },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-target",
                    field: "ghost",
                    basePolicy: base,
                    perturbedPolicy: { alpha: a + 10, beta: b },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-confounded",
                    field: "alpha",
                    basePolicy: base,
                    perturbedPolicy: { alpha: a + 10, beta: b + 10 },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-wrong-field",
                    field: "alpha",
                    basePolicy: base,
                    perturbedPolicy: { alpha: a, beta: b + 10 },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "p-noop",
                    field: "beta",
                    basePolicy: { alpha: a, beta: { x: 1, y: 2 } },
                    perturbedPolicy: { alpha: a, beta: { y: 2, x: 1 } },
                    input: { target: "beta", threshold: b + 5 },
                  },
                ],
                evaluator: evalFn,
              });
              assertValidReport(structuralReport);
              assert.isFalse(structuralReport.accepted);
              assert.isTrue(
                hasCode(structuralReport, "missing-policy-field", "beta")
              );
              assert.isTrue(
                hasCode(structuralReport, "undeclared-target-field", "ghost")
              );
              assert.isTrue(
                hasCode(structuralReport, "confounded-perturbation", "alpha")
              );
              assert.isTrue(
                hasCode(structuralReport, "noop-perturbation", "beta")
              );
              assert.isTrue(
                hasCode(structuralReport, "dead-policy-field", "alpha")
              );
              assert.isTrue(
                hasCode(structuralReport, "dead-policy-field", "beta")
              );

              const dupAndEmptyReport = checkPolicySensitivity({
                declaredFields: ["alpha", "alpha"],
                perturbations: [
                  {
                    id: "dup-id",
                    field: "alpha",
                    basePolicy: { alpha: a },
                    perturbedPolicy: { alpha: a + 10 },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                  {
                    id: "dup-id",
                    field: "alpha",
                    basePolicy: { alpha: a },
                    perturbedPolicy: { alpha: a + 10 },
                    input: { target: "alpha", threshold: a + 5 },
                  },
                ],
                evaluator: evalFn,
              });
              assertValidReport(dupAndEmptyReport);
              assert.isFalse(dupAndEmptyReport.accepted);
              assert.isTrue(
                hasCode(dupAndEmptyReport, "duplicate-declared-field", "alpha")
              );
              assert.isTrue(
                hasCode(dupAndEmptyReport, "duplicate-perturbation-id")
              );

              const emptyFieldsReport = checkPolicySensitivity({
                declaredFields: [],
                perturbations: [],
                evaluator: evalFn,
              });
              assertValidReport(emptyFieldsReport);
              assert.isFalse(emptyFieldsReport.accepted);
              assert.isTrue(
                hasCode(emptyFieldsReport, "empty-declared-fields")
              );
              assert.isTrue(hasCode(emptyFieldsReport, "empty-perturbations"));

              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 60);
      }),
    30_000
  );
};
