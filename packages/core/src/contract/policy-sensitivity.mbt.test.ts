import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  checkPolicySensitivity,
  checkPolicySensitivityUnknown,
  decodePolicySensitivityReport,
  POLICY_SENSITIVITY_SCHEMA_VERSION,
  PolicyFieldName,
  PolicySensitivityChangeKind,
  PolicySensitivityDiagnostic,
  type PolicySensitivityEvaluator,
  type PolicySensitivityInput,
  type PolicySensitivityPerturbation,
  PolicySensitivityReport,
  PolicySensitivityViolationCode,
  PolicySensitivityWitnessPair,
  PolicyVerdict,
  PolicyVerdictStatus,
} from "./policy-sensitivity.ts";

const FIELD_POOL = [
  "allowAxioms",
  "governedConfigModules",
  "liveStateCalls",
  "maxTcbLoc",
  "sandboxMode",
  "vacuityMode",
] as const;

const parseJsonUnknown = S.decodeUnknownSync(S.fromJsonString(S.Unknown));
const parseJsonRecord = S.decodeUnknownSync(
  S.fromJsonString(S.Record(S.String, S.Json))
);

const isJsonObject = (v: unknown): v is Record<string, S.Json> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const callUntyped = (raw: unknown): PolicySensitivityReport =>
  checkPolicySensitivityUnknown(raw);

const hasCode = (
  report: PolicySensitivityReport,
  code: PolicySensitivityViolationCode,
  field?: string
): boolean =>
  Arr.some(
    report.diagnostics,
    (d) => d.code === code && (field === undefined || d.field === field)
  );

const assertValidReport = (report: PolicySensitivityReport): void => {
  assert.strictEqual(report.schemaVersion, POLICY_SENSITIVITY_SCHEMA_VERSION);
  assert.isTrue(S.is(PolicySensitivityReport)(report));
  assert.isTrue(
    Arr.every(report.diagnostics, (d) => S.is(PolicySensitivityDiagnostic)(d))
  );
  const decoded = decodePolicySensitivityReport(
    parseJsonUnknown(JSON.stringify(report))
  );
  assert.isTrue(Result.isSuccess(decoded));
  if (Result.isSuccess(decoded))
    assert.deepStrictEqual(decoded.success, report);
};

const makeBasePolicy = (
  fields: ReadonlyArray<string>,
  seed: number
): Record<string, S.Json> => {
  const out: Record<string, S.Json> = {};
  for (let i = 0; i < fields.length; i += 1) {
    const f = fields[i];
    if (f !== undefined) out[f] = seed + i * 10;
  }
  return out;
};

const modeFromIndex = (modeIdx: number): "status" | "code" | "both" => {
  if (modeIdx === 0) return "status";
  if (modeIdx === 1) return "code";
  return "both";
};

const expectedKindForMode = (
  mode: "status" | "code" | "both"
): PolicySensitivityChangeKind => {
  if (mode === "status") return "status-flip";
  if (mode === "code") return "diagnostic-code-change";
  return "status-and-diagnostic-change";
};

const makeFlipEvaluator =
  (
    activeFields: ReadonlySet<string>,
    mode: "status" | "code" | "both"
  ): PolicySensitivityEvaluator =>
  (policy, input) => {
    const target =
      isJsonObject(input) && typeof input["target"] === "string"
        ? input["target"]
        : "";
    const threshold =
      isJsonObject(input) && typeof input["threshold"] === "number"
        ? input["threshold"]
        : 0;
    const raw = policy[target];
    if (!activeFields.has(target))
      return {
        status: "accept",
        diagnosticCode: "base-ok",
        detail: `ignored-${JSON.stringify(raw ?? null)}`,
      };
    const triggered = typeof raw === "number" && raw > threshold;
    if (mode === "status")
      return triggered
        ? { status: "reject", diagnosticCode: "base-ok" }
        : { status: "accept", diagnosticCode: "base-ok" };
    if (mode === "code")
      return triggered
        ? { status: "reject", diagnosticCode: `triggered-${target}` }
        : { status: "reject", diagnosticCode: "base-ok" };
    return triggered
      ? { status: "reject", diagnosticCode: `triggered-${target}` }
      : { status: "accept", diagnosticCode: "base-ok" };
  };

const makePerturbations = (
  fields: ReadonlyArray<string>,
  basePolicy: Readonly<Record<string, S.Json>>,
  extraInert: boolean
): Array<PolicySensitivityPerturbation> => {
  const out: Array<PolicySensitivityPerturbation> = [];
  for (const field of fields) {
    const baseVal = basePolicy[field];
    const num = typeof baseVal === "number" ? baseVal : 0;
    if (extraInert)
      out.push({
        id: `a-inert-${field}`,
        field,
        basePolicy: { ...basePolicy },
        perturbedPolicy: { ...basePolicy, [field]: num - 1 },
        input: { target: field, threshold: num + 5 },
      });
    out.push({
      id: `p-${field}`,
      field,
      basePolicy: { ...basePolicy },
      perturbedPolicy: { ...basePolicy, [field]: num + 10 },
      input: { target: field, threshold: num + 5 },
    });
  }
  return out;
};

describe("PolicySensitivity detector MBT oracle", () => {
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
              const cyclic: Record<string, unknown> = {};
              cyclic["self"] = cyclic;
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
});
