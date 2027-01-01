import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const parseJsonUnknown = S.decodeUnknownSync(S.fromJsonString(S.Unknown));
const parseJsonRecord = S.decodeUnknownSync(
  S.fromJsonString(S.Record(S.String, S.Json))
);

export const isJsonRecord = (v: unknown): v is Record<string, S.Json> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

type MergeVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | ReadonlyArray<MergeVal>
  | { readonly [key: string]: MergeVal };

const mergeRecord = (
  base: Readonly<Record<string, S.Json>>,
  overrides: Readonly<Record<string, MergeVal>>
): Record<string, MergeVal> => {
  const out: Record<string, MergeVal> = {};
  for (const k of Rec.keys(base)) out[k] = base[k];
  for (const k of Rec.keys(overrides)) out[k] = overrides[k];
  return out;
};

const hasCode = (
  report: C.PolicySensitivityReport,
  code: C.PolicySensitivityViolationCode,
  field?: string
): boolean =>
  Arr.some(
    report.diagnostics,
    (d) => d.code === code && (field === undefined || d.field === field)
  );

export const assertValidReport = (report: C.PolicySensitivityReport): void => {
  assert.strictEqual(report.schemaVersion, C.POLICY_SENSITIVITY_SCHEMA_VERSION);
  assert.isTrue(S.is(C.PolicySensitivityReport)(report));
  const decoded = C.decodePolicySensitivityReport(
    parseJsonUnknown(JSON.stringify(report))
  );
  assert.isTrue(Result.isSuccess(decoded));
  if (Result.isSuccess(decoded))
    assert.deepStrictEqual(decoded.success, report);
};

const assertAllSensitive = (
  request: C.PolicySensitivityInput,
  expectedDiagnosticByField?: Readonly<Record<string, string>>
): C.PolicySensitivityReport => {
  const report = C.checkPolicySensitivity(request);
  assertValidReport(report);
  const expectedSorted = Arr.sort([...request.declaredFields], Order.String);
  assert.isTrue(report.accepted, JSON.stringify(report.diagnostics));
  assert.deepStrictEqual(report.declaredFields, expectedSorted);
  assert.deepStrictEqual(report.coveredFields, expectedSorted);
  assert.deepStrictEqual(report.deadFields, []);
  assert.strictEqual(report.witnesses.length, expectedSorted.length);
  for (const w of report.witnesses) {
    assert.notStrictEqual(
      w.baseVerdict.status,
      w.perturbedVerdict.status,
      `expected status flip for ${w.field}`
    );
    const expectedDiag = expectedDiagnosticByField?.[w.field];
    if (expectedDiag !== undefined) {
      const rejectVerdict =
        w.baseVerdict.status === "reject" ? w.baseVerdict : w.perturbedVerdict;
      assert.strictEqual(
        rejectVerdict.diagnosticCode,
        expectedDiag,
        `unexpected diagnostic for ${w.field}`
      );
    }
  }
  const reversed = C.checkPolicySensitivity({
    declaredFields: [...request.declaredFields].reverse(),
    perturbations: [...request.perturbations].reverse(),
    evaluator: request.evaluator,
  });
  assertValidReport(reversed);
  assert.deepStrictEqual(reversed, report);
  return report;
};

const assertDeadFieldRejected = (
  request: C.PolicySensitivityInput,
  deadField: string,
  baseDeadValue: S.Json,
  perturbedDeadValue: S.Json
): void => {
  const withDeadPerturbations: Array<C.PolicySensitivityPerturbation> = Arr.map(
    request.perturbations,
    (p) => ({
      ...p,
      basePolicy: { ...p.basePolicy, [deadField]: baseDeadValue },
      perturbedPolicy: { ...p.perturbedPolicy, [deadField]: baseDeadValue },
    })
  );
  const first = request.perturbations[0];
  assert.isDefined(first);
  withDeadPerturbations.push({
    id: `p-dead-${deadField}`,
    field: deadField,
    basePolicy: { ...first.basePolicy, [deadField]: baseDeadValue },
    perturbedPolicy: { ...first.basePolicy, [deadField]: perturbedDeadValue },
    input: first.input,
  });
  const report = C.checkPolicySensitivity({
    declaredFields: [...request.declaredFields, deadField],
    perturbations: withDeadPerturbations,
    evaluator: (policy, input) => {
      const stripped: Record<string, S.Json> = {};
      for (const f of request.declaredFields) {
        const val = policy[f];
        if (val !== undefined) stripped[f] = val;
      }
      return request.evaluator(stripped, input);
    },
  });
  assertValidReport(report);
  assert.isFalse(report.accepted);
  assert.deepStrictEqual(report.deadFields, [deadField]);
  assert.deepStrictEqual(
    report.coveredFields,
    Arr.sort([...request.declaredFields], Order.String)
  );
  assert.isTrue(hasCode(report, "dead-policy-field", deadField));
};

export const assertShadowKnobsRejected = (
  request: C.PolicySensitivityInput
): void => {
  const first = request.perturbations[0];
  assert.isDefined(first);

  const nonEnum = { ...first.basePolicy };
  Object.defineProperty(nonEnum, "hiddenKnob", {
    value: 1,
    enumerable: false,
    writable: true,
    configurable: true,
  });

  const symObj = { ...first.basePolicy };
  Object.defineProperty(symObj, Symbol("shadowKnob"), {
    value: 1,
    enumerable: true,
  });

  const accessorObj = { ...first.basePolicy };
  Object.defineProperty(accessorObj, "getterKnob", {
    get: () => 1,
    enumerable: true,
  });

  const protoJson = parseJsonRecord(
    Str.replace(/\}$/u, ',"__proto__":true}')(JSON.stringify(first.basePolicy))
  );

  const report = C.checkPolicySensitivity({
    declaredFields: request.declaredFields,
    perturbations: [
      {
        id: "shadow-enum",
        field: first.field,
        basePolicy: { ...first.basePolicy, extraKnob: 1 },
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-non-enum",
        field: first.field,
        basePolicy: nonEnum,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-sym",
        field: first.field,
        basePolicy: symObj,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-accessor",
        field: first.field,
        basePolicy: accessorObj,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-proto",
        field: first.field,
        basePolicy: protoJson,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
    ],
    evaluator: request.evaluator,
  });
  assertValidReport(report);
  assert.isFalse(report.accepted);
  assert.isTrue(hasCode(report, "undeclared-policy-field", "extraKnob"));
  assert.isTrue(hasCode(report, "undeclared-policy-field", "hiddenKnob"));
  assert.isTrue(
    hasCode(report, "undeclared-policy-field", "Symbol(shadowKnob)")
  );
  assert.isTrue(hasCode(report, "undeclared-policy-field", "getterKnob"));
  assert.isTrue(hasCode(report, "undeclared-policy-field", "__proto__"));
};

export const policySensitivityOps = {
  assertAllSensitive,
  assertDeadFieldRejected,
  hasCode,
  mergeRecord,
};
