import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  checkPolicySensitivityUnknown,
  decodePolicySensitivityReport,
  POLICY_SENSITIVITY_SCHEMA_VERSION,
  type PolicySensitivityChangeKind,
  PolicySensitivityDiagnostic,
  type PolicySensitivityEvaluator,
  type PolicySensitivityPerturbation,
  PolicySensitivityReport,
  type PolicySensitivityViolationCode,
} from "../policy-sensitivity.ts";

export const FIELD_POOL = [
  "allowAxioms",
  "governedConfigModules",
  "liveStateCalls",
  "maxTcbLoc",
  "sandboxMode",
  "vacuityMode",
] as const;

export const parseJsonUnknown = S.decodeUnknownSync(
  S.fromJsonString(S.Unknown)
);
export const parseJsonRecord = S.decodeUnknownSync(
  S.fromJsonString(S.Record(S.String, S.Json))
);

export const isJsonObject = (v: unknown): v is Record<string, S.Json> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

export const callUntyped = (raw: unknown): PolicySensitivityReport =>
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

export const assertValidReport = (report: PolicySensitivityReport): void => {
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

export const modeFromIndex = (modeIdx: number): "status" | "code" | "both" => {
  if (modeIdx === 0) return "status";
  if (modeIdx === 1) return "code";
  return "both";
};

export const expectedKindForMode = (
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

export const policySensitivityOps = {
  hasCode,
  makeBasePolicy,
  makeFlipEvaluator,
  makePerturbations,
};
