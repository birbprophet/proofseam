import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  isExactFieldKey,
  isPlainRecord,
  NonBlankWellFormedString,
} from "./seam-value.ts";
import {
  decodeStrict,
  digestOf,
  kit,
  Nat,
  Sha256Digest,
  strictlySortedStrings,
  WellFormedString,
  WellFormedText,
} from "./text.ts";

export const POLICY_SENSITIVITY_SCHEMA_VERSION =
  "policy-sensitivity/1" as const;

const MAX_VALUE_DEPTH = 64;
const FORBIDDEN_POLICY_KEYS = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);
const FIELD_WHITESPACE_RE = /\s/u;

const isValidPolicyFieldName = (v: unknown): v is string =>
  isExactFieldKey(v) &&
  typeof v === "string" &&
  !FIELD_WHITESPACE_RE.test(v) &&
  !FORBIDDEN_POLICY_KEYS.has(v);

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

export const PolicyFieldName = NonBlankWellFormedString.check(
  S.makeFilter(
    (s: string) =>
      isValidPolicyFieldName(s) ||
      "policy field name must be an exact identifier without whitespace, wildcards, or prototype keys"
  )
);
export type PolicyFieldName = typeof PolicyFieldName.Type;

export const PolicyVerdictStatus = Lit(["accept", "reject"]);
export type PolicyVerdictStatus = typeof PolicyVerdictStatus.Type;

export const PolicyVerdict = St({
  status: PolicyVerdictStatus,
  diagnosticCode: Opt(NonBlankWellFormedString),
  detail: Opt(WellFormedText),
});
export type PolicyVerdict = typeof PolicyVerdict.Type;

export const PolicySensitivityChangeKind = Lit([
  "status-flip",
  "diagnostic-code-change",
  "status-and-diagnostic-change",
]);
export type PolicySensitivityChangeKind =
  typeof PolicySensitivityChangeKind.Type;

const classifyChange = (
  baseVerdict: PolicyVerdict,
  perturbedVerdict: PolicyVerdict
): PolicySensitivityChangeKind | undefined => {
  const statusChanged = baseVerdict.status !== perturbedVerdict.status;
  const codeChanged =
    baseVerdict.diagnosticCode !== perturbedVerdict.diagnosticCode;
  if (statusChanged && codeChanged) return "status-and-diagnostic-change";
  if (statusChanged) return "status-flip";
  if (codeChanged) return "diagnostic-code-change";
  return undefined;
};

export const PolicySensitivityViolationCode = Lit([
  "invalid-input",
  "empty-declared-fields",
  "empty-perturbations",
  "duplicate-declared-field",
  "duplicate-perturbation-id",
  "undeclared-policy-field",
  "missing-policy-field",
  "undeclared-target-field",
  "confounded-perturbation",
  "noop-perturbation",
  "invalid-verdict",
  "evaluator-threw",
  "nondeterministic-evaluator",
  "input-mutated",
  "dead-policy-field",
]);
export type PolicySensitivityViolationCode =
  typeof PolicySensitivityViolationCode.Type;

export const PolicySensitivityDiagnostic = St({
  code: PolicySensitivityViolationCode,
  field: Opt(WellFormedString),
  perturbationId: Opt(WellFormedString),
  message: WellFormedString,
});
export type PolicySensitivityDiagnostic =
  typeof PolicySensitivityDiagnostic.Type;

export const PolicySensitivityWitnessPair = St({
  perturbationId: NonBlankWellFormedString,
  field: PolicyFieldName,
  baseValue: S.Json,
  perturbedValue: S.Json,
  input: S.Json,
  baseVerdict: PolicyVerdict,
  perturbedVerdict: PolicyVerdict,
  changeKind: PolicySensitivityChangeKind,
}).check(
  S.makeFilter((w) => {
    if (canonicalJson(w.baseValue) === canonicalJson(w.perturbedValue))
      return "witness baseValue and perturbedValue must differ";
    const expected = classifyChange(w.baseVerdict, w.perturbedVerdict);
    if (expected === undefined)
      return "witness verdicts must differ in status or diagnosticCode";
    return w.changeKind === expected
      ? undefined
      : `witness changeKind must be ${expected}`;
  })
);
export type PolicySensitivityWitnessPair =
  typeof PolicySensitivityWitnessPair.Type;

interface ReportBody {
  readonly schemaVersion: typeof POLICY_SENSITIVITY_SCHEMA_VERSION;
  readonly accepted: boolean;
  readonly declaredFields: ReadonlyArray<PolicyFieldName>;
  readonly coveredFields: ReadonlyArray<PolicyFieldName>;
  readonly deadFields: ReadonlyArray<PolicyFieldName>;
  readonly perturbationsChecked: number;
  readonly witnesses: ReadonlyArray<PolicySensitivityWitnessPair>;
  readonly diagnostics: ReadonlyArray<PolicySensitivityDiagnostic>;
}

const diagnosticKey = (d: PolicySensitivityDiagnostic): string =>
  canonicalJson([d.code, d.field ?? "", d.perturbationId ?? "", d.message]);

const verdictToJson = (v: PolicyVerdict): S.Json => ({
  status: v.status,
  ...(v.diagnosticCode === undefined
    ? {}
    : { diagnosticCode: v.diagnosticCode }),
  ...(v.detail === undefined ? {} : { detail: v.detail }),
});

const diagnosticToJson = (d: PolicySensitivityDiagnostic): S.Json => ({
  code: d.code,
  ...(d.field === undefined ? {} : { field: d.field }),
  ...(d.perturbationId === undefined
    ? {}
    : { perturbationId: d.perturbationId }),
  message: d.message,
});

const witnessToJson = (w: PolicySensitivityWitnessPair): S.Json => ({
  perturbationId: w.perturbationId,
  field: w.field,
  baseValue: w.baseValue,
  perturbedValue: w.perturbedValue,
  input: w.input,
  baseVerdict: verdictToJson(w.baseVerdict),
  perturbedVerdict: verdictToJson(w.perturbedVerdict),
  changeKind: w.changeKind,
});

const computeReportDigest = (body: ReportBody): Sha256Digest =>
  digestOf("policy-sensitivity-report/1", [
    canonicalJson({
      schemaVersion: body.schemaVersion,
      accepted: body.accepted,
      declaredFields: [...body.declaredFields],
      coveredFields: [...body.coveredFields],
      deadFields: [...body.deadFields],
      perturbationsChecked: body.perturbationsChecked,
      witnesses: Arr.map(body.witnesses, witnessToJson),
      diagnostics: Arr.map(body.diagnostics, diagnosticToJson),
    }),
  ]);

const checkReportInvariants = (
  r: PolicySensitivityReport
): string | undefined => {
  if (!strictlySortedStrings(r.declaredFields))
    return "declaredFields must be sorted and unique";
  if (!strictlySortedStrings(r.coveredFields))
    return "coveredFields must be sorted and unique";
  if (!strictlySortedStrings(r.deadFields))
    return "deadFields must be sorted and unique";
  if (r.coveredFields.length + r.deadFields.length !== r.declaredFields.length)
    return "coveredFields and deadFields must partition declaredFields";
  const declaredSet = new Set(r.declaredFields);
  const deadSet = new Set(r.deadFields);
  const coveredSet = new Set(r.coveredFields);
  for (const f of r.coveredFields)
    if (!declaredSet.has(f) || deadSet.has(f))
      return "coveredFields must be a subset of declaredFields disjoint from deadFields";
  for (const f of r.deadFields) {
    if (!declaredSet.has(f))
      return "deadFields must be a subset of declaredFields";
    if (
      !Arr.some(
        r.diagnostics,
        (d) => d.code === "dead-policy-field" && d.field === f
      )
    )
      return "every dead field must have a dead-policy-field diagnostic";
  }
  if (!strictlySortedStrings(Arr.map(r.witnesses, (w) => w.field)))
    return "witnesses must have strictly sorted unique fields";
  if (r.witnesses.length !== r.coveredFields.length)
    return "witnesses must cover every field in coveredFields";
  for (const w of r.witnesses)
    if (!coveredSet.has(w.field))
      return "every witness field must be in coveredFields";
  for (let i = 1; i < r.diagnostics.length; i += 1) {
    const prev = r.diagnostics[i - 1];
    const curr = r.diagnostics[i];
    if (
      prev !== undefined &&
      curr !== undefined &&
      diagnosticKey(prev) > diagnosticKey(curr)
    )
      return "diagnostics must be sorted deterministically";
  }
  if (r.accepted !== (r.diagnostics.length === 0))
    return "accepted iff zero diagnostics";
  if (r.accepted && (r.deadFields.length > 0 || r.declaredFields.length === 0))
    return "accepted requires non-empty declaredFields and zero deadFields";
  if (
    r.reportDigest !==
    computeReportDigest({
      schemaVersion: r.schemaVersion,
      accepted: r.accepted,
      declaredFields: r.declaredFields,
      coveredFields: r.coveredFields,
      deadFields: r.deadFields,
      perturbationsChecked: r.perturbationsChecked,
      witnesses: r.witnesses,
      diagnostics: r.diagnostics,
    })
  )
    return "reportDigest does not match report body";
  return undefined;
};

export const PolicySensitivityReport = St({
  schemaVersion: L(POLICY_SENSITIVITY_SCHEMA_VERSION),
  accepted: S.Boolean,
  declaredFields: A(PolicyFieldName),
  coveredFields: A(PolicyFieldName),
  deadFields: A(PolicyFieldName),
  perturbationsChecked: Nat,
  witnesses: A(PolicySensitivityWitnessPair),
  diagnostics: A(PolicySensitivityDiagnostic),
  reportDigest: Sha256Digest,
}).check(S.makeFilter(checkReportInvariants));
export type PolicySensitivityReport = typeof PolicySensitivityReport.Type;

export const decodePolicySensitivityReport = decodeStrict(
  PolicySensitivityReport
);

export type PolicySensitivityEvaluator = (
  policy: Readonly<Record<string, S.Json>>,
  input: S.Json
) => PolicyVerdict;

export interface PolicySensitivityPerturbation {
  readonly id: string;
  readonly field: string;
  readonly basePolicy: Readonly<Record<string, S.Json>>;
  readonly perturbedPolicy: Readonly<Record<string, S.Json>>;
  readonly input: S.Json;
}

export interface PolicySensitivityInput {
  readonly declaredFields: ReadonlyArray<string>;
  readonly perturbations: ReadonlyArray<PolicySensitivityPerturbation>;
  readonly evaluator: PolicySensitivityEvaluator;
}

const decodeVerdictStrict = decodeStrict(PolicyVerdict);

const safeWellFormed = (raw: string, fallback: string): string =>
  raw.length > 0 && raw.isWellFormed() && !Str.includes("\0")(raw)
    ? raw
    : fallback;

const safeErrorText = (err: unknown): string => {
  try {
    if (err instanceof Error)
      return safeWellFormed(
        err.message === "" ? err.name : `${err.name}: ${err.message}`,
        "evaluator threw an error"
      );
    if (typeof err === "string")
      return safeWellFormed(err, "evaluator threw a non-well-formed string");
    return safeWellFormed(String(err), "evaluator threw a non-error value");
  } catch {
    return "evaluator threw an unprintable value";
  }
};

const safeKeyLabel = (key: string | symbol): string =>
  typeof key === "symbol"
    ? safeWellFormed(String(key), "<symbol>")
    : safeWellFormed(key, "<invalid-key>");

const readOwnDataProp = (
  obj: Readonly<Record<string, unknown>>,
  key: string
):
  | { readonly ok: true; readonly present: false }
  | { readonly ok: true; readonly present: true; readonly value: unknown }
  | { readonly ok: false; readonly reason: string } => {
  let desc: PropertyDescriptor | undefined;
  try {
    desc = Object.getOwnPropertyDescriptor(obj, key);
  } catch {
    return {
      ok: false,
      reason: `failed to inspect property ${safeKeyLabel(key)}`,
    };
  }
  if (desc === undefined) return { ok: true, present: false };
  if (desc.get !== undefined || desc.set !== undefined)
    return {
      ok: false,
      reason: `property ${safeKeyLabel(key)} must not be an accessor`,
    };
  return { ok: true, present: true, value: desc.value };
};

const validateAndCloneJson = (
  value: unknown,
  depth: number,
  seen: WeakSet<object>,
  rejectForbiddenKeys: boolean
): Result.Result<S.Json, string> => {
  if (depth > MAX_VALUE_DEPTH)
    return Result.fail("value exceeds maximum depth");
  if (value === null || typeof value === "boolean")
    return Result.succeed(value);
  if (typeof value === "number") {
    if (!Number.isFinite(value)) return Result.fail("number must be finite");
    if (Object.is(value, -0))
      return Result.fail("negative zero is not allowed");
    return Result.succeed(value);
  }
  if (typeof value === "string") {
    if (!value.isWellFormed())
      return Result.fail("string must be well-formed UTF-16");
    return Result.succeed(value);
  }
  if (typeof value !== "object")
    return Result.fail(`unsupported value type ${typeof value}`);
  if (seen.has(value)) return Result.fail("cyclic value is not allowed");
  seen.add(value);
  if (Arr.isArray(value)) {
    const proto: unknown = Object.getPrototypeOf(value);
    if (proto !== Array.prototype) {
      seen.delete(value);
      return Result.fail("array must use standard Array prototype");
    }
    const ownKeys = Reflect.ownKeys(value);
    for (const k of ownKeys) {
      if (k === "length") continue;
      if (typeof k === "symbol") {
        seen.delete(value);
        return Result.fail("array must not contain symbol properties");
      }
      const desc = Object.getOwnPropertyDescriptor(value, k);
      if (
        desc === undefined ||
        !desc.enumerable ||
        desc.get !== undefined ||
        desc.set !== undefined
      ) {
        seen.delete(value);
        return Result.fail(
          "array must not contain shadow or accessor properties"
        );
      }
    }
    const out: Array<S.Json> = [];
    for (let i = 0; i < value.length; i += 1) {
      const desc = Object.getOwnPropertyDescriptor(value, String(i));
      if (desc === undefined) {
        seen.delete(value);
        return Result.fail("sparse array is not allowed");
      }
      const elem = validateAndCloneJson(
        desc.value,
        depth + 1,
        seen,
        rejectForbiddenKeys
      );
      if (Result.isFailure(elem)) {
        seen.delete(value);
        return elem;
      }
      out.push(elem.success);
    }
    seen.delete(value);
    return Result.succeed(out);
  }
  if (!isPlainRecord(value)) {
    seen.delete(value);
    return Result.fail("object must be a plain record");
  }
  const ownKeys = Reflect.ownKeys(value);
  const out: Record<string, S.Json> = {};
  for (const key of ownKeys) {
    if (typeof key === "symbol") {
      seen.delete(value);
      return Result.fail("object must not contain symbol properties");
    }
    if (!key.isWellFormed()) {
      seen.delete(value);
      return Result.fail("object key must be well-formed UTF-16");
    }
    if (
      key === "__proto__" ||
      (rejectForbiddenKeys && FORBIDDEN_POLICY_KEYS.has(key))
    ) {
      seen.delete(value);
      return Result.fail(`forbidden object key ${safeKeyLabel(key)}`);
    }
    const desc = Object.getOwnPropertyDescriptor(value, key);
    if (
      desc === undefined ||
      !desc.enumerable ||
      desc.get !== undefined ||
      desc.set !== undefined
    ) {
      seen.delete(value);
      return Result.fail(
        "object must not contain shadow or accessor properties"
      );
    }
    const cloned = validateAndCloneJson(
      desc.value,
      depth + 1,
      seen,
      rejectForbiddenKeys
    );
    if (Result.isFailure(cloned)) {
      seen.delete(value);
      return cloned;
    }
    Object.defineProperty(out, key, {
      value: cloned.success,
      enumerable: true,
      writable: true,
      configurable: true,
    });
  }
  seen.delete(value);
  return Result.succeed(out);
};

const isJsonArrayValue = (value: S.Json): value is S.JsonArray =>
  Arr.isArray(value);

const isCallableEvaluator = (
  fn: unknown
): fn is (...args: ReadonlyArray<unknown>) => unknown =>
  typeof fn === "function";

const jsonObjectKeys = (obj: S.JsonObject): ReadonlyArray<string> =>
  Rec.keys<string, S.Json | undefined>(obj);

const cloneJsonFresh = (value: S.Json): S.Json => {
  if (value === null || typeof value !== "object") return value;
  if (isJsonArrayValue(value)) {
    const out: Array<S.Json> = [];
    for (const item of value) out.push(cloneJsonFresh(item));
    return out;
  }
  const out: Record<string, S.Json> = {};
  for (const key of jsonObjectKeys(value)) {
    const child = value[key];
    if (child !== undefined)
      Object.defineProperty(out, key, {
        value: cloneJsonFresh(child),
        enumerable: true,
        writable: true,
        configurable: true,
      });
  }
  return out;
};

const clonePolicyRecord = (
  policy: Readonly<Record<string, S.Json>>
): Record<string, S.Json> => {
  const out: Record<string, S.Json> = {};
  for (const key of Rec.keys(policy)) {
    const child = policy[key];
    if (child !== undefined)
      Object.defineProperty(out, key, {
        value: cloneJsonFresh(child),
        enumerable: true,
        writable: true,
        configurable: true,
      });
  }
  return out;
};

const sameJsonSnapshot = (
  expected: S.Json,
  actual: unknown,
  seen: WeakSet<object>
): boolean => {
  try {
    if (expected === null || typeof expected !== "object")
      return Object.is(expected, actual);
    if (typeof actual !== "object" || actual === null) return false;
    if (seen.has(actual)) return false;
    seen.add(actual);
    if (isJsonArrayValue(expected)) {
      if (!Arr.isArray(actual)) return false;
      if (Object.getPrototypeOf(actual) !== Array.prototype) return false;
      const lenDesc = Object.getOwnPropertyDescriptor(actual, "length");
      if (
        lenDesc === undefined ||
        lenDesc.value !== expected.length ||
        !lenDesc.writable ||
        lenDesc.enumerable ||
        lenDesc.configurable
      )
        return false;
      const ownKeys = Reflect.ownKeys(actual);
      if (ownKeys.length !== expected.length + 1) return false;
      for (let i = 0; i < expected.length; i += 1) {
        const desc = Object.getOwnPropertyDescriptor(actual, String(i));
        if (
          desc === undefined ||
          !desc.enumerable ||
          !desc.writable ||
          !desc.configurable ||
          desc.get !== undefined ||
          desc.set !== undefined
        )
          return false;
        const expElem = expected[i];
        if (
          expElem === undefined ||
          !sameJsonSnapshot(expElem, desc.value, seen)
        )
          return false;
      }
      seen.delete(actual);
      return true;
    }
    if (Arr.isArray(actual)) return false;
    if (Object.getPrototypeOf(actual) !== Object.prototype) return false;
    const expectedKeys = jsonObjectKeys(expected);
    const actualKeys = Reflect.ownKeys(actual);
    if (actualKeys.length !== expectedKeys.length) return false;
    for (const key of expectedKeys) {
      const desc = Object.getOwnPropertyDescriptor(actual, key);
      if (
        desc === undefined ||
        !desc.enumerable ||
        !desc.writable ||
        !desc.configurable ||
        desc.get !== undefined ||
        desc.set !== undefined
      )
        return false;
      const expVal = expected[key];
      if (expVal === undefined || !sameJsonSnapshot(expVal, desc.value, seen))
        return false;
    }
    seen.delete(actual);
    return true;
  } catch {
    return false;
  }
};

const inspectPolicy = (
  raw: unknown,
  label: "basePolicy" | "perturbedPolicy",
  perturbationId: string,
  declaredFields: ReadonlyArray<PolicyFieldName>,
  declaredSet: ReadonlySet<string>,
  push: (d: PolicySensitivityDiagnostic) => void
): Record<string, S.Json> | undefined => {
  if (!isPlainRecord(raw)) {
    push({
      code: "invalid-input",
      perturbationId,
      message: `${label} must be a plain object`,
    });
    return undefined;
  }
  let hasProblem = false;
  let ownKeys: Array<string | symbol>;
  try {
    ownKeys = Reflect.ownKeys(raw);
  } catch {
    push({
      code: "invalid-input",
      perturbationId,
      message: `failed to enumerate keys on ${label}`,
    });
    return undefined;
  }
  const cloned: Record<string, S.Json> = {};
  for (const key of ownKeys) {
    if (typeof key === "symbol") {
      hasProblem = true;
      push({
        code: "undeclared-policy-field",
        field: safeKeyLabel(key),
        perturbationId,
        message: `${label} contains undeclared symbol property ${safeKeyLabel(key)}`,
      });
      continue;
    }
    const labelKey = safeKeyLabel(key);
    if (FORBIDDEN_POLICY_KEYS.has(key) || !declaredSet.has(key)) {
      hasProblem = true;
      push({
        code: "undeclared-policy-field",
        field: labelKey,
        perturbationId,
        message: `${label} contains undeclared or shadow field ${labelKey}`,
      });
      continue;
    }
    const desc = Object.getOwnPropertyDescriptor(raw, key);
    if (
      desc === undefined ||
      !desc.enumerable ||
      desc.get !== undefined ||
      desc.set !== undefined
    ) {
      hasProblem = true;
      push({
        code: "undeclared-policy-field",
        field: labelKey,
        perturbationId,
        message: `${label} field ${labelKey} must be an enumerable data property`,
      });
      continue;
    }
    const val = validateAndCloneJson(desc.value, 1, new WeakSet(), true);
    if (Result.isFailure(val)) {
      hasProblem = true;
      push({
        code: "invalid-input",
        field: labelKey,
        perturbationId,
        message: `${label} field ${labelKey} is invalid: ${val.failure}`,
      });
      continue;
    }
    Object.defineProperty(cloned, key, {
      value: val.success,
      enumerable: true,
      writable: true,
      configurable: true,
    });
  }
  for (const field of declaredFields) {
    if (!Rec.has(raw, field)) {
      hasProblem = true;
      push({
        code: "missing-policy-field",
        field,
        perturbationId,
        message: `${label} is missing declared field ${field}`,
      });
    }
  }
  return hasProblem ? undefined : cloned;
};

const inspectVerdict = (raw: unknown): Result.Result<PolicyVerdict, string> => {
  if (!isPlainRecord(raw)) return Result.fail("verdict must be a plain object");
  const snapshot: Record<string, unknown> = {};
  let ownKeys: Array<string | symbol>;
  try {
    ownKeys = Reflect.ownKeys(raw);
  } catch {
    return Result.fail("failed to inspect verdict properties");
  }
  for (const key of ownKeys) {
    if (typeof key === "symbol")
      return Result.fail("verdict must not contain symbol properties");
    let desc: PropertyDescriptor | undefined;
    try {
      desc = Object.getOwnPropertyDescriptor(raw, key);
    } catch {
      return Result.fail(
        `failed to read verdict descriptor for ${safeKeyLabel(key)}`
      );
    }
    if (
      desc === undefined ||
      !desc.enumerable ||
      desc.get !== undefined ||
      desc.set !== undefined
    )
      return Result.fail(
        `verdict property ${safeKeyLabel(key)} must be an enumerable data property`
      );
    Object.defineProperty(snapshot, key, {
      value: desc.value,
      enumerable: true,
      writable: true,
      configurable: true,
    });
  }
  return Result.mapError(decodeVerdictStrict(snapshot), (e) =>
    safeWellFormed(e.message, "invalid verdict schema")
  );
};

interface SingleEvalSuccess {
  readonly ok: true;
  readonly verdict: PolicyVerdict;
  readonly canonicalVerdict: string;
}

interface SingleEvalFailure {
  readonly ok: false;
}

const describeMutatedTarget = (
  policyMutated: boolean,
  inputMutated: boolean
): string => {
  if (policyMutated && inputMutated) return "policy and input";
  return policyMutated ? "policy" : "input";
};

const runSingleEvaluation = (
  evaluator: (...args: ReadonlyArray<unknown>) => unknown,
  policy: Readonly<Record<string, S.Json>>,
  input: S.Json,
  label: "base" | "perturbed",
  perturbationId: string,
  field: string,
  push: (d: PolicySensitivityDiagnostic) => void
): SingleEvalSuccess | SingleEvalFailure => {
  const policyClone = clonePolicyRecord(policy);
  const inputClone = cloneJsonFresh(input);
  let rawVerdict: unknown;
  let threw = false;
  try {
    rawVerdict = evaluator(policyClone, inputClone);
  } catch (err) {
    threw = true;
    push({
      code: "evaluator-threw",
      field,
      perturbationId,
      message: `evaluator threw on ${label} evaluation: ${safeErrorText(err)}`,
    });
  }
  const policyMutated = !sameJsonSnapshot(policy, policyClone, new WeakSet());
  const inputMutated = !sameJsonSnapshot(input, inputClone, new WeakSet());
  if (policyMutated || inputMutated) {
    const mutatedTarget = describeMutatedTarget(policyMutated, inputMutated);
    push({
      code: "input-mutated",
      field,
      perturbationId,
      message: `evaluator mutated ${mutatedTarget} during ${label} evaluation`,
    });
    if (threw) return { ok: false };
    const verdictAfterMutation = inspectVerdict(rawVerdict);
    if (Result.isFailure(verdictAfterMutation))
      push({
        code: "invalid-verdict",
        field,
        perturbationId,
        message: `evaluator returned invalid verdict on ${label} evaluation: ${verdictAfterMutation.failure}`,
      });
    return { ok: false };
  }
  if (threw) return { ok: false };
  const parsed = inspectVerdict(rawVerdict);
  if (Result.isFailure(parsed)) {
    push({
      code: "invalid-verdict",
      field,
      perturbationId,
      message: `evaluator returned invalid verdict on ${label} evaluation: ${parsed.failure}`,
    });
    return { ok: false };
  }
  return {
    ok: true,
    verdict: parsed.success,
    canonicalVerdict: canonicalJson(verdictToJson(parsed.success)),
  };
};

const finalizeReport = (params: {
  readonly declaredFields: ReadonlyArray<PolicyFieldName>;
  readonly witnessesByField: ReadonlyMap<string, PolicySensitivityWitnessPair>;
  readonly perturbationsChecked: number;
  readonly diagnostics: ReadonlyArray<PolicySensitivityDiagnostic>;
}): PolicySensitivityReport => {
  const declaredFields = Arr.sort(params.declaredFields, Order.String);
  const coveredFields: Array<PolicyFieldName> = [];
  const deadFields: Array<PolicyFieldName> = [];
  const witnesses: Array<PolicySensitivityWitnessPair> = [];
  const allDiagnostics: Array<PolicySensitivityDiagnostic> = [
    ...params.diagnostics,
  ];
  for (const field of declaredFields) {
    const witness = params.witnessesByField.get(field);
    if (witness !== undefined) {
      coveredFields.push(field);
      witnesses.push(witness);
    } else {
      deadFields.push(field);
      allDiagnostics.push({
        code: "dead-policy-field",
        field,
        message: `declared policy field ${field} has no valid counterfactual witness changing accept/reject or diagnosticCode`,
      });
    }
  }
  const sortedDiagnostics = kit.sortBy(allDiagnostics, diagnosticKey);
  const body: ReportBody = {
    schemaVersion: POLICY_SENSITIVITY_SCHEMA_VERSION,
    accepted: sortedDiagnostics.length === 0,
    declaredFields,
    coveredFields,
    deadFields,
    perturbationsChecked: params.perturbationsChecked,
    witnesses,
    diagnostics: sortedDiagnostics,
  };
  return {
    ...body,
    reportDigest: computeReportDigest(body),
  };
};

interface ParsedPerturbation {
  readonly id: string;
  readonly field: string;
  readonly basePolicy: Record<string, S.Json>;
  readonly perturbedPolicy: Record<string, S.Json>;
  readonly input: S.Json;
}

const parseDeclaredFields = (
  raw: ReadonlyArray<unknown>,
  push: (d: PolicySensitivityDiagnostic) => void
): ReadonlyArray<PolicyFieldName> => {
  const seen = new Set<string>();
  const unique: Array<PolicyFieldName> = [];
  for (const item of raw) {
    if (typeof item !== "string" || !isValidPolicyFieldName(item)) {
      push({
        code: "invalid-input",
        ...(typeof item === "string"
          ? { field: safeWellFormed(item, "<invalid-field>") }
          : {}),
        message: "declared policy field name is invalid",
      });
      continue;
    }
    if (seen.has(item)) {
      push({
        code: "duplicate-declared-field",
        field: item,
        message: `declared policy field ${item} appears more than once`,
      });
      continue;
    }
    seen.add(item);
    unique.push(item);
  }
  return Arr.sort(unique, Order.String);
};

const parsePerturbation = (
  raw: unknown,
  declaredFields: ReadonlyArray<PolicyFieldName>,
  declaredSet: ReadonlySet<string>,
  seenIds: Set<string>,
  push: (d: PolicySensitivityDiagnostic) => void
): ParsedPerturbation | undefined => {
  if (!isPlainRecord(raw)) {
    push({
      code: "invalid-input",
      message: "perturbation entry must be a plain object",
    });
    return undefined;
  }
  const idProp = readOwnDataProp(raw, "id");
  if (!idProp.ok || !idProp.present || typeof idProp.value !== "string") {
    push({
      code: "invalid-input",
      message: "perturbation id must be a non-blank well-formed string",
    });
    return undefined;
  }
  const idRaw = idProp.value;
  if (
    !idRaw.isWellFormed() ||
    Str.trim(idRaw) === "" ||
    Str.includes("\0")(idRaw)
  ) {
    push({
      code: "invalid-input",
      perturbationId: safeWellFormed(idRaw, "<invalid-id>"),
      message: "perturbation id must be a non-blank well-formed string",
    });
    return undefined;
  }
  if (seenIds.has(idRaw)) {
    push({
      code: "duplicate-perturbation-id",
      perturbationId: idRaw,
      message: `perturbation id ${idRaw} appears more than once`,
    });
    return undefined;
  }
  seenIds.add(idRaw);

  let ok = true;
  const fieldProp = readOwnDataProp(raw, "field");
  let field = "";
  if (
    !fieldProp.ok ||
    !fieldProp.present ||
    typeof fieldProp.value !== "string"
  ) {
    ok = false;
    push({
      code: "invalid-input",
      perturbationId: idRaw,
      message: "perturbation field must be a string",
    });
  } else {
    field = fieldProp.value;
    if (!declaredSet.has(field)) {
      ok = false;
      push({
        code: "undeclared-target-field",
        field: safeWellFormed(field, "<invalid-field>"),
        perturbationId: idRaw,
        message: `perturbation ${idRaw} targets undeclared policy field ${safeWellFormed(field, "<invalid-field>")}`,
      });
    }
  }

  const baseProp = readOwnDataProp(raw, "basePolicy");
  const basePolicy =
    baseProp.ok && baseProp.present
      ? inspectPolicy(
          baseProp.value,
          "basePolicy",
          idRaw,
          declaredFields,
          declaredSet,
          push
        )
      : undefined;
  if (!baseProp.ok || !baseProp.present) {
    ok = false;
    push({
      code: "invalid-input",
      perturbationId: idRaw,
      message: baseProp.ok ? "missing basePolicy" : baseProp.reason,
    });
  } else if (basePolicy === undefined) {
    ok = false;
  }

  const pertProp = readOwnDataProp(raw, "perturbedPolicy");
  const perturbedPolicy =
    pertProp.ok && pertProp.present
      ? inspectPolicy(
          pertProp.value,
          "perturbedPolicy",
          idRaw,
          declaredFields,
          declaredSet,
          push
        )
      : undefined;
  if (!pertProp.ok || !pertProp.present) {
    ok = false;
    push({
      code: "invalid-input",
      perturbationId: idRaw,
      message: pertProp.ok ? "missing perturbedPolicy" : pertProp.reason,
    });
  } else if (perturbedPolicy === undefined) {
    ok = false;
  }

  const inputProp = readOwnDataProp(raw, "input");
  let input: S.Json = null;
  if (!inputProp.ok || !inputProp.present) {
    ok = false;
    push({
      code: "invalid-input",
      perturbationId: idRaw,
      message: inputProp.ok ? "missing input" : inputProp.reason,
    });
  } else {
    const validatedInput = validateAndCloneJson(
      inputProp.value,
      0,
      new WeakSet(),
      false
    );
    if (Result.isFailure(validatedInput)) {
      ok = false;
      push({
        code: "invalid-input",
        perturbationId: idRaw,
        message: `perturbation ${idRaw} input is invalid: ${validatedInput.failure}`,
      });
    } else {
      input = validatedInput.success;
    }
  }

  if (!ok || basePolicy === undefined || perturbedPolicy === undefined)
    return undefined;

  const changedFields: Array<string> = [];
  for (const declared of declaredFields) {
    const baseVal = basePolicy[declared];
    const pertVal = perturbedPolicy[declared];
    if (
      baseVal !== undefined &&
      pertVal !== undefined &&
      canonicalJson(baseVal) !== canonicalJson(pertVal)
    )
      changedFields.push(declared);
  }
  if (changedFields.length === 0) {
    push({
      code: "noop-perturbation",
      field,
      perturbationId: idRaw,
      message: `perturbation ${idRaw} does not modify any policy field`,
    });
    return undefined;
  }
  if (changedFields.length > 1 || changedFields[0] !== field) {
    push({
      code: "confounded-perturbation",
      field,
      perturbationId: idRaw,
      message: `perturbation ${idRaw} expected only ${field} to vary, observed ${Arr.join(changedFields, ",")}`,
    });
    return undefined;
  }
  return { id: idRaw, field, basePolicy, perturbedPolicy, input };
};

export const checkPolicySensitivity = (
  request: PolicySensitivityInput
): PolicySensitivityReport => checkPolicySensitivityUnknown(request);

export const checkPolicySensitivityUnknown = (
  request: unknown
): PolicySensitivityReport => {
  const diagnostics: Array<PolicySensitivityDiagnostic> = [];
  const push = (d: PolicySensitivityDiagnostic): void => {
    diagnostics.push(d);
  };
  const witnessesByField = new Map<string, PolicySensitivityWitnessPair>();

  if (!isPlainRecord(request)) {
    push({
      code: "invalid-input",
      message: "request must be a plain object",
    });
    return finalizeReport({
      declaredFields: [],
      witnessesByField,
      perturbationsChecked: 0,
      diagnostics,
    });
  }

  const fieldsProp = readOwnDataProp(request, "declaredFields");
  const perturbationsProp = readOwnDataProp(request, "perturbations");
  const evaluatorProp = readOwnDataProp(request, "evaluator");

  if (!fieldsProp.ok || !fieldsProp.present || !Arr.isArray(fieldsProp.value)) {
    push({
      code: "invalid-input",
      message: "declaredFields must be an array",
    });
    return finalizeReport({
      declaredFields: [],
      witnessesByField,
      perturbationsChecked: 0,
      diagnostics,
    });
  }

  const declaredFields = parseDeclaredFields(fieldsProp.value, push);
  const declaredSet = new Set<string>(declaredFields);
  if (declaredFields.length === 0)
    push({
      code: "empty-declared-fields",
      message: "declaredFields must contain at least one valid policy field",
    });

  if (
    !perturbationsProp.ok ||
    !perturbationsProp.present ||
    !Arr.isArray(perturbationsProp.value)
  ) {
    push({
      code: "invalid-input",
      message: "perturbations must be an array",
    });
    return finalizeReport({
      declaredFields,
      witnessesByField,
      perturbationsChecked: 0,
      diagnostics,
    });
  }

  if (perturbationsProp.value.length === 0)
    push({
      code: "empty-perturbations",
      message: "perturbations must contain at least one counterfactual pair",
    });

  if (
    !evaluatorProp.ok ||
    !evaluatorProp.present ||
    !isCallableEvaluator(evaluatorProp.value)
  ) {
    push({
      code: "invalid-input",
      message: "evaluator must be a function",
    });
    return finalizeReport({
      declaredFields,
      witnessesByField,
      perturbationsChecked: 0,
      diagnostics,
    });
  }

  const invokeEvaluator = evaluatorProp.value;
  const seenIds = new Set<string>();
  const validPerturbations: Array<ParsedPerturbation> = [];
  for (const raw of perturbationsProp.value) {
    const parsed = parsePerturbation(
      raw,
      declaredFields,
      declaredSet,
      seenIds,
      push
    );
    if (parsed !== undefined) validPerturbations.push(parsed);
  }

  const orderedPerturbations = kit.sortBy(validPerturbations, (p) => p.id);
  for (const p of orderedPerturbations) {
    const base1 = runSingleEvaluation(
      invokeEvaluator,
      p.basePolicy,
      p.input,
      "base",
      p.id,
      p.field,
      push
    );
    if (!base1.ok) continue;
    const pert1 = runSingleEvaluation(
      invokeEvaluator,
      p.perturbedPolicy,
      p.input,
      "perturbed",
      p.id,
      p.field,
      push
    );
    if (!pert1.ok) continue;
    const pert2 = runSingleEvaluation(
      invokeEvaluator,
      p.perturbedPolicy,
      p.input,
      "perturbed",
      p.id,
      p.field,
      push
    );
    if (!pert2.ok) continue;
    const base2 = runSingleEvaluation(
      invokeEvaluator,
      p.basePolicy,
      p.input,
      "base",
      p.id,
      p.field,
      push
    );
    if (!base2.ok) continue;

    if (
      base1.canonicalVerdict !== base2.canonicalVerdict ||
      pert1.canonicalVerdict !== pert2.canonicalVerdict
    ) {
      push({
        code: "nondeterministic-evaluator",
        field: p.field,
        perturbationId: p.id,
        message: `evaluator returned inconsistent verdicts across ABBA repeatability checks for ${p.id}`,
      });
      continue;
    }

    const changeKind = classifyChange(base1.verdict, pert1.verdict);
    if (changeKind === undefined) continue;
    const baseValue = p.basePolicy[p.field];
    const perturbedValue = p.perturbedPolicy[p.field];
    if (baseValue === undefined || perturbedValue === undefined) continue;
    if (!witnessesByField.has(p.field))
      witnessesByField.set(p.field, {
        perturbationId: p.id,
        field: p.field,
        baseValue,
        perturbedValue,
        input: p.input,
        baseVerdict: base1.verdict,
        perturbedVerdict: pert1.verdict,
        changeKind,
      });
  }

  return finalizeReport({
    declaredFields,
    witnessesByField,
    perturbationsChecked: perturbationsProp.value.length,
    diagnostics,
  });
};
