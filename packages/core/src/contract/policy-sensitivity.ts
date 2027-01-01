import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  cloneJsonFresh,
  clonePolicyRecord,
  FORBIDDEN_POLICY_KEYS,
  isValidPolicyFieldName,
  policySensitivityJsonOps,
  safeErrorText,
  safeKeyLabel,
} from "./policy-sensitivity-json.ts";
import {
  computeReportDigest,
  diagnosticKey,
  inspectVerdict,
  POLICY_SENSITIVITY_SCHEMA_VERSION,
  PolicyFieldName,
  PolicySensitivityChangeKind,
  policySensitivityCheckOps,
  PolicySensitivityDiagnostic,
  type PolicySensitivityInput,
  policySensitivitySchemaOps,
  PolicyVerdict,
  type ReportBody,
  verdictToJson,
} from "./policy-sensitivity-schema.ts";
import { canonicalJson } from "./receipt.ts";
import { isPlainRecord, NonBlankWellFormedString } from "./seam-value.ts";
import { decodeStrict, kit, Nat, Sha256Digest } from "./text.ts";

export {
  POLICY_SENSITIVITY_SCHEMA_VERSION,
  PolicyFieldName,
  PolicySensitivityChangeKind,
  policySensitivityCheckOps,
  PolicySensitivityDiagnostic,
  PolicySensitivityViolationCode,
  PolicyVerdict,
  PolicyVerdictStatus,
  type PolicySensitivityEvaluator,
  type PolicySensitivityInput,
  type PolicySensitivityPerturbation,
} from "./policy-sensitivity-schema.ts";

const { checkReportStructure, classifyChange } = policySensitivityCheckOps;

const { Struct: St, Array: A, Literal: L } = S;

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

const checkReportInvariants = (
  r: PolicySensitivityReport
): string | undefined => {
  const structural = checkReportStructure(r);
  if (structural !== undefined) return structural;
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
    const val = policySensitivityJsonOps.validateAndCloneJson(
      desc.value,
      1,
      new WeakSet(),
      true
    );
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

interface SingleEvalSuccess {
  readonly ok: true;
  readonly verdict: PolicyVerdict;
  readonly canonicalVerdict: string;
}

interface SingleEvalFailure {
  readonly ok: false;
}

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
  const policyMutated = !policySensitivityJsonOps.sameJsonSnapshot(
    policy,
    policyClone,
    new WeakSet()
  );
  const inputMutated = !policySensitivityJsonOps.sameJsonSnapshot(
    input,
    inputClone,
    new WeakSet()
  );
  if (policyMutated || inputMutated) {
    const mutatedTarget = policySensitivityJsonOps.describeMutatedTarget(
      policyMutated,
      inputMutated
    );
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
          ? {
              field: policySensitivityJsonOps.safeWellFormed(
                item,
                "<invalid-field>"
              ),
            }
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
  const idProp = policySensitivityJsonOps.readOwnDataProp(raw, "id");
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
      perturbationId: policySensitivityJsonOps.safeWellFormed(
        idRaw,
        "<invalid-id>"
      ),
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
  const fieldProp = policySensitivityJsonOps.readOwnDataProp(raw, "field");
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
        field: policySensitivityJsonOps.safeWellFormed(
          field,
          "<invalid-field>"
        ),
        perturbationId: idRaw,
        message: `perturbation ${idRaw} targets undeclared policy field ${policySensitivityJsonOps.safeWellFormed(field, "<invalid-field>")}`,
      });
    }
  }

  const payloads = policySensitivitySchemaOps.extractPerturbationPayloads({
    raw,
    idRaw,
    declaredFields,
    declaredSet,
    push,
    inspectPolicy,
  });
  if (
    !ok ||
    !payloads.ok ||
    payloads.basePolicy === undefined ||
    payloads.perturbedPolicy === undefined
  )
    return undefined;
  const { basePolicy, perturbedPolicy, input } = payloads;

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

  const top = policySensitivitySchemaOps.validateRequestTopLevel({
    request,
    push,
    parseDeclaredFields,
  });
  if (!top.ok)
    return finalizeReport({
      declaredFields: top.declaredFields,
      witnessesByField,
      perturbationsChecked: 0,
      diagnostics,
    });
  const { declaredFields, perturbations, evaluator: invokeEvaluator } = top;
  const declaredSet = new Set<string>(declaredFields);
  const seenIds = new Set<string>();
  const validPerturbations: Array<ParsedPerturbation> = [];
  for (const raw of perturbations) {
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
    perturbationsChecked: perturbations.length,
    diagnostics,
  });
};
