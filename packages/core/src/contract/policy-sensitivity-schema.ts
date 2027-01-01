import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  isCallableEvaluator,
  isValidPolicyFieldName,
  policySensitivityJsonOps,
  safeKeyLabel,
} from "./policy-sensitivity-json.ts";
import { canonicalJson } from "./receipt.ts";
import { isPlainRecord, NonBlankWellFormedString } from "./seam-value.ts";
import {
  decodeStrict,
  digestOf,
  type Sha256Digest,
  strictlySortedStrings,
  WellFormedString,
  WellFormedText,
} from "./text.ts";

export const POLICY_SENSITIVITY_SCHEMA_VERSION =
  "policy-sensitivity/1" as const;

const { Struct: St, Literals: Lit, optionalKey: Opt } = S;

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

interface WitnessPairLike {
  readonly perturbationId: string;
  readonly field: PolicyFieldName;
  readonly baseValue: S.Json;
  readonly perturbedValue: S.Json;
  readonly input: S.Json;
  readonly baseVerdict: PolicyVerdict;
  readonly perturbedVerdict: PolicyVerdict;
  readonly changeKind: PolicySensitivityChangeKind;
}

export interface ReportBody {
  readonly schemaVersion: typeof POLICY_SENSITIVITY_SCHEMA_VERSION;
  readonly accepted: boolean;
  readonly declaredFields: ReadonlyArray<PolicyFieldName>;
  readonly coveredFields: ReadonlyArray<PolicyFieldName>;
  readonly deadFields: ReadonlyArray<PolicyFieldName>;
  readonly perturbationsChecked: number;
  readonly witnesses: ReadonlyArray<WitnessPairLike>;
  readonly diagnostics: ReadonlyArray<PolicySensitivityDiagnostic>;
}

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

export const diagnosticKey = (d: PolicySensitivityDiagnostic): string =>
  canonicalJson([d.code, d.field ?? "", d.perturbationId ?? "", d.message]);

export const verdictToJson = (v: PolicyVerdict): S.Json => ({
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

const witnessToJson = (w: WitnessPairLike): S.Json => ({
  perturbationId: w.perturbationId,
  field: w.field,
  baseValue: w.baseValue,
  perturbedValue: w.perturbedValue,
  input: w.input,
  baseVerdict: verdictToJson(w.baseVerdict),
  perturbedVerdict: verdictToJson(w.perturbedVerdict),
  changeKind: w.changeKind,
});

export const computeReportDigest = (body: ReportBody): Sha256Digest =>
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

const decodeVerdictStrict = decodeStrict(PolicyVerdict);

export const inspectVerdict = (
  raw: unknown
): Result.Result<PolicyVerdict, string> => {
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
    policySensitivityJsonOps.safeWellFormed(
      e.message,
      "invalid verdict schema"
    )
  );
};

export const policySensitivityCheckOps = {
  classifyChange: (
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
  },
  checkReportStructure: (r: ReportBody): string | undefined => {
    if (!strictlySortedStrings(r.declaredFields))
      return "declaredFields must be sorted and unique";
    if (!strictlySortedStrings(r.coveredFields))
      return "coveredFields must be sorted and unique";
    if (!strictlySortedStrings(r.deadFields))
      return "deadFields must be sorted and unique";
    if (
      r.coveredFields.length + r.deadFields.length !==
      r.declaredFields.length
    )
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
    if (
      r.accepted &&
      (r.deadFields.length > 0 || r.declaredFields.length === 0)
    )
      return "accepted requires non-empty declaredFields and zero deadFields";
    return undefined;
  },
};

export const policySensitivitySchemaOps = {
  extractPerturbationPayloads: (args: {
    readonly raw: Readonly<Record<string, unknown>>;
    readonly idRaw: string;
    readonly declaredFields: ReadonlyArray<PolicyFieldName>;
    readonly declaredSet: ReadonlySet<string>;
    readonly push: (d: PolicySensitivityDiagnostic) => void;
    readonly inspectPolicy: (
      raw: unknown,
      label: "basePolicy" | "perturbedPolicy",
      perturbationId: string,
      declaredFields: ReadonlyArray<PolicyFieldName>,
      declaredSet: ReadonlySet<string>,
      push: (d: PolicySensitivityDiagnostic) => void
    ) => Record<string, S.Json> | undefined;
  }): {
    readonly ok: boolean;
    readonly basePolicy: Record<string, S.Json> | undefined;
    readonly perturbedPolicy: Record<string, S.Json> | undefined;
    readonly input: S.Json;
  } => {
    const { raw, idRaw, declaredFields, declaredSet, push, inspectPolicy } =
      args;
    let ok = true;
    const baseProp = policySensitivityJsonOps.readOwnDataProp(
      raw,
      "basePolicy"
    );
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

    const pertProp = policySensitivityJsonOps.readOwnDataProp(
      raw,
      "perturbedPolicy"
    );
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

    const inputProp = policySensitivityJsonOps.readOwnDataProp(raw, "input");
    let input: S.Json = null;
    if (!inputProp.ok || !inputProp.present) {
      ok = false;
      push({
        code: "invalid-input",
        perturbationId: idRaw,
        message: inputProp.ok ? "missing input" : inputProp.reason,
      });
    } else {
      const validatedInput = policySensitivityJsonOps.validateAndCloneJson(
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
    return { ok, basePolicy, perturbedPolicy, input };
  },
  validateRequestTopLevel: (args: {
    readonly request: unknown;
    readonly push: (d: PolicySensitivityDiagnostic) => void;
    readonly parseDeclaredFields: (
      raw: ReadonlyArray<unknown>,
      push: (d: PolicySensitivityDiagnostic) => void
    ) => ReadonlyArray<PolicyFieldName>;
  }):
    | {
        readonly ok: true;
        readonly declaredFields: ReadonlyArray<PolicyFieldName>;
        readonly perturbations: ReadonlyArray<unknown>;
        readonly evaluator: (...args: ReadonlyArray<unknown>) => unknown;
      }
    | {
        readonly ok: false;
        readonly declaredFields: ReadonlyArray<PolicyFieldName>;
      } => {
    const { request, push, parseDeclaredFields } = args;
    if (!isPlainRecord(request)) {
      push({
        code: "invalid-input",
        message: "request must be a plain object",
      });
      return { ok: false, declaredFields: [] };
    }
    const fieldsProp = policySensitivityJsonOps.readOwnDataProp(
      request,
      "declaredFields"
    );
    const perturbationsProp = policySensitivityJsonOps.readOwnDataProp(
      request,
      "perturbations"
    );
    const evaluatorProp = policySensitivityJsonOps.readOwnDataProp(
      request,
      "evaluator"
    );
    if (
      !fieldsProp.ok ||
      !fieldsProp.present ||
      !Arr.isArray(fieldsProp.value)
    ) {
      push({
        code: "invalid-input",
        message: "declaredFields must be an array",
      });
      return { ok: false, declaredFields: [] };
    }
    const declaredFields = parseDeclaredFields(fieldsProp.value, push);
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
      return { ok: false, declaredFields };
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
      return { ok: false, declaredFields };
    }
    return {
      ok: true,
      declaredFields,
      perturbations: perturbationsProp.value,
      evaluator: evaluatorProp.value,
    };
  },
};
