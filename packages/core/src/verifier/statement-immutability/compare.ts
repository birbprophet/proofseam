import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../../contract/index.ts";
import { parseStrictJson } from "../../contract/strict-json.ts";
import { isForbiddenKernelAxiom } from "../verdict-axioms.ts";
import { compareAdditiveModules } from "./compare-additive.ts";
import { compareMatchedModules } from "./compare-module.ts";
import { parseClaimEvidence } from "./evidence.ts";
import { normalizeOps } from "./normalize.ts";
import {
  ImmutabilityStatementsInput,
  type StatementImmutabilityActualDigests,
  type StatementImmutabilityFinding,
  StatementImmutabilityInput,
  type StatementImmutabilityPin,
  type StatementImmutabilityVerdict,
} from "./schema.ts";
import {
  buildVerdict,
  computeReceiptSetDigest,
  computeStatementsClosureDigest,
  specHashSetDigest,
  verdictOps,
} from "./verdict.ts";

const { normalizeReceipts, normalizeStatements } = normalizeOps;
const { failSingle } = verdictOps;

const { Array: A, Union: U } = S;
const STRICT = { onExcessProperty: "error" } as const;

export const compareStatementImmutability = (
  input: StatementImmutabilityInput
): StatementImmutabilityVerdict => {
  const violations: Array<StatementImmutabilityFinding> = [];
  const modulesCompared: Array<string> = [];
  const preservedTheorems: Array<string> = [];
  const addedTheorems: Array<string> = [];
  const strengthenedTheorems: Array<string> = [];

  const allowedList = input.allowedStandardAxioms ?? C.STANDARD_KERNEL_AXIOMS;
  for (const ax of allowedList) {
    if (isForbiddenKernelAxiom(ax)) {
      violations.push({
        code: "forbidden-gap",
        moduleName: "<policy>",
        message: `Forbidden axiom cannot be allowlisted: ${ax}`,
      });
    }
  }
  const allowedStd = new Set<string>(allowedList);

  const baseReceipts = normalizeReceipts(input.baseReceipt, "base", violations);
  const headReceipts = normalizeReceipts(input.headReceipt, "head", violations);
  const baseReceiptDigests = Arr.map(
    Arr.sortWith(baseReceipts, (r) => r.moduleName, Order.String),
    C.receiptDigest
  );
  const headReceiptDigests = Arr.map(
    Arr.sortWith(headReceipts, (r) => r.moduleName, Order.String),
    C.receiptDigest
  );

  const baseStmt = normalizeStatements(
    input.baseStatements,
    "base",
    violations
  );
  const headStmt = normalizeStatements(
    input.headStatements,
    "head",
    violations
  );
  if (
    (baseStmt.kind === "none") !== (headStmt.kind === "none") ||
    baseStmt.kind !== headStmt.kind
  ) {
    violations.push({
      code: "unmatched-receipt",
      moduleName: "<statements>",
      message:
        "Base and head statements must both be omitted or share the same representation",
    });
  }

  const pin = input.pinned;
  if (pin !== undefined) {
    if (pin.baseReceiptDigest !== undefined) {
      if (
        baseReceipts.length === 0 ||
        computeReceiptSetDigest(baseReceipts) !== pin.baseReceiptDigest
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned baseReceiptDigest mismatch",
        });
      }
    }
    if (pin.headReceiptDigest !== undefined) {
      if (
        headReceipts.length === 0 ||
        computeReceiptSetDigest(headReceipts) !== pin.headReceiptDigest
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned headReceiptDigest mismatch",
        });
      }
    }
    if (pin.baseSpecHash !== undefined) {
      if (
        baseReceipts.length === 0 ||
        specHashSetDigest(baseReceipts) !== pin.baseSpecHash
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned baseSpecHash mismatch",
        });
      }
    }
    if (pin.headSpecHash !== undefined) {
      if (
        headReceipts.length === 0 ||
        specHashSetDigest(headReceipts) !== pin.headSpecHash
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned headSpecHash mismatch",
        });
      }
    }
    if (pin.closureDigest !== undefined) {
      const derivedClosure =
        input.actualDigests?.closureDigest ??
        (headStmt.kind === "reports"
          ? computeStatementsClosureDigest(headStmt.list)
          : undefined);
      if (derivedClosure === undefined) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message:
            "Pinned closureDigest requires verifiable actualDigests.closureDigest or head StatementInspectReport",
        });
      } else if (derivedClosure !== pin.closureDigest) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: `Pinned closureDigest ${pin.closureDigest} != actual ${derivedClosure}`,
        });
      }
    }
    if (pin.patchDigest !== undefined) {
      const actualPatch = input.actualDigests?.patchDigest;
      if (actualPatch === undefined) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message:
            "Pinned patchDigest requires verifiable actualDigests.patchDigest",
        });
      } else if (actualPatch !== pin.patchDigest) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: `Pinned patchDigest ${pin.patchDigest} != actual ${actualPatch}`,
        });
      }
    }
  }

  const baseByMod = new Map(
    Arr.map(baseReceipts, (r) => [r.moduleName, r] as const)
  );
  const headByMod = new Map(
    Arr.map(headReceipts, (r) => [r.moduleName, r] as const)
  );

  if (
    baseReceipts.length === 1 &&
    headReceipts.length === 1 &&
    baseReceipts[0] !== undefined &&
    headReceipts[0] !== undefined &&
    baseReceipts[0].moduleName !== headReceipts[0].moduleName
  ) {
    violations.push({
      code: "unmatched-receipt",
      moduleName: headReceipts[0].moduleName,
      message: `Receipt module mismatch: base ${baseReceipts[0].moduleName} != head ${headReceipts[0].moduleName}`,
    });
  } else {
    compareMatchedModules({
      baseReceipts,
      headByMod,
      baseStmt,
      headStmt,
      pin,
      allowedStd,
      modulesCompared,
      preservedTheorems,
      addedTheorems,
      strengthenedTheorems,
      violations,
    });
    compareAdditiveModules({
      baseReceipts,
      headReceipts,
      baseByMod,
      headByMod,
      baseStmt,
      headStmt,
      pin,
      allowedStd,
      modulesCompared,
      addedTheorems,
      violations,
    });
  }

  const axiomsOf = new Map(
    Arr.flatMap(headReceipts, ({ moduleName, claims }) =>
      Arr.map(claims, (claim) => {
        const evidence = parseClaimEvidence(claim);
        return [
          `${moduleName}::${claim.name}`,
          Result.isSuccess(evidence) ? evidence.success.axioms : [],
        ] as const;
      })
    )
  );

  return buildVerdict({
    axiomsOf,
    modulesCompared,
    preservedTheorems,
    addedTheorems,
    strengthenedTheorems,
    violations,
    baseReceiptDigests,
    headReceiptDigests,
  });
};

export const evaluateStatementImmutabilityJson = (
  raw: string
): StatementImmutabilityVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return failSingle("invalid-receipt", "<input>", parsed.failure.message);
  const decoded = S.decodeUnknownResult(StatementImmutabilityInput)(
    parsed.success,
    STRICT
  );
  if (Result.isFailure(decoded))
    return failSingle(
      "invalid-receipt",
      "<input>",
      `Invalid statement immutability input: ${decoded.failure.message}`
    );
  return compareStatementImmutability(decoded.success);
};

const ReceiptOrList = U([C.VerificationReceipt, A(C.VerificationReceipt)]);

export const compareReceiptJsonPair = (input: {
  readonly baseReceiptJson: string;
  readonly headReceiptJson: string;
  readonly baseStatementsJson?: string | undefined;
  readonly headStatementsJson?: string | undefined;
  readonly pinned?: StatementImmutabilityPin | undefined;
  readonly actualDigests?: StatementImmutabilityActualDigests | undefined;
  readonly allowedStandardAxioms?: ReadonlyArray<string> | undefined;
}): StatementImmutabilityVerdict => {
  const bJson = parseStrictJson(input.baseReceiptJson);
  if (Result.isFailure(bJson))
    return failSingle(
      "invalid-receipt",
      "<base-receipt>",
      `Base receipt JSON error: ${bJson.failure.message}`
    );
  const hJson = parseStrictJson(input.headReceiptJson);
  if (Result.isFailure(hJson))
    return failSingle(
      "invalid-receipt",
      "<head-receipt>",
      `Head receipt JSON error: ${hJson.failure.message}`
    );
  const bDec = S.decodeUnknownResult(ReceiptOrList)(bJson.success, STRICT);
  if (Result.isFailure(bDec))
    return failSingle(
      "invalid-receipt",
      "<base-receipt>",
      `Invalid base VerificationReceipt: ${bDec.failure.message}`
    );
  const hDec = S.decodeUnknownResult(ReceiptOrList)(hJson.success, STRICT);
  if (Result.isFailure(hDec))
    return failSingle(
      "invalid-receipt",
      "<head-receipt>",
      `Invalid head VerificationReceipt: ${hDec.failure.message}`
    );

  let baseStatements: ImmutabilityStatementsInput | undefined;
  if (input.baseStatementsJson !== undefined) {
    const sJson = parseStrictJson(input.baseStatementsJson);
    if (Result.isFailure(sJson))
      return failSingle(
        "invalid-receipt",
        "<base-statements>",
        `Base statements JSON error: ${sJson.failure.message}`
      );
    const sDec = S.decodeUnknownResult(ImmutabilityStatementsInput)(
      sJson.success,
      STRICT
    );
    if (Result.isFailure(sDec))
      return failSingle(
        "invalid-receipt",
        "<base-statements>",
        `Invalid base statements: ${sDec.failure.message}`
      );
    baseStatements = sDec.success;
  }

  let headStatements: ImmutabilityStatementsInput | undefined;
  if (input.headStatementsJson !== undefined) {
    const sJson = parseStrictJson(input.headStatementsJson);
    if (Result.isFailure(sJson))
      return failSingle(
        "invalid-receipt",
        "<head-statements>",
        `Head statements JSON error: ${sJson.failure.message}`
      );
    const sDec = S.decodeUnknownResult(ImmutabilityStatementsInput)(
      sJson.success,
      STRICT
    );
    if (Result.isFailure(sDec))
      return failSingle(
        "invalid-receipt",
        "<head-statements>",
        `Invalid head statements: ${sDec.failure.message}`
      );
    headStatements = sDec.success;
  }

  return compareStatementImmutability({
    baseReceipt: bDec.success,
    headReceipt: hDec.success,
    ...(baseStatements === undefined ? {} : { baseStatements }),
    ...(headStatements === undefined ? {} : { headStatements }),
    ...(input.pinned === undefined ? {} : { pinned: input.pinned }),
    ...(input.actualDigests === undefined
      ? {}
      : { actualDigests: input.actualDigests }),
    ...(input.allowedStandardAxioms === undefined
      ? {}
      : { allowedStandardAxioms: input.allowedStandardAxioms }),
  });
};
