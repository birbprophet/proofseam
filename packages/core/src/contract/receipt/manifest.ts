import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";

import {
  AssuranceRung,
  Sha256Digest as H,
  WellFormedString as NE,
  Nat,
  ToolchainPin,
  digestOf,
  kit,
  satisfiesRung,
  strictlySortedStrings,
} from "../text.ts";
import { receiptDigest } from "./digest.ts";
import { AssuranceStatus, AssumptionsLedger, IntentLedger } from "./ledgers.ts";
import { TheoremSignature } from "./realization.ts";
import {
  CaseId,
  VerificationReceipt,
  receiptDischargesAll,
} from "./verification.ts";

const { Struct: St, Array: A, makeFilter: F } = S;
const { Literals: Lit, optionalKey: Opt, Literal: L } = S;
const { keysSorted, sortBy } = kit;
export const AssuranceSource = St({ path: NE, digest: H });
export const AssuranceTheorem = St({ name: NE, digest: H });
export const AssuranceArtifact = St({
  path: NE,
  role: Lit(["realized", "verified"]),
  digest: H,
});
export const DifferentialVectorDigest = St({ caseId: CaseId, digest: H });
export type DifferentialVectorDigest = typeof DifferentialVectorDigest.Type;
type AssuranceBody = Omit<
  AssuranceManifest,
  "manifestDigest" | "specSources"
> & { readonly specSources: ReadonlyArray<typeof AssuranceSource.Type> };
type AssuranceInput = Omit<
  AssuranceBody,
  "schemaVersion" | "status" | "allowedExternalDeps" | "vectorCount"
> & {
  readonly status?: AssuranceStatus;
  readonly allowedExternalDeps?: ReadonlyArray<string>;
  readonly receipt?: VerificationReceipt;
  readonly rung?: AssuranceRung;
};
const bodyDigest = (b: AssuranceBody) =>
  digestOf("assurance-manifest", [
    b.schemaVersion,
    b.status,
    b.moduleName,
    Arr.map(b.specSources, (s) => [s.path, s.digest]),
    Arr.map(b.theorems, (t) => [t.name, t.digest]),
    b.receiptDigest,
    Arr.map(b.artifacts, (a) => [a.path, a.role, a.digest]),
    [b.toolchain.toolchain, b.toolchain.backend, b.toolchain.kernelVersion],
    b.allowedExternalDeps,
    [b.assumptions.status, b.assumptions.sealed, b.assumptions.ledgerDigest],
    b.intent.ledgerDigest,
    b.vectorCount,
    Arr.map(b.differentialVectors, (v) => [v.caseId, v.digest]),
    ...(b.rung === undefined ? [] : [["rung", b.rung]]),
  ]);
export const solidSpecHash = (
  m: Pick<AssuranceManifest, "moduleName" | "specSources" | "theorems">
) =>
  digestOf("solid-spec/1", [
    m.moduleName,
    Arr.map(
      sortBy(m.specSources, (s) => s.path),
      (s) => [s.path, s.digest]
    ),
    Arr.map(
      sortBy(m.theorems, (t) => t.name),
      (t) => [t.name, t.digest]
    ),
  ]);
const canonical = (b: AssuranceBody) =>
  keysSorted(b.specSources, (s) => s.path) &&
  keysSorted(b.theorems, (t) => t.name) &&
  keysSorted(b.artifacts, (a) => a.path) &&
  strictlySortedStrings(b.allowedExternalDeps) &&
  keysSorted(b.differentialVectors, (v) => v.caseId);
const validSeal = (b: AssuranceBody) =>
  b.vectorCount === b.differentialVectors.length &&
  (b.status === "verified"
    ? b.vectorCount >= 1 &&
      b.theorems.length >= 1 &&
      b.artifacts.length >= 1 &&
      b.assumptions.status === "verified" &&
      b.assumptions.sealed
    : b.status !== "assumed" || b.assumptions.status === "assumed");
export const AssuranceManifest = St({
  schemaVersion: L("assurance/2"),
  status: AssuranceStatus,
  moduleName: NE,
  specSources: S.NonEmptyArray(AssuranceSource),
  theorems: A(AssuranceTheorem),
  receiptDigest: H,
  artifacts: A(AssuranceArtifact),
  toolchain: ToolchainPin,
  allowedExternalDeps: A(NE),
  assumptions: AssumptionsLedger,
  intent: IntentLedger,
  differentialVectors: A(DifferentialVectorDigest),
  vectorCount: Nat,
  rung: Opt(AssuranceRung),
  manifestDigest: H,
}).check(
  F((m) => {
    if (!canonical(m)) return "non-canonical order or duplicate key";
    if (m.manifestDigest !== bodyDigest(m)) return "manifest digest mismatch";
    if (!validSeal(m))
      return "assurance seal requires proved theorems, artifacts, vectors and matching assumptions status";
    if (
      m.rung !== undefined &&
      m.status !== "verified" &&
      !(m.vectorCount >= 1 && m.rung === "Differential")
    )
      return "assurance rung exceeds evidence ceiling";
    return true;
  })
);
export type AssuranceManifest = typeof AssuranceManifest.Type;
export const theoremSignatureDigest = (t: TheoremSignature) =>
  digestOf("theorem-signature/1", [
    t.name,
    t.statementHash,
    t.statement,
    Arr.dedupe(Arr.sort(t.allowedAxioms, Order.String)),
  ]);
const receiptProved = (
  r: VerificationReceipt,
  thms: ReadonlyArray<{ readonly name: string }>
) => {
  const proven = new Set(
    Arr.map(
      Arr.filter(r.claims, (c) => c.status === "proven"),
      (c) => c.name
    )
  );
  return proven.size >= 1 && Arr.every(thms, (t) => proven.has(t.name));
};
const schemaFail = (message: string, value: unknown) =>
  Result.fail(
    new S.SchemaError(new SchemaIssue.InvalidValue({ message }, value))
  );
const deriveStatus = (
  eligible: boolean,
  a: AssumptionsLedger
): AssuranceStatus => {
  if (eligible) return "verified";
  return a.status === "assumed" ? "assumed" : "inconclusive";
};
export const makeAssuranceManifest = (
  input: AssuranceInput
): Result.Result<AssuranceManifest, S.SchemaError> => {
  const { receipt, rung, ...rest } = input;
  if (receipt !== undefined) {
    const decoded = S.decodeResult(VerificationReceipt)(receipt);
    if (Result.isFailure(decoded)) return Result.fail(decoded.failure);
  }
  const differentialVectors = sortBy(rest.differentialVectors, (v) => v.caseId);
  const vectorCount = differentialVectors.length;
  const sortedTheorems = sortBy(rest.theorems, (t) => t.name);
  const receiptOk =
    receipt === undefined ||
    (receiptDigest(receipt) === rest.receiptDigest &&
      receipt.moduleName === rest.moduleName &&
      receipt.mode !== "diagnostic" &&
      (receipt.rung === undefined || receipt.rung === "Kernel-Proven") &&
      receiptDischargesAll(receipt) &&
      receiptProved(receipt, sortedTheorems));
  const eligible =
    receiptOk &&
    sortedTheorems.length >= 1 &&
    rest.artifacts.length >= 1 &&
    vectorCount >= 1 &&
    rest.assumptions.status === "verified" &&
    rest.assumptions.sealed;
  const body: AssuranceBody = {
    ...rest,
    schemaVersion: "assurance/2",
    status: rest.status ?? deriveStatus(eligible, rest.assumptions),
    specSources: sortBy(rest.specSources, (s) => s.path),
    theorems: sortedTheorems,
    artifacts: sortBy(rest.artifacts, (x) => x.path),
    allowedExternalDeps: sortBy(rest.allowedExternalDeps ?? [], (d) => d),
    differentialVectors,
    vectorCount,
    ...(rung === undefined ? {} : { rung }),
  };
  if (
    rung !== undefined &&
    receipt !== undefined &&
    ((receipt.rung !== undefined && !satisfiesRung(receipt.rung, rung)) ||
      (rung === "Kernel-Proven" && !receiptDischargesAll(receipt)))
  )
    return schemaFail("manifest rung exceeds receipt evidence", body);
  if (rest.status === "verified" && !eligible)
    return schemaFail(
      "assurance seal requires proved theorems, artifacts, vectors and matching assumptions status",
      body
    );
  return S.decodeUnknownResult(AssuranceManifest)({
    ...body,
    manifestDigest: bodyDigest(body),
  });
};
