import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import {
  AssuranceRung,
  Sha256Digest,
  ToolchainPin,
  TrustStatus,
  VerifierBackendKind,
  WellFormedString,
  digestOf,
  isSettledTrustStatus,
  satisfiesRung,
  strictlySorted,
  strictlySortedStrings,
} from "./text.ts";
const NE = WellFormedString;
export const DEFAULT_DE_BRUIJN_BUDGET_LOC = 2_200;
export const MAX_CEGIS_ROUNDS = 3;
export const ProbeId = WellFormedString.pipe(S.brand("ProbeId"));
export type ProbeId = typeof ProbeId.Type;
export const CandidateId = WellFormedString.pipe(S.brand("CandidateId"));
export type CandidateId = typeof CandidateId.Type;
export const ReceiptMode = S.Literals(["strict", "diagnostic"]);
export const VacuityStatus = S.Literals([
  "unconditioned",
  "witnessed",
  "unwitnessed",
  "vacuous",
]);
export type VacuityStatus = typeof VacuityStatus.Type;
export const NonVacuityMode = S.Literals(["refute-vacuous", "require-witness"]);
export type NonVacuityMode = typeof NonVacuityMode.Type;
export const TheoremVacuityOutcome = S.Struct({
  name: WellFormedString,
  hypothesisCount: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  status: VacuityStatus,
  witnessTheorem: S.optionalKey(WellFormedString),
});
export type TheoremVacuityOutcome = typeof TheoremVacuityOutcome.Type;
export const nonVacuityFailure: {
  (
    mode: NonVacuityMode
  ): (outcome: TheoremVacuityOutcome) => string | undefined;
  (outcome: TheoremVacuityOutcome, mode: NonVacuityMode): string | undefined;
} = dual(
  2,
  (
    outcome: TheoremVacuityOutcome,
    mode: NonVacuityMode
  ): string | undefined => {
    if (outcome.hypothesisCount === 0)
      return outcome.status === "unconditioned"
        ? undefined
        : "unconditioned theorem has unexpected vacuity status";
    if (outcome.status === "unconditioned")
      return "conditioned theorem marked unconditioned";
    if (outcome.status === "vacuous")
      return "vacuous theorem hypotheses are unsatisfiable";
    if (outcome.status === "witnessed" && outcome.witnessTheorem === undefined)
      return "witnessed theorem missing witness theorem name";
    if (mode === "require-witness" && outcome.status === "unwitnessed")
      return "missing non-vacuity witness for conditioned theorem";
    return undefined;
  }
);
export const SurfaceStatus = S.Literals([
  "proven",
  "assumed",
  "unverified",
  "inconclusive",
]);
export type SurfaceStatus = typeof SurfaceStatus.Type;
export const SurfaceClaim = S.Struct({
  name: WellFormedString,
  status: SurfaceStatus,
  evidence: WellFormedString,
});
export type SurfaceClaim = typeof SurfaceClaim.Type;
const ReceiptFields = S.Struct({
  moduleName: WellFormedString,
  specHash: WellFormedString,
  backend: VerifierBackendKind,
  toolchain: WellFormedString,
  tcbLoc: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  deBruijnBudgetLoc: S.Int.check(S.isGreaterThan(0)),
  theoremCount: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  claims: S.Array(SurfaceClaim),
  rung: S.optionalKey(AssuranceRung),
  mode: S.optionalKey(ReceiptMode),
  vacuity: S.optionalKey(S.Array(TheoremVacuityOutcome)),
});
const vacuityUnique = (
  vacuity: ReadonlyArray<TheoremVacuityOutcome> | undefined
): boolean =>
  vacuity === undefined ||
  new Set(Arr.map(vacuity, (v) => v.name)).size === vacuity.length;
export const receiptDischargesAll = (r: typeof ReceiptFields.Type): boolean =>
  r.mode !== "diagnostic" &&
  r.theoremCount >= 1 &&
  r.claims.length === r.theoremCount &&
  new Set(Arr.map(r.claims, (c) => c.name)).size === r.claims.length &&
  Arr.every(r.claims, (c) => c.status === "proven") &&
  vacuityUnique(r.vacuity) &&
  (r.vacuity === undefined ||
    Arr.every(
      r.vacuity,
      (v) => nonVacuityFailure(v, "refute-vacuous") === undefined
    )) &&
  r.tcbLoc <= r.deBruijnBudgetLoc;
export const VerificationReceipt = ReceiptFields.check(
  S.makeFilter((r) => {
    if (!vacuityUnique(r.vacuity)) return "duplicate theorem vacuity entry";
    return (
      r.rung === undefined ||
      receiptDischargesAll(r) ||
      "rung-tagged receipt requires every theorem proven once within budget"
    );
  })
);
export type VerificationReceipt = typeof VerificationReceipt.Type;
export const withinAuditBudget = (receipt: VerificationReceipt): boolean =>
  receipt.tcbLoc <= receipt.deBruijnBudgetLoc;
export const countByStatus: {
  (status: SurfaceStatus): (receipt: VerificationReceipt) => number;
  (receipt: VerificationReceipt, status: SurfaceStatus): number;
} = dual(2, (receipt: VerificationReceipt, status: SurfaceStatus): number => {
  let count = 0;
  for (const claim of receipt.claims) {
    if (claim.status === status) count += 1;
  }
  return count;
});
const NonNeg = S.Int.check(S.isGreaterThanOrEqualTo(0));
export const VacuityReport = S.Struct({
  candidateId: CandidateId,
  preAndPostSat: S.Boolean,
  preAndNotPostSat: S.Boolean,
  mutantsTotal: NonNeg,
  mutantsKilled: NonNeg,
}).check(S.makeFilter((r) => r.mutantsKilled <= r.mutantsTotal || "bad"));
export type VacuityReport = typeof VacuityReport.Type;
export const TheoremSignature = S.Struct({
  name: NE,
  statementHash: NE,
  statement: NE,
  allowedAxioms: S.Array(NE),
});
export type TheoremSignature = typeof TheoremSignature.Type;
export const CaseId = WellFormedString.pipe(S.brand("CaseId"));
export type CaseId = typeof CaseId.Type;
export const RealizationKind = S.Literals(["schema-vectors", "no-std-rust"]);
export type RealizationKind = typeof RealizationKind.Type;
export const ConformanceVector = S.Struct({
  caseId: CaseId,
  inputJson: WellFormedString,
  expectedJson: WellFormedString,
});
export type ConformanceVector = typeof ConformanceVector.Type;
export const conformanceVectorDigest = (v: ConformanceVector): Sha256Digest =>
  digestOf("differential-vector/1", [v.caseId, v.inputJson, v.expectedJson]);
const vectorOrder: Order.Order<ConformanceVector> = Order.mapInput(
  Order.String,
  (v: ConformanceVector) => v.caseId
);
export const differentialVectorsDigest = (
  vectors: ReadonlyArray<ConformanceVector>
): Sha256Digest =>
  digestOf("differential-vectors/1", [
    Arr.map(Arr.sort(vectors, vectorOrder), (v) => [
      v.caseId,
      conformanceVectorDigest(v),
    ]),
  ]);
export const checkedDifferentialVectorsDigest = (
  vectors: ReadonlyArray<ConformanceVector>
): Result.Result<Sha256Digest, "empty-vectors" | "duplicate-case-id"> => {
  if (vectors.length === 0) return Result.fail("empty-vectors");
  const ids = Arr.map(vectors, (v) => v.caseId);
  if (new Set(ids).size !== ids.length) return Result.fail("duplicate-case-id");
  return Result.succeed(differentialVectorsDigest(vectors));
};
export const RealizedArtifact = S.Struct({
  moduleName: WellFormedString,
  specHash: WellFormedString,
  kind: RealizationKind,
  relativePath: WellFormedString,
  contentHash: WellFormedString,
  vectors: S.Array(ConformanceVector),
});
export type RealizedArtifact = typeof RealizedArtifact.Type;
export const STANDARD_KERNEL_AXIOMS = [
  "Classical.choice",
  "Quot.sound",
  "propext",
] as const;
export const KernelAxiom = S.Literals(STANDARD_KERNEL_AXIOMS);
export type KernelAxiom = typeof KernelAxiom.Type;
type EvidenceBody = Omit<RealizationEvidenceBinding, "evidenceDigest">;
const computeEvidenceDigest = (b: EvidenceBody): Sha256Digest =>
  digestOf("rust-equiv-evidence/1", [
    b.schemaVersion,
    b.moduleName,
    b.kind,
    b.artifactDigest,
    b.extractionDigest,
    b.theoremDigest,
    b.vectorsDigest,
    b.specHash,
    b.toolchain,
    b.wasmChecked,
    b.axioms,
  ]);
export const RealizationEvidenceBinding = S.Struct({
  schemaVersion: S.Literal("rust-equiv-evidence/1"),
  moduleName: WellFormedString,
  kind: RealizationKind,
  artifactDigest: Sha256Digest,
  extractionDigest: Sha256Digest,
  theoremDigest: Sha256Digest,
  vectorsDigest: Sha256Digest,
  specHash: Sha256Digest,
  toolchain: WellFormedString,
  wasmChecked: S.Boolean,
  axioms: S.Array(KernelAxiom),
  evidenceDigest: Sha256Digest,
}).check(
  S.makeFilter((b) => {
    if (!strictlySortedStrings(b.axioms)) return "non-canonical kernel axioms";
    return (
      b.evidenceDigest === computeEvidenceDigest(b) ||
      "evidence digest mismatch"
    );
  })
);
export type RealizationEvidenceBinding = typeof RealizationEvidenceBinding.Type;
const EVIDENCE_PREFIX = "proofseam:rust-equiv/1:";
const evidenceJson = S.fromJsonString(RealizationEvidenceBinding);
const encodeEvidence = S.encodeSync(evidenceJson);
export const parseRealizationEvidence = (
  raw: string
): Result.Result<
  RealizationEvidenceBinding,
  "malformed-evidence" | "non-canonical-evidence" | S.SchemaError
> => {
  if (!Str.startsWith(EVIDENCE_PREFIX)(raw))
    return Result.fail("malformed-evidence");
  const payload = Str.slice(EVIDENCE_PREFIX.length)(raw);
  const decoded = S.decodeResult(evidenceJson)(payload, {
    onExcessProperty: "error",
  });
  if (Result.isFailure(decoded)) return decoded;
  const canonical = `${EVIDENCE_PREFIX}${encodeEvidence(decoded.success)}`;
  return raw === canonical ? decoded : Result.fail("non-canonical-evidence");
};
const St = S.Struct;
const A = S.Array;
const claimOrder = Order.Tuple([Order.String, Order.String, Order.String]);
const by = <T>(k: (a: T) => string) => Order.mapInput(Order.String, k);
const sortBy = <T>(xs: ReadonlyArray<T>, k: (a: T) => string) =>
  Arr.sort(xs, by(k));
const AK = ["axiom", "assumption", "precondition", "ignored-domain"] as const;
const AS = ["verified", "assumed", "inconclusive"] as const;
export const AssumptionKind = S.Literals(AK);
export type AssumptionKind = typeof AssumptionKind.Type;
export const AssuranceStatus = S.Literals(AS);
export type AssuranceStatus = typeof AssuranceStatus.Type;
export const AssumptionEntry = St({
  id: NE,
  kind: AssumptionKind,
  scope: NE,
  statement: NE,
  evidence: NE,
  trustStatus: S.optionalKey(TrustStatus),
});
export type AssumptionEntry = typeof AssumptionEntry.Type;
const axO = by((e: AssumptionEntry) => e.id);
const axEntryHashPart = (e: AssumptionEntry) =>
  e.trustStatus === undefined
    ? [e.id, e.kind, e.scope, e.statement, e.evidence]
    : [e.id, e.kind, e.scope, e.statement, e.evidence, e.trustStatus];
const axH = (l: Omit<AssumptionsLedger, "ledgerDigest">) =>
  digestOf("assumptions-ledger/1", [
    l.schemaVersion,
    l.status,
    l.sealed,
    Arr.map(l.entries, axEntryHashPart),
  ]);
export const AssumptionsLedger = St({
  schemaVersion: S.Literal("assumptions-ledger/1"),
  status: AssuranceStatus,
  sealed: S.Boolean,
  entries: A(AssumptionEntry),
  ledgerDigest: Sha256Digest,
}).check(
  S.makeFilter((l) => {
    if (!strictlySorted(l.entries, axO)) return "non-canonical assumptions";
    if (l.entries.length === 0 && l.status !== "inconclusive")
      return "explicit entries required";
    if (l.status === "verified" && !l.sealed)
      return "verified ledger must be sealed";
    const u = (e: AssumptionEntry) =>
      e.kind === "assumption" || e.kind === "ignored-domain";
    if (l.status === "verified" && Arr.some(l.entries, u))
      return "verified forbids assumption or ignored-domain";
    if (
      l.status === "verified" &&
      Arr.some(
        l.entries,
        (e) =>
          e.trustStatus !== undefined && !isSettledTrustStatus(e.trustStatus)
      )
    )
      return "verified forbids unsettled assumption trust status";
    return l.ledgerDigest === axH(l) || "digest";
  })
);
export type AssumptionsLedger = typeof AssumptionsLedger.Type;
export const makeAssumptionsLedger = (
  i: Omit<AssumptionsLedger, "schemaVersion" | "ledgerDigest">
) => {
  const b = {
    ...i,
    schemaVersion: "assumptions-ledger/1" as const,
    entries: Arr.sort(i.entries, axO),
  };
  return S.decodeResult(AssumptionsLedger)({ ...b, ledgerDigest: axH(b) });
};
export const IntentLedgerEntry = St({
  symbolId: NE,
  seamId: NE,
  justification: NE,
  approvedBy: NE,
  evidenceDigest: Sha256Digest,
});
export type IntentLedgerEntry = typeof IntentLedgerEntry.Type;
const inO = Order.mapInput(
  Order.Tuple([Order.String, Order.String]),
  (e: IntentLedgerEntry) => [e.seamId, e.symbolId] as const
);
const inH = (es: ReadonlyArray<IntentLedgerEntry>) =>
  digestOf("intent-ledger/1", [
    "intent-ledger/1",
    Arr.map(es, (e) => [
      e.seamId,
      e.symbolId,
      e.justification,
      e.approvedBy,
      e.evidenceDigest,
    ]),
  ]);
export const IntentLedger = St({
  schemaVersion: S.Literal("intent-ledger/1"),
  entries: A(IntentLedgerEntry),
  ledgerDigest: Sha256Digest,
}).check(
  S.makeFilter((l) =>
    !strictlySorted(l.entries, inO)
      ? "non-canonical intent"
      : l.ledgerDigest === inH(l.entries) || "intent digest mismatch"
  )
);
export type IntentLedger = typeof IntentLedger.Type;
export const makeIntentLedger = (es: ReadonlyArray<IntentLedgerEntry>) => {
  const entries = Arr.sort(es, inO);
  return S.decodeResult(IntentLedger)({
    schemaVersion: "intent-ledger/1",
    entries,
    ledgerDigest: inH(entries),
  });
};
export const AssuranceSource = St({ path: NE, digest: Sha256Digest });
export const AssuranceTheorem = St({ name: NE, digest: Sha256Digest });
export const AssuranceArtifact = St({
  path: NE,
  role: S.Literals(["realized", "verified"]),
  digest: Sha256Digest,
});
export const DifferentialVectorDigest = St({
  caseId: CaseId,
  digest: Sha256Digest,
});
export type DifferentialVectorDigest = typeof DifferentialVectorDigest.Type;
type AssuranceBody = Omit<
  AssuranceManifest,
  "manifestDigest" | "specSources"
> & { readonly specSources: ReadonlyArray<typeof AssuranceSource.Type> };
type AssuranceInput = Omit<
  AssuranceBody,
  | "schemaVersion"
  | "status"
  | "allowedExternalDeps"
  | "vectorCount"
  | "trustClosure"
> & {
  readonly status?: AssuranceStatus;
  readonly allowedExternalDeps?: ReadonlyArray<string>;
  readonly receipt?: VerificationReceipt;
  readonly rung?: AssuranceRung;
};
const bodyDigest = (b: AssuranceBody): Sha256Digest =>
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
const rungAdmissible = (b: AssuranceBody): boolean =>
  b.rung === undefined ||
  (b.status === "verified"
    ? true
    : b.vectorCount >= 1 && b.rung === "Differential");
export const solidSpecHash = (
  m: Pick<AssuranceManifest, "moduleName" | "specSources" | "theorems">
): Sha256Digest =>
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
  strictlySortedStrings(Arr.map(b.specSources, (s) => s.path)) &&
  strictlySortedStrings(Arr.map(b.theorems, (t) => t.name)) &&
  strictlySortedStrings(Arr.map(b.artifacts, (a) => a.path)) &&
  strictlySortedStrings(b.allowedExternalDeps) &&
  strictlySortedStrings(Arr.map(b.differentialVectors, (v) => v.caseId));
const validSeal = (b: AssuranceBody): boolean =>
  b.vectorCount === b.differentialVectors.length &&
  (b.status === "verified"
    ? b.vectorCount >= 1 &&
      b.theorems.length >= 1 &&
      b.artifacts.length >= 1 &&
      b.assumptions.status === "verified" &&
      b.assumptions.sealed
    : b.status !== "assumed" || b.assumptions.status === "assumed");
export const AssuranceManifest = St({
  schemaVersion: S.Literal("assurance/2"),
  status: AssuranceStatus,
  moduleName: NE,
  specSources: S.NonEmptyArray(AssuranceSource),
  theorems: A(AssuranceTheorem),
  receiptDigest: Sha256Digest,
  artifacts: A(AssuranceArtifact),
  toolchain: ToolchainPin,
  allowedExternalDeps: A(NE),
  assumptions: AssumptionsLedger,
  intent: IntentLedger,
  differentialVectors: A(DifferentialVectorDigest),
  vectorCount: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  rung: S.optionalKey(AssuranceRung),
  manifestDigest: Sha256Digest,
}).check(
  S.makeFilter((m) => {
    if (!canonical(m)) return "non-canonical order or duplicate key";
    if (m.manifestDigest !== bodyDigest(m)) return "manifest digest mismatch";
    if (!validSeal(m))
      return "assurance seal requires proved theorems, artifacts, vectors and matching assumptions status";
    if (!rungAdmissible(m)) return "assurance rung exceeds evidence ceiling";
    return true;
  })
);
export type AssuranceManifest = typeof AssuranceManifest.Type;
export const theoremSignatureDigest = (t: TheoremSignature): Sha256Digest =>
  digestOf("theorem-signature/1", [
    t.name,
    t.statementHash,
    t.statement,
    Arr.dedupe(Arr.sort(t.allowedAxioms, Order.String)),
  ]);
const vacuityOrder = Order.Tuple([
  Order.String,
  Order.Number,
  Order.String,
  Order.String,
]);
export const receiptDigest = (r: VerificationReceipt): Sha256Digest =>
  digestOf("verification-receipt/1", [
    r.moduleName,
    r.specHash,
    r.backend,
    r.toolchain,
    r.tcbLoc,
    r.deBruijnBudgetLoc,
    r.theoremCount,
    Arr.sort(
      Arr.map(r.claims, (c) => [c.name, c.status, c.evidence] as const),
      claimOrder
    ),
    ...(r.rung === undefined ? [] : [["rung", r.rung]]),
    ...(r.mode === undefined ? [] : [["mode", r.mode]]),
    ...(r.vacuity === undefined
      ? []
      : [
          [
            "vacuity",
            Arr.sort(
              Arr.map(
                r.vacuity,
                (v) =>
                  [
                    v.name,
                    v.hypothesisCount,
                    v.status,
                    v.witnessTheorem ?? "",
                  ] as const
              ),
              vacuityOrder
            ),
          ],
        ]),
  ]);
const autoStatus = (
  eligible: boolean,
  a: AssumptionsLedger
): AssuranceStatus => {
  if (eligible) return "verified";
  return a.status === "assumed" ? "assumed" : "inconclusive";
};
const receiptProved = (
  receipt: VerificationReceipt,
  theorems: ReadonlyArray<{ readonly name: string }>
): boolean => {
  const proven = new Set(
    Arr.map(
      Arr.filter(receipt.claims, (c) => c.status === "proven"),
      (c) => c.name
    )
  );
  return proven.size >= 1 && Arr.every(theorems, (t) => proven.has(t.name));
};
export const makeAssuranceManifest = (
  input: AssuranceInput
): Result.Result<AssuranceManifest, S.SchemaError> => {
  const { receipt, rung, ...rest } = input;
  if (receipt !== undefined) {
    const decoded = S.decodeResult(VerificationReceipt)(receipt);
    if (Result.isFailure(decoded)) return Result.fail(decoded.failure);
  }
  const receiptRungBelow =
    rung !== undefined &&
    receipt !== undefined &&
    ((receipt.rung !== undefined && !satisfiesRung(receipt.rung, rung)) ||
      (rung === "Kernel-Proven" && !receiptDischargesAll(receipt)));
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
    status: rest.status ?? autoStatus(eligible, rest.assumptions),
    specSources: sortBy(rest.specSources, (s) => s.path),
    theorems: sortedTheorems,
    artifacts: sortBy(rest.artifacts, (x) => x.path),
    allowedExternalDeps: sortBy(rest.allowedExternalDeps ?? [], (d) => d),
    differentialVectors,
    vectorCount,
    ...(rung === undefined ? {} : { rung }),
  };
  if (receiptRungBelow)
    return Result.fail(
      new S.SchemaError(
        new SchemaIssue.InvalidValue(
          { message: "manifest rung exceeds receipt evidence" },
          body
        )
      )
    );
  if (rest.status === "verified" && !eligible)
    return Result.fail(
      new S.SchemaError(
        new SchemaIssue.InvalidValue(
          {
            message:
              "assurance seal requires proved theorems, artifacts, vectors and matching assumptions status",
          },
          body
        )
      )
    );
  return S.decodeUnknownResult(AssuranceManifest)({
    ...body,
    manifestDigest: bodyDigest(body),
  });
};
export const checkReceiptEvidenceStructure = (input: {
  readonly moduleName: string;
  readonly kind?: RealizationKind;
  readonly specHash: Sha256Digest;
  readonly backend: VerifierBackendKind;
  readonly toolchain: string;
  readonly artifactDigest: Sha256Digest;
  readonly extractionDigest: Sha256Digest;
  readonly vectorsDigest: Sha256Digest;
  readonly theorems: ReadonlyArray<typeof AssuranceTheorem.Type>;
  readonly receipt: VerificationReceipt;
  readonly expectedReceiptDigest: Sha256Digest;
  readonly allowedAxioms?: ReadonlyArray<KernelAxiom>;
  readonly maxTcbLoc?: number;
}): Result.Result<ReadonlyArray<RealizationEvidenceBinding>, string> => {
  if (!S.is(Sha256Digest)(input.expectedReceiptDigest))
    return Result.fail("receipt-digest-mismatch");
  const maxTcb = input.maxTcbLoc ?? DEFAULT_DE_BRUIJN_BUDGET_LOC;
  if (!Number.isInteger(maxTcb) || maxTcb <= 0)
    return Result.fail("invalid-policy");
  const expectedKind = input.kind ?? "no-std-rust";
  const policy = new Set(input.allowedAxioms ?? STANDARD_KERNEL_AXIOMS);
  const decoded = S.decodeResult(VerificationReceipt)(input.receipt, {
    onExcessProperty: "error",
  });
  if (Result.isFailure(decoded)) return Result.fail("invalid-receipt");
  const r = decoded.success;
  if (r.mode === "diagnostic")
    return Result.fail("diagnostic-receipt-rejected");
  if (
    r.vacuity !== undefined &&
    Arr.some(
      r.vacuity,
      (v) => nonVacuityFailure(v, "refute-vacuous") !== undefined
    )
  )
    return Result.fail("vacuous-theorem");
  if (
    !withinAuditBudget(r) ||
    r.tcbLoc > maxTcb ||
    r.deBruijnBudgetLoc > maxTcb
  )
    return Result.fail("audit-budget-exceeded");
  if (receiptDigest(r) !== input.expectedReceiptDigest)
    return Result.fail("receipt-digest-mismatch");
  if (r.backend !== input.backend)
    return Result.fail("receipt-backend-mismatch");
  if (r.moduleName !== input.moduleName)
    return Result.fail("receipt-module-mismatch");
  if (r.specHash !== input.specHash)
    return Result.fail("receipt-spec-mismatch");
  if (r.toolchain !== input.toolchain)
    return Result.fail("receipt-toolchain-mismatch");
  const claimNames = Arr.map(r.claims, (c) => c.name);
  if (new Set(claimNames).size !== claimNames.length)
    return Result.fail("duplicate-claim");
  const thmNames = Arr.map(input.theorems, (t) => t.name);
  if (input.theorems.length === 0 || new Set(thmNames).size !== thmNames.length)
    return Result.fail("missing-theorems");
  if (
    r.theoremCount !== input.theorems.length ||
    r.claims.length !== input.theorems.length
  )
    return Result.fail("theorem-count-mismatch");
  const bindings: Array<RealizationEvidenceBinding> = [];
  for (const thm of input.theorems) {
    const claim = Arr.findFirst(
      r.claims,
      (c) => c.name === thm.name && c.status === "proven"
    );
    if (claim._tag === "None") return Result.fail("missing-proven-claim");
    const parsed = parseRealizationEvidence(claim.value.evidence);
    if (Result.isFailure(parsed))
      return Result.fail("evidence-binding-mismatch");
    const b = parsed.success;
    if (!Arr.every(b.axioms, (ax) => policy.has(ax)))
      return Result.fail("disallowed-axiom-policy");
    if (!b.wasmChecked) return Result.fail("wasm-check-required");
    const matches =
      b.moduleName === input.moduleName &&
      b.kind === expectedKind &&
      b.artifactDigest === input.artifactDigest &&
      b.extractionDigest === input.extractionDigest &&
      b.theoremDigest === thm.digest &&
      b.vectorsDigest === input.vectorsDigest &&
      b.specHash === input.specHash &&
      b.toolchain === input.toolchain;
    if (!matches) return Result.fail("evidence-binding-mismatch");
    bindings.push(b);
  }
  return Result.succeed(bindings);
};
const WITNESS_VERSION = "seam-witness/1";
const VERDICT_VERSION = "seam-verdict/1";
export const MAX_BOUNDARY_WITNESSES = 5;
export const GATE_EXIT_CODES = {
  PASS_SEALED: 0,
  INFRA_ERROR: 1,
  IMPL_VIOLATION: 2,
  BOUNDARY_CHANGE: 3,
  VACUOUS_CHECK: 2,
} as const;
const isJsonArray = (value: S.Json): value is S.JsonArray => Arr.isArray(value);
const byKey = Order.mapInput(
  Order.String,
  (e: readonly [string, S.Json]) => e[0]
);
const encodeScalar = S.encodeResult(S.fromJsonString(S.Json));
const scalarText = (value: S.Json): string =>
  Result.getOrElse(encodeScalar(value), () => "!non-json");
export const canonicalJson = (value: S.Json): string => {
  if (isJsonArray(value))
    return `[${Arr.join(Arr.map(value, canonicalJson), ",")}]`;
  if (value === null || typeof value !== "object") return scalarText(value);
  const fields = Arr.map(
    Arr.sort(Rec.toEntries(value), byKey),
    ([k, v]) => `${scalarText(k)}:${canonicalJson(v)}`
  );
  return `{${Arr.join(fields, ",")}}`;
};
const optionalJson = (v: S.Json | undefined): ReadonlyArray<string> =>
  v === undefined ? [] : [canonicalJson(v)];
const witnessHeader = {
  schemaVersion: S.Literal(WITNESS_VERSION),
  seamId: NE,
  property: NE,
};
const CounterexampleWitness = St({
  ...witnessHeader,
  kind: S.Literal("counterexample"),
  input: S.Json,
  expected: S.optionalKey(S.Json),
  observed: S.optionalKey(S.Json),
  witnessDigest: Sha256Digest,
});
const TraceWitness = St({
  ...witnessHeader,
  kind: S.Literal("trace"),
  initialState: S.Json,
  events: S.NonEmptyArray(S.Json),
  witnessDigest: Sha256Digest,
});
const WitnessShape = S.Union([CounterexampleWitness, TraceWitness]);
type Unsealed<T> = T extends unknown
  ? Omit<T, "schemaVersion" | "witnessDigest" | "verdictDigest">
  : never;
export type WitnessEnvelopeInput = Unsealed<typeof WitnessShape.Type>;
export const witnessEnvelopeDigest = (w: WitnessEnvelopeInput): Sha256Digest =>
  digestOf(WITNESS_VERSION, [
    w.seamId,
    w.property,
    w.kind,
    ...(w.kind === "counterexample"
      ? [
          canonicalJson(w.input),
          optionalJson(w.expected),
          optionalJson(w.observed),
        ]
      : [canonicalJson(w.initialState), Arr.map(w.events, canonicalJson)]),
  ]);
export const WitnessEnvelope = WitnessShape.check(
  S.makeFilter(
    (w) =>
      w.witnessDigest === witnessEnvelopeDigest(w) || "witness digest mismatch"
  )
);
export type WitnessEnvelope = typeof WitnessEnvelope.Type;
export const makeWitnessEnvelope = (
  input: WitnessEnvelopeInput
): Result.Result<WitnessEnvelope, S.SchemaError> =>
  S.decodeResult(WitnessEnvelope)({
    ...input,
    schemaVersion: WITNESS_VERSION,
    witnessDigest: witnessEnvelopeDigest(input),
  });
const verdictHeader = { schemaVersion: S.Literal(VERDICT_VERSION) };
const specPair = {
  baseSolidSpecHash: Sha256Digest,
  headSolidSpecHash: Sha256Digest,
};
const PassSealed = St({
  ...verdictHeader,
  verdict: S.Literal("PASS_SEALED"),
  ...specPair,
  manifestDigest: Sha256Digest,
  rung: AssuranceRung,
  requiredRung: AssuranceRung,
  verdictDigest: Sha256Digest,
});
const InfraError = St({
  ...verdictHeader,
  verdict: S.Literals(["INFRA_ERROR", "VACUOUS_CHECK"]),
  reason: NE,
  verdictDigest: Sha256Digest,
});
const ImplViolation = St({
  ...verdictHeader,
  verdict: S.Literal("IMPL_VIOLATION"),
  ...specPair,
  counterexample: WitnessEnvelope,
  verdictDigest: Sha256Digest,
});
const BoundaryChange = St({
  ...verdictHeader,
  verdict: S.Literal("BOUNDARY_CHANGE"),
  ...specPair,
  witnesses: S.Array(WitnessEnvelope).check(
    S.isMinLength(1),
    S.isMaxLength(MAX_BOUNDARY_WITNESSES)
  ),
  verdictDigest: Sha256Digest,
});
const VerdictShape = S.Union([
  PassSealed,
  InfraError,
  ImplViolation,
  BoundaryChange,
]);
export type GateVerdictInput = Unsealed<typeof VerdictShape.Type>;
const byWitnessDigest = by((w: WitnessEnvelope) => w.witnessDigest);
const verdictParts = (v: GateVerdictInput): ReadonlyArray<S.Json> => {
  switch (v.verdict) {
    case "INFRA_ERROR":
    case "VACUOUS_CHECK":
      return [v.reason];
    case "PASS_SEALED":
      return [
        v.baseSolidSpecHash,
        v.headSolidSpecHash,
        v.manifestDigest,
        v.rung,
        v.requiredRung,
      ];
    case "IMPL_VIOLATION":
      return [
        v.baseSolidSpecHash,
        v.headSolidSpecHash,
        v.counterexample.witnessDigest,
      ];
    case "BOUNDARY_CHANGE":
      return [
        v.baseSolidSpecHash,
        v.headSolidSpecHash,
        Arr.map(v.witnesses, (w) => w.witnessDigest),
      ];
  }
};
export const gateVerdictDigest = (v: GateVerdictInput): Sha256Digest =>
  digestOf(VERDICT_VERSION, [v.verdict, ...verdictParts(v)]);
const verdictProblem = (v: GateVerdictInput): string | undefined => {
  if (v.verdict === "INFRA_ERROR" || v.verdict === "VACUOUS_CHECK")
    return undefined;
  switch (v.verdict) {
    case "PASS_SEALED":
      if (v.baseSolidSpecHash !== v.headSolidSpecHash)
        return "PASS_SEALED requires an unchanged solid spec hash";
      return satisfiesRung(v.rung, v.requiredRung)
        ? undefined
        : "PASS_SEALED rung below required rung";
    case "IMPL_VIOLATION":
      return v.baseSolidSpecHash === v.headSolidSpecHash
        ? undefined
        : "IMPL_VIOLATION requires an unchanged solid spec hash";
    case "BOUNDARY_CHANGE":
      if (v.baseSolidSpecHash === v.headSolidSpecHash)
        return "BOUNDARY_CHANGE requires a changed solid spec hash";
      return strictlySorted(v.witnesses, byWitnessDigest)
        ? undefined
        : "non-canonical boundary witnesses";
  }
};
export const GateVerdict = VerdictShape.check(
  S.makeFilter(
    (v) =>
      verdictProblem(v) ??
      (v.verdictDigest === gateVerdictDigest(v) || "verdict digest mismatch")
  )
);
export type GateVerdict = typeof GateVerdict.Type;
export const makeGateVerdict = (
  input: GateVerdictInput
): Result.Result<GateVerdict, S.SchemaError> => {
  const body =
    input.verdict === "BOUNDARY_CHANGE" &&
    Arr.every(input.witnesses, S.is(WitnessEnvelope))
      ? {
          ...input,
          witnesses: Arr.dedupeWith(
            Arr.sort(input.witnesses, byWitnessDigest),
            (a: WitnessEnvelope, b: WitnessEnvelope) =>
              a.witnessDigest === b.witnessDigest
          ),
        }
      : input;
  return S.decodeResult(GateVerdict)({
    ...body,
    schemaVersion: VERDICT_VERSION,
    verdictDigest: gateVerdictDigest(body),
  });
};
export const gateExitCode = (v: GateVerdict): 0 | 1 | 2 | 3 =>
  GATE_EXIT_CODES[v.verdict];
export interface GateEvidence {
  readonly baseSolidSpecHash: Sha256Digest;
  readonly requiredRung: AssuranceRung;
  readonly manifest?: unknown;
  readonly infraError?: string;
  readonly counterexample?: WitnessEnvelope;
  readonly boundaryWitnesses?: ReadonlyArray<WitnessEnvelope>;
}
const infra = (reason: string): GateVerdict => {
  const body = {
    verdict: "INFRA_ERROR" as const,
    reason: S.is(NE)(reason) ? reason : "unspecified-infra-error",
  };
  return {
    ...body,
    schemaVersion: VERDICT_VERSION,
    verdictDigest: gateVerdictDigest(body),
  };
};
const orInfra = (
  r: Result.Result<GateVerdict, S.SchemaError>,
  reason: string
): GateVerdict => (Result.isSuccess(r) ? r.success : infra(reason));
export const decideGate = (e: GateEvidence): GateVerdict => {
  if (e.infraError !== undefined) return infra(e.infraError);
  if (
    !S.is(Sha256Digest)(e.baseSolidSpecHash) ||
    !S.is(AssuranceRung)(e.requiredRung)
  )
    return infra("invalid-gate-request");
  const decoded = S.decodeUnknownResult(AssuranceManifest)(e.manifest);
  if (Result.isFailure(decoded)) return infra("invalid-manifest");
  const manifest = decoded.success;
  const pair = {
    baseSolidSpecHash: e.baseSolidSpecHash,
    headSolidSpecHash: solidSpecHash(manifest),
  };
  const witnesses = e.boundaryWitnesses ?? [];
  if (!Arr.every(witnesses, S.is(WitnessEnvelope)))
    return infra("invalid-boundary-witness");
  if (pair.baseSolidSpecHash !== pair.headSolidSpecHash) {
    if (witnesses.length === 0) return infra("boundary-witnesses-required");
    return orInfra(
      makeGateVerdict({ verdict: "BOUNDARY_CHANGE", ...pair, witnesses }),
      "boundary-witness-budget-exceeded"
    );
  }
  if (witnesses.length > 0) return infra("unexpected-boundary-witnesses");
  if (e.counterexample !== undefined) {
    if (!S.is(WitnessEnvelope)(e.counterexample))
      return infra("invalid-counterexample");
    return orInfra(
      makeGateVerdict({
        verdict: "IMPL_VIOLATION",
        ...pair,
        counterexample: e.counterexample,
      }),
      "invalid-counterexample"
    );
  }
  if (
    manifest.rung === undefined ||
    !satisfiesRung(manifest.rung, e.requiredRung)
  )
    return infra("rung-below-required");
  return orInfra(
    makeGateVerdict({
      verdict: "PASS_SEALED",
      ...pair,
      manifestDigest: manifest.manifestDigest,
      rung: manifest.rung,
      requiredRung: e.requiredRung,
    }),
    "invalid-pass-verdict"
  );
};
