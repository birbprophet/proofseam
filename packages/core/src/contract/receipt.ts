import { Buffer } from "node:buffer";
import { createHmac, timingSafeEqual } from "node:crypto";

import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import {
  makeVerificationPolicy,
  NonVacuityMode,
  VerificationPolicy,
} from "./policy.ts";
import {
  AssuranceRung,
  Sha256Digest as H,
  WellFormedString as NE,
  Nat,
  Pos,
  ToolchainPin,
  TrustStatus,
  VerifierBackendKind,
  by,
  digestOf,
  isSettledTrustStatus,
  kit,
  satisfiesRung,
  strict,
  strictlySorted,
  strictlySortedStrings,
} from "./text.ts";

const { Struct: St, Array: A, makeFilter: F, Union: U } = S;
const { Literals: Lit, optionalKey: Opt, Literal: L, Boolean: B } = S;
const { keysSorted, sortBy, uniqueBy } = kit;
export const DEFAULT_DE_BRUIJN_BUDGET_LOC = 2_200;
export const DEFAULT_VERIFICATION_POLICY = makeVerificationPolicy({
  maxTcbLoc: DEFAULT_DE_BRUIJN_BUDGET_LOC,
  leanDeps: [],
  sandboxMode: "strict",
  allowAxioms: [],
  vacuityMode: "refute-vacuous",
});
export const MAX_CEGIS_ROUNDS = 3;
export const ProbeId = NE.pipe(S.brand("ProbeId"));
export type ProbeId = typeof ProbeId.Type;
export const CandidateId = NE.pipe(S.brand("CandidateId"));
export type CandidateId = typeof CandidateId.Type;
export const CaseId = NE.pipe(S.brand("CaseId"));
export type CaseId = typeof CaseId.Type;
const ReceiptMode = Lit(["strict", "diagnostic"]);
export const VacuityStatus = Lit([
  "unconditioned",
  "witnessed",
  "unwitnessed",
  "vacuous",
]);
export type VacuityStatus = typeof VacuityStatus.Type;
export const TheoremVacuityOutcome = St({
  name: NE,
  hypothesisCount: Nat,
  status: VacuityStatus,
  witnessTheorem: Opt(NE),
});
export type TheoremVacuityOutcome = typeof TheoremVacuityOutcome.Type;
export const nonVacuityFailure: {
  (
    mode: NonVacuityMode
  ): (outcome: TheoremVacuityOutcome) => string | undefined;
  (outcome: TheoremVacuityOutcome, mode: NonVacuityMode): string | undefined;
} = dual(
  2,
  (o: TheoremVacuityOutcome, mode: NonVacuityMode): string | undefined => {
    if (o.hypothesisCount === 0)
      return o.status === "unconditioned"
        ? undefined
        : "unconditioned theorem has unexpected vacuity status";
    if (o.status === "unconditioned")
      return "conditioned theorem marked unconditioned";
    if (o.status === "vacuous")
      return "vacuous theorem hypotheses are unsatisfiable";
    if (o.status === "witnessed" && o.witnessTheorem === undefined)
      return "witnessed theorem missing witness theorem name";
    if (mode === "require-witness" && o.status === "unwitnessed")
      return "missing non-vacuity witness for conditioned theorem";
    return undefined;
  }
);
export const SurfaceStatus = Lit([
  "proven",
  "assumed",
  "unverified",
  "inconclusive",
]);
export type SurfaceStatus = typeof SurfaceStatus.Type;
export const SurvivingPremise = St({ binder: NE, statement: NE, digest: H });
export type SurvivingPremise = typeof SurvivingPremise.Type;
export const SurfaceClaim = St({
  name: NE,
  status: SurfaceStatus,
  evidence: NE,
  premises: Opt(A(SurvivingPremise)),
});
export type SurfaceClaim = typeof SurfaceClaim.Type;
const PREMISES_PREFIX = "premises=";
const premiseRows = (ps: ReadonlyArray<SurvivingPremise>) =>
  Arr.map(ps, (p) => [p.binder, p.statement, p.digest] as const);
export const premisesEvidence = (ps: ReadonlyArray<SurvivingPremise>) =>
  ps.length === 0
    ? `${PREMISES_PREFIX}0`
    : `${PREMISES_PREFIX}${String(ps.length)}(${digestOf("surviving-premises/1", [premiseRows(ps)])})`;
const premisesBound = ({ evidence, premises }: SurfaceClaim): boolean => {
  const tags = Arr.filter(
    Arr.map(Str.split(";")(evidence), Str.trim),
    Str.startsWith(PREMISES_PREFIX)
  );
  if (premises === undefined) return tags.length === 0;
  return (
    uniqueBy(premises, (p) => p.digest) &&
    tags.length === 1 &&
    tags[0] === premisesEvidence(premises)
  );
};
export const GitSha = NE.check(S.isPattern(/^(?:[0-9a-f]{40}|[0-9a-f]{64})$/));
export type GitSha = typeof GitSha.Type;
const TOOL_BINARY_NAMES = [
  "proofseam-kcheck",
  "nanoda",
  "con-leche",
  "lean",
] as const;
export const ToolBinaryDigests = St({
  "proofseam-kcheck": Opt(H),
  nanoda: Opt(H),
  "con-leche": Opt(H),
  lean: Opt(H),
});
export type ToolBinaryDigests = typeof ToolBinaryDigests.Type;
const HMAC_PREFIX = "hmac-sha256:";
export const HmacSha256Tag = NE.check(
  S.isPattern(/^hmac-sha256:[0-9a-f]{64}$/)
);
export type HmacSha256Tag = typeof HmacSha256Tag.Type;
export const ReceiptProvenance = St({
  gitSha: GitSha,
  gitDirty: B,
  cliFlags: A(NE),
  unitDigest: H,
  toolBinaryDigests: ToolBinaryDigests,
  vcSetDigest: Opt(H),
  solverVersion: Opt(NE),
});
export type ReceiptProvenance = typeof ReceiptProvenance.Type;
export const MetaRoot = St({
  root: NE.check(S.isPattern(/^[A-Za-z_][A-Za-z0-9_']*$/)),
  sha256: H,
});
export type MetaRoot = typeof MetaRoot.Type;
export const ReusedOleans = St({
  modules: Pos,
  sha256: H,
  metaRoots: A(MetaRoot),
}).check(
  F(
    (r) =>
      strictlySortedStrings(Arr.map(r.metaRoots, (m) => m.root)) ||
      "meta roots must be sorted and unique"
  )
);
export type ReusedOleans = typeof ReusedOleans.Type;
export const metaDepsEvidence = (roots: ReadonlyArray<MetaRoot>) =>
  `meta-deps=${Arr.join(
    Arr.map(roots, (m) => `${m.root}(${m.sha256})`),
    ","
  )}`;
export const reusedOleansEvidence = (r: ReusedOleans) =>
  `reused-oleans=${String(r.modules)}(${r.sha256})${r.metaRoots.length === 0 ? "" : `; ${metaDepsEvidence(r.metaRoots)}`}`;
const ReceiptFields = St({
  moduleName: NE,
  specHash: NE,
  backend: VerifierBackendKind,
  toolchain: NE,
  tcbLoc: Nat,
  deBruijnBudgetLoc: Pos,
  theoremCount: Nat,
  claims: A(SurfaceClaim),
  rung: Opt(AssuranceRung),
  mode: Opt(ReceiptMode),
  vacuity: Opt(A(TheoremVacuityOutcome)),
  forbiddenDecls: Opt(A(NE)),
  reusedOleans: Opt(ReusedOleans),
  policy: Opt(VerificationPolicy),
  provenance: Opt(ReceiptProvenance),
  hmacSha256: Opt(HmacSha256Tag),
});
const vacuityUnique = (vs: ReadonlyArray<TheoremVacuityOutcome> | undefined) =>
  vs === undefined || uniqueBy(vs, (v) => v.name);
const vacuityOk = (vs: ReadonlyArray<TheoremVacuityOutcome> | undefined) =>
  vs === undefined ||
  Arr.every(vs, (v) => nonVacuityFailure(v, "refute-vacuous") === undefined);
const forbiddenDeclsOk = (names: ReadonlyArray<string> | undefined) =>
  names === undefined || (names.length > 0 && strictlySortedStrings(names));
export const receiptDischargesAll = (r: typeof ReceiptFields.Type): boolean =>
  r.mode !== "diagnostic" &&
  r.theoremCount >= 1 &&
  r.claims.length === r.theoremCount &&
  uniqueBy(r.claims, (c) => c.name) &&
  Arr.every(r.claims, (c) => c.status === "proven") &&
  vacuityUnique(r.vacuity) &&
  vacuityOk(r.vacuity) &&
  r.tcbLoc <= r.deBruijnBudgetLoc;
export const VerificationReceipt = ReceiptFields.check(
  F((r) => {
    if (!vacuityUnique(r.vacuity)) return "duplicate theorem vacuity entry";
    if (!Arr.every(r.claims, premisesBound))
      return "claim premises do not match the claim evidence";
    const outcomes = new Map(
      Arr.map(r.vacuity ?? [], (v) => [v.name, v] as const)
    );
    for (const claim of r.claims) {
      if ((claim.premises?.length ?? 0) === 0) continue;
      const v = outcomes.get(claim.name);
      if (!v || v.hypothesisCount === 0 || v.status === "unconditioned")
        return "Listed premises require a positive hypothesis count and conditioned status";
    }
    if (!forbiddenDeclsOk(r.forbiddenDecls))
      return "forbidden declarations must be non-empty, sorted, and unique";
    if (r.policy !== undefined && r.policy.maxTcbLoc !== r.deBruijnBudgetLoc)
      return "policy maxTcbLoc does not match the receipt budget";
    return (
      r.rung === undefined ||
      receiptDischargesAll(r) ||
      "rung-tagged receipt requires every theorem proven once within budget"
    );
  })
);
export type VerificationReceipt = typeof VerificationReceipt.Type;
export const withinAuditBudget = (r: VerificationReceipt) =>
  r.tcbLoc <= r.deBruijnBudgetLoc;
export const countByStatus: {
  (status: SurfaceStatus): (receipt: VerificationReceipt) => number;
  (receipt: VerificationReceipt, status: SurfaceStatus): number;
} = dual(
  2,
  (r: VerificationReceipt, s: SurfaceStatus) =>
    Arr.filter(r.claims, (c) => c.status === s).length
);
export const VacuityReport = St({
  candidateId: CandidateId,
  preAndPostSat: B,
  preAndNotPostSat: B,
  mutantsTotal: Nat,
  mutantsKilled: Nat,
}).check(F((r) => r.mutantsKilled <= r.mutantsTotal || "bad"));
export type VacuityReport = typeof VacuityReport.Type;
export const TheoremSignature = St({
  name: NE,
  statementHash: NE,
  statement: NE,
  allowedAxioms: A(NE),
});
export type TheoremSignature = typeof TheoremSignature.Type;
export const RealizationKind = Lit(["schema-vectors", "no-std-rust"]);
export type RealizationKind = typeof RealizationKind.Type;
export const ConformanceVector = St({
  caseId: CaseId,
  inputJson: NE,
  expectedJson: NE,
});
export type ConformanceVector = typeof ConformanceVector.Type;
export const conformanceVectorDigest = (v: ConformanceVector) =>
  digestOf("differential-vector/1", [v.caseId, v.inputJson, v.expectedJson]);
export const differentialVectorsDigest = (
  vs: ReadonlyArray<ConformanceVector>
) =>
  digestOf("differential-vectors/1", [
    Arr.map(
      sortBy(vs, (v) => v.caseId),
      (v) => [v.caseId, conformanceVectorDigest(v)]
    ),
  ]);
export const checkedDifferentialVectorsDigest = (
  vs: ReadonlyArray<ConformanceVector>
): Result.Result<H, "empty-vectors" | "duplicate-case-id"> => {
  if (vs.length === 0) return Result.fail("empty-vectors");
  return uniqueBy(vs, (v) => v.caseId)
    ? Result.succeed(differentialVectorsDigest(vs))
    : Result.fail("duplicate-case-id");
};
export const RealizedArtifact = St({
  moduleName: NE,
  specHash: NE,
  kind: RealizationKind,
  relativePath: NE,
  contentHash: NE,
  vectors: A(ConformanceVector),
});
export type RealizedArtifact = typeof RealizedArtifact.Type;
export const STANDARD_KERNEL_AXIOMS = [
  "Classical.choice",
  "Quot.sound",
  "propext",
] as const;
export const KernelAxiom = Lit(STANDARD_KERNEL_AXIOMS);
export type KernelAxiom = typeof KernelAxiom.Type;
type EvidenceBody = Omit<RealizationEvidenceBinding, "evidenceDigest">;
const computeEvidenceDigest = (b: EvidenceBody) =>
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
export const RealizationEvidenceBinding = St({
  schemaVersion: L("rust-equiv-evidence/1"),
  moduleName: NE,
  kind: RealizationKind,
  artifactDigest: H,
  extractionDigest: H,
  theoremDigest: H,
  vectorsDigest: H,
  specHash: H,
  toolchain: NE,
  wasmChecked: B,
  axioms: A(KernelAxiom),
  evidenceDigest: H,
}).check(
  F((b) =>
    !strictlySortedStrings(b.axioms)
      ? "non-canonical kernel axioms"
      : b.evidenceDigest === computeEvidenceDigest(b) ||
        "evidence digest mismatch"
  )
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
  const decoded = S.decodeResult(evidenceJson)(
    Str.slice(EVIDENCE_PREFIX.length)(raw),
    strict
  );
  if (Result.isFailure(decoded)) return decoded;
  return raw === `${EVIDENCE_PREFIX}${encodeEvidence(decoded.success)}`
    ? decoded
    : Result.fail("non-canonical-evidence");
};
const claimOrder = Order.Tuple([Order.String, Order.String, Order.String]);
export const AssumptionKind = Lit([
  "z3-only",
  "axiom",
  "assumption",
  "precondition",
  "ignored-domain",
]);
export type AssumptionKind = typeof AssumptionKind.Type;
export const AssuranceStatus = Lit(["verified", "assumed", "inconclusive"]);
export type AssuranceStatus = typeof AssuranceStatus.Type;
export const AssumptionEntry = St({
  id: NE,
  kind: AssumptionKind,
  scope: NE,
  statement: NE,
  evidence: NE,
  trustStatus: Opt(TrustStatus),
});
export type AssumptionEntry = typeof AssumptionEntry.Type;
const axH = (l: Omit<AssumptionsLedger, "ledgerDigest">) =>
  digestOf("assumptions-ledger/1", [
    l.schemaVersion,
    l.status,
    l.sealed,
    Arr.map(l.entries, (e) =>
      e.trustStatus === undefined
        ? [e.id, e.kind, e.scope, e.statement, e.evidence]
        : [e.id, e.kind, e.scope, e.statement, e.evidence, e.trustStatus]
    ),
  ]);
export const AssumptionsLedger = St({
  schemaVersion: L("assumptions-ledger/1"),
  status: AssuranceStatus,
  sealed: B,
  entries: A(AssumptionEntry),
  ledgerDigest: H,
}).check(
  F((l) => {
    if (!keysSorted(l.entries, (e) => e.id)) return "non-canonical assumptions";
    if (l.entries.length === 0 && l.status !== "inconclusive")
      return "explicit entries required";
    if (l.status === "verified" && !l.sealed)
      return "verified ledger must be sealed";
    if (
      l.status === "verified" &&
      Arr.some(
        l.entries,
        (e) =>
          e.kind === "assumption" ||
          e.kind === "ignored-domain" ||
          e.kind === "z3-only"
      )
    )
      return "verified forbids assumption, ignored-domain or z3-only";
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
    entries: sortBy(i.entries, (e) => e.id),
  };
  return S.decodeResult(AssumptionsLedger)({ ...b, ledgerDigest: axH(b) });
};
const IntentLedgerEntry = St({
  symbolId: NE,
  seamId: NE,
  justification: NE,
  approvedBy: NE,
  evidenceDigest: H,
});
type IntentLedgerEntry = typeof IntentLedgerEntry.Type;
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
  schemaVersion: L("intent-ledger/1"),
  entries: A(IntentLedgerEntry),
  ledgerDigest: H,
}).check(
  F((l) =>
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
const vacuityOrder = Order.Tuple([
  Order.String,
  Order.Number,
  Order.String,
  Order.String,
]);
const premiseOrder = Order.mapInput(
  Order.Tuple([Order.String, Order.String]),
  ([name, tag]: readonly [string, string, S.Json]) => [name, tag] as const
);
const premisesPart = (
  claims: ReadonlyArray<SurfaceClaim>
): ReadonlyArray<S.Json> => {
  const rows = Arr.flatMap(claims, ({ name, premises }) =>
    premises === undefined
      ? []
      : [[name, premisesEvidence(premises), premiseRows(premises)] as const]
  );
  return rows.length === 0 ? [] : [["premises", Arr.sort(rows, premiseOrder)]];
};
const provenancePart = (p: ReceiptProvenance): ReadonlyArray<S.Json> => [
  "provenance",
  p.gitSha,
  p.gitDirty,
  p.cliFlags,
  p.unitDigest,
  Arr.flatMap(
    TOOL_BINARY_NAMES,
    (name): ReadonlyArray<readonly [string, H]> => {
      const digest = p.toolBinaryDigests[name];
      return digest === undefined ? [] : [[name, digest]];
    }
  ),
  ...(p.vcSetDigest === undefined ? [] : [["vcSetDigest", p.vcSetDigest]]),
  ...(p.solverVersion === undefined
    ? []
    : [["solverVersion", p.solverVersion]]),
];
export const receiptDigest = (r: VerificationReceipt) =>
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
    ...premisesPart(r.claims),
    ...(r.forbiddenDecls === undefined
      ? []
      : [["forbiddenDecls", r.forbiddenDecls]]),
    ...(r.reusedOleans === undefined
      ? []
      : [
          [
            "reusedOleans",
            r.reusedOleans.modules,
            r.reusedOleans.sha256,
            Arr.map(r.reusedOleans.metaRoots, (m) => [m.root, m.sha256]),
          ],
        ]),
    ...(r.policy === undefined ? [] : [["policy", r.policy.policyDigest]]),
    ...(r.provenance === undefined ? [] : [provenancePart(r.provenance)]),
  ]);
export type ReceiptHmacError =
  | "invalid-receipt"
  | "empty-hmac-key"
  | "missing-hmac"
  | "hmac-mismatch";
type HmacSecret = string | Uint8Array;
const usableHmacKey = (key: Uint8Array): Uint8Array | undefined =>
  key.some((byte) => byte !== 0) ? key : undefined;
const normalizeHmacKey = (secret: HmacSecret): Uint8Array | undefined => {
  if (typeof secret === "string")
    return Str.trim(secret).length > 0 && secret.isWellFormed()
      ? usableHmacKey(Buffer.from(secret, "utf8"))
      : undefined;
  return secret instanceof Uint8Array ? usableHmacKey(secret) : undefined;
};
export const isUsableHmacKey = (secret: HmacSecret): boolean =>
  normalizeHmacKey(secret) !== undefined;
const computeReceiptHmacBytes = (
  r: VerificationReceipt,
  key: Uint8Array
): Buffer => createHmac("sha256", key).update(receiptDigest(r)).digest();
type ReceiptHmacSigned = Result.Result<
  VerificationReceipt,
  "invalid-receipt" | "empty-hmac-key"
>;
type ReceiptHmacVerified = Result.Result<VerificationReceipt, ReceiptHmacError>;
export const signReceiptHmac: {
  (secret: HmacSecret): (receipt: VerificationReceipt) => ReceiptHmacSigned;
  (receipt: VerificationReceipt, secret: HmacSecret): ReceiptHmacSigned;
} = dual(
  2,
  (receipt: VerificationReceipt, secret: HmacSecret): ReceiptHmacSigned => {
    const key = normalizeHmacKey(secret);
    if (key === undefined) return Result.fail("empty-hmac-key");
    const decoded = S.decodeResult(VerificationReceipt)(receipt, strict);
    if (Result.isFailure(decoded)) return Result.fail("invalid-receipt");
    const r = decoded.success;
    const hex = computeReceiptHmacBytes(r, key).toString("hex");
    const hmacSha256: HmacSha256Tag = `${HMAC_PREFIX}${hex}`;
    return Result.succeed({ ...r, hmacSha256 });
  }
);
export const verifyReceiptHmac: {
  (secret: HmacSecret): (receipt: unknown) => ReceiptHmacVerified;
  (receipt: unknown, secret: HmacSecret): ReceiptHmacVerified;
} = dual(2, (receipt: unknown, secret: HmacSecret): ReceiptHmacVerified => {
  const key = normalizeHmacKey(secret);
  if (key === undefined) return Result.fail("empty-hmac-key");
  const decoded = S.decodeUnknownResult(VerificationReceipt)(receipt, strict);
  if (Result.isFailure(decoded)) return Result.fail("invalid-receipt");
  const r = decoded.success;
  if (r.hmacSha256 === undefined) return Result.fail("missing-hmac");
  const actual = computeReceiptHmacBytes(r, key);
  const expected = Buffer.from(
    Str.slice(HMAC_PREFIX.length)(r.hmacSha256),
    "hex"
  );
  if (
    actual.byteLength !== expected.byteLength ||
    !timingSafeEqual(actual, expected)
  )
    return Result.fail("hmac-mismatch");
  return Result.succeed(r);
});
export interface DeriveReceiptInput {
  readonly parent: VerificationReceipt;
  readonly patch: Partial<Omit<VerificationReceipt, "hmacSha256">>;
  readonly secret?: HmacSecret;
}
export const deriveReceipt = (
  input: DeriveReceiptInput
): ReceiptHmacVerified => {
  const { parent, patch, secret } = input;
  const base =
    secret === undefined
      ? Result.succeed(parent)
      : verifyReceiptHmac(parent, secret);
  if (Result.isFailure(base)) return Result.fail(base.failure);
  const { hmacSha256: _, ...unsigned } = { ...base.success, ...patch };
  if (secret !== undefined) return signReceiptHmac(unsigned, secret);
  return Result.mapError(
    S.decodeResult(VerificationReceipt)(unsigned, strict),
    () => "invalid-receipt" as const
  );
};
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
export const checkReceiptEvidenceStructure = (input: {
  readonly moduleName: string;
  readonly kind?: RealizationKind;
  readonly specHash: H;
  readonly backend: VerifierBackendKind;
  readonly toolchain: string;
  readonly artifactDigest: H;
  readonly extractionDigest: H;
  readonly vectorsDigest: H;
  readonly theorems: ReadonlyArray<typeof AssuranceTheorem.Type>;
  readonly receipt: VerificationReceipt;
  readonly expectedReceiptDigest: H;
  readonly allowedAxioms?: ReadonlyArray<KernelAxiom>;
  readonly maxTcbLoc?: number;
}): Result.Result<ReadonlyArray<RealizationEvidenceBinding>, string> => {
  if (!S.is(H)(input.expectedReceiptDigest))
    return Result.fail("receipt-digest-mismatch");
  const maxTcb = input.maxTcbLoc ?? DEFAULT_DE_BRUIJN_BUDGET_LOC;
  if (!Number.isInteger(maxTcb) || maxTcb <= 0)
    return Result.fail("invalid-policy");
  const decoded = S.decodeResult(VerificationReceipt)(input.receipt, strict);
  if (Result.isFailure(decoded)) return Result.fail("invalid-receipt");
  const r = decoded.success;
  if (r.mode === "diagnostic")
    return Result.fail("diagnostic-receipt-rejected");
  if (!vacuityOk(r.vacuity)) return Result.fail("vacuous-theorem");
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
  if (!uniqueBy(r.claims, (c) => c.name)) return Result.fail("duplicate-claim");
  if (input.theorems.length === 0 || !uniqueBy(input.theorems, (t) => t.name))
    return Result.fail("missing-theorems");
  if (
    r.theoremCount !== input.theorems.length ||
    r.claims.length !== input.theorems.length
  )
    return Result.fail("theorem-count-mismatch");
  const [expectedKind, policy] = [
    input.kind ?? "no-std-rust",
    new Set(input.allowedAxioms ?? STANDARD_KERNEL_AXIOMS),
  ];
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
    const ok =
      b.moduleName === input.moduleName &&
      b.kind === expectedKind &&
      b.artifactDigest === input.artifactDigest &&
      b.extractionDigest === input.extractionDigest &&
      b.theoremDigest === thm.digest &&
      b.vectorsDigest === input.vectorsDigest &&
      b.specHash === input.specHash &&
      b.toolchain === input.toolchain;
    if (!ok) return Result.fail("evidence-binding-mismatch");
    bindings.push(b);
  }
  return Result.succeed(bindings);
};
const [WITNESS_VERSION, VERDICT_VERSION, MAX_BOUNDARY_WITNESSES] = [
  "seam-witness/1",
  "seam-verdict/1",
  5,
] as const;
export const GATE_EXIT_CODES = {
  PASS_SEALED: 0,
  INFRA_ERROR: 1,
  IMPL_VIOLATION: 2,
  BOUNDARY_CHANGE: 3,
  VACUOUS_CHECK: 2,
  TRANSLATION_MISMATCH: 4,
} as const;
const isJsonArray = (v: S.Json): v is S.JsonArray => Arr.isArray(v);
const encodeScalar = S.encodeResult(S.fromJsonString(S.Json));
const encodeFallback = (v: S.Json): string =>
  Result.getOrElse(encodeScalar(v), () => "!non-json");
const SAFE_JSON_STRING_RE = /^[ !#-[\]-~]*$/u;
const quoteJsonString = (s: string): string =>
  SAFE_JSON_STRING_RE.test(s) ? `"${s}"` : encodeFallback(s);
const scalarText = (v: S.Json): string => {
  if (typeof v === "string") return quoteJsonString(v);
  if (typeof v === "number")
    return Number.isFinite(v) ? String(v) : "!non-json";
  if (typeof v === "boolean") return v ? "true" : "false";
  if (v === null) return "null";
  return "!non-json";
};
export const canonicalJson = (v: S.Json): string => {
  if (isJsonArray(v)) {
    let out = "[";
    for (let i = 0; i < v.length; i += 1) {
      if (i > 0) out += ",";
      const item = v[i];
      out += item === undefined ? "!non-json" : canonicalJson(item);
    }
    return `${out}]`;
  }
  if (v === null || typeof v !== "object") return scalarText(v);
  const keys = Rec.keys<string, S.Json | undefined>(v);
  if (keys.length > 1) keys.sort();
  let out = "{";
  for (let i = 0; i < keys.length; i += 1) {
    if (i > 0) out += ",";
    const k = keys[i] ?? "";
    const x = v[k];
    out += `${quoteJsonString(k)}:${x === undefined ? "!non-json" : canonicalJson(x)}`;
  }
  return `${out}}`;
};
const optionalJson = (v: S.Json | undefined) =>
  v === undefined ? [] : [canonicalJson(v)];
const witnessHeader = {
  schemaVersion: L(WITNESS_VERSION),
  seamId: NE,
  property: NE,
};
const WitnessShape = U([
  St({
    ...witnessHeader,
    kind: L("counterexample"),
    input: S.Json,
    expected: Opt(S.Json),
    observed: Opt(S.Json),
    witnessDigest: H,
  }),
  St({
    ...witnessHeader,
    kind: L("trace"),
    initialState: S.Json,
    events: S.NonEmptyArray(S.Json),
    witnessDigest: H,
  }),
]);
type Unsealed<T> = T extends unknown
  ? Omit<T, "schemaVersion" | "witnessDigest" | "verdictDigest">
  : never;
export type WitnessEnvelopeInput = Unsealed<typeof WitnessShape.Type>;
const witnessEnvelopeDigest = (w: WitnessEnvelopeInput) =>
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
  F(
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
const vh = { schemaVersion: L(VERDICT_VERSION) };
const sp = { baseSolidSpecHash: H, headSolidSpecHash: H };
const VerdictShape = U([
  St({
    ...vh,
    verdict: L("PASS_SEALED"),
    ...sp,
    manifestDigest: H,
    rung: AssuranceRung,
    requiredRung: AssuranceRung,
    verdictDigest: H,
  }),
  St({
    ...vh,
    verdict: Lit(["INFRA_ERROR", "VACUOUS_CHECK"]),
    reason: NE,
    verdictDigest: H,
  }),
  St({
    ...vh,
    verdict: L("IMPL_VIOLATION"),
    ...sp,
    counterexample: WitnessEnvelope,
    verdictDigest: H,
  }),
  St({
    ...vh,
    verdict: L("BOUNDARY_CHANGE"),
    ...sp,
    witnesses: A(WitnessEnvelope).check(
      S.isMinLength(1),
      S.isMaxLength(MAX_BOUNDARY_WITNESSES)
    ),
    verdictDigest: H,
  }),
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
const gateVerdictDigest = (v: GateVerdictInput) =>
  digestOf(VERDICT_VERSION, [v.verdict, ...verdictParts(v)]);
const verdictProblem = (v: GateVerdictInput): string | undefined => {
  switch (v.verdict) {
    case "INFRA_ERROR":
    case "VACUOUS_CHECK":
      return undefined;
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
  F(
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
  readonly baseSolidSpecHash: H;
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
) => (Result.isSuccess(r) ? r.success : infra(reason));
export const decideGate = (e: GateEvidence): GateVerdict => {
  if (e.infraError !== undefined) return infra(e.infraError);
  if (!S.is(H)(e.baseSolidSpecHash) || !S.is(AssuranceRung)(e.requiredRung))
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
  if (pair.baseSolidSpecHash !== pair.headSolidSpecHash)
    return witnesses.length === 0
      ? infra("boundary-witnesses-required")
      : orInfra(
          makeGateVerdict({ verdict: "BOUNDARY_CHANGE", ...pair, witnesses }),
          "boundary-witness-budget-exceeded"
        );
  if (witnesses.length > 0) return infra("unexpected-boundary-witnesses");
  if (e.counterexample !== undefined)
    return !S.is(WitnessEnvelope)(e.counterexample)
      ? infra("invalid-counterexample")
      : orInfra(
          makeGateVerdict({
            verdict: "IMPL_VIOLATION",
            ...pair,
            counterexample: e.counterexample,
          }),
          "invalid-counterexample"
        );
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
