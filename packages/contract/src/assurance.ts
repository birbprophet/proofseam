import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";

import { digestOf, strictlySorted, strictlySortedStrings } from "./internal.ts";
import type { TheoremSignature } from "./ir.ts";
import { Sha256Digest, ToolchainPin } from "./merkle.ts";
import {
  CaseId,
  conformanceVectorDigest,
  type KernelAxiom,
  parseRealizationEvidence,
  type RealizationEvidenceBinding,
  type RealizationKind,
  STANDARD_KERNEL_AXIOMS,
} from "./realization.ts";
import {
  DEFAULT_DE_BRUIJN_BUDGET_LOC,
  nonVacuityFailure,
  receiptDischargesAll,
  VerificationReceipt,
  type VerifierBackendKind,
  withinAuditBudget,
} from "./receipt.ts";
import { AssuranceRung, RUNG_TRUST_FLOOR, satisfiesRung } from "./rung.ts";
import { WellFormedString as NE } from "./text.ts";
import {
  computeTrustClosure,
  declaredPropNodeIds,
  isSettledTrustStatus,
  isTrustGraphClosed,
  meetTrustStatus,
  satisfiesTrustStatus,
  TrustClosureReport,
  TrustGraph,
  type TrustNodeKind,
  TrustStatus,
} from "./trust.ts";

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
const entryTrustStatuses = (
  entries: ReadonlyArray<AssumptionEntry>
): ReadonlyMap<string, TrustStatus> => {
  const map = new Map<string, TrustStatus>();
  for (const e of entries) {
    if (e.trustStatus !== undefined) {
      const prev = map.get(e.id);
      map.set(
        e.id,
        prev === undefined
          ? e.trustStatus
          : meetTrustStatus(prev, e.trustStatus)
      );
    }
  }
  return map;
};
const ENTRY_TRUST_KIND = {
  axiom: "pinned",
  precondition: "assumption",
  assumption: "assumption",
  "ignored-domain": "assumption",
} as const satisfies Record<AssumptionKind, TrustNodeKind>;
const entryTrustKinds = (
  entries: ReadonlyArray<AssumptionEntry>
): ReadonlyMap<string, TrustNodeKind> => {
  const map = new Map<string, TrustNodeKind>();
  for (const e of entries) {
    map.set(e.id, ENTRY_TRUST_KIND[e.kind]);
  }
  return map;
};
const hasTrustGraphAssumptions = (graph: TrustGraph): boolean =>
  Arr.some(graph.nodes, (n) => n.kind === "assumption") ||
  Arr.some(graph.edges, (e) => e.kind === "assumes");
const axH = (l: Omit<AssumptionsLedger, "ledgerDigest">) =>
  digestOf("assumptions-ledger/1", [
    l.schemaVersion,
    l.status,
    l.sealed,
    Arr.map(l.entries, axEntryHashPart),
    ...(l.trustGraph === undefined
      ? []
      : [["trust-graph", l.trustGraph.graphDigest]]),
  ]);

export const AssumptionsLedger = St({
  schemaVersion: S.Literal("assumptions-ledger/1"),
  status: AssuranceStatus,
  sealed: S.Boolean,
  entries: A(AssumptionEntry),
  trustGraph: S.optionalKey(TrustGraph),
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
    if (
      l.status === "verified" &&
      l.trustGraph !== undefined &&
      hasTrustGraphAssumptions(l.trustGraph)
    )
      return "verified forbids assumption nodes or assumes edges in trust graph";
    if (
      l.status === "verified" &&
      l.trustGraph !== undefined &&
      !isTrustGraphClosed({
        graph: l.trustGraph,
        extraStatuses: entryTrustStatuses(l.entries),
        extraKinds: entryTrustKinds(l.entries),
      })
    )
      return "verified forbids unsettled trust graph dependencies";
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

export interface ComputeLedgerTrustClosureInput {
  readonly ledger: AssumptionsLedger;
  readonly targets?: ReadonlyArray<string>;
}

export const computeLedgerTrustClosure = (
  input: AssumptionsLedger | ComputeLedgerTrustClosureInput
): Result.Result<TrustClosureReport, S.SchemaError> => {
  const ledger = "schemaVersion" in input ? input : input.ledger;
  const targets = "schemaVersion" in input ? undefined : input.targets;
  if (ledger.trustGraph === undefined) {
    return Result.fail(
      new S.SchemaError(
        new SchemaIssue.InvalidValue(
          { message: "assumptions ledger has no trust graph" },
          ledger
        )
      )
    );
  }
  return computeTrustClosure({
    graph: ledger.trustGraph,
    ...(targets === undefined ? {} : { targets }),
    extraStatuses: entryTrustStatuses(ledger.entries),
    extraKinds: entryTrustKinds(ledger.entries),
  });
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

export const findIntentEntry: {
  (s: string, y: string): (l: IntentLedger) => Option.Option<IntentLedgerEntry>;
  (l: IntentLedger, s: string, y: string): Option.Option<IntentLedgerEntry>;
} = dual(3, (l: IntentLedger, s: string, y: string) =>
  Arr.findFirst(l.entries, (e) => e.seamId === s && e.symbolId === y)
);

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

export { conformanceVectorDigest };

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

const manifestTrustTargets = (
  theorems: ReadonlyArray<{ readonly name: string }>,
  graph: TrustGraph
): ReadonlyArray<string> => [
  ...Arr.map(theorems, (t) => t.name),
  ...declaredPropNodeIds(graph),
];

const expectedManifestTrustClosure = (
  assumptions: AssumptionsLedger,
  theorems: ReadonlyArray<{ readonly name: string }>
): TrustClosureReport | undefined => {
  if (assumptions.trustGraph === undefined) return undefined;
  const computed = computeTrustClosure({
    graph: assumptions.trustGraph,
    targets: manifestTrustTargets(theorems, assumptions.trustGraph),
    extraStatuses: entryTrustStatuses(assumptions.entries),
    extraKinds: entryTrustKinds(assumptions.entries),
  });
  return Result.isSuccess(computed) ? computed.success : undefined;
};

const trustClosureMatches = (b: AssuranceBody): boolean => {
  if (b.assumptions.trustGraph === undefined)
    return b.trustClosure === undefined;
  if (b.trustClosure === undefined) return false;
  const expected = expectedManifestTrustClosure(b.assumptions, b.theorems);
  return (
    expected !== undefined &&
    b.trustClosure.reportDigest === expected.reportDigest
  );
};

const trustClosureClosedForVerified = (b: AssuranceBody): boolean => {
  if (b.trustClosure === undefined)
    return b.assumptions.trustGraph === undefined;
  if (b.trustClosure.provedWithUnsettledDependencies.length > 0) return false;
  const closedProps = new Set(
    Arr.map(
      Arr.filter(
        b.trustClosure.claims,
        (c) =>
          c.targetKind === "prop" && c.ownStatus === "proved" && c.closedTrust
      ),
      (c) => c.targetId
    )
  );
  return Arr.every(b.theorems, (t) => closedProps.has(t.name));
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
    ...(b.trustClosure === undefined
      ? []
      : [["trust-closure", b.trustClosure.reportDigest]]),
    ...(b.rung === undefined ? [] : [["rung", b.rung]]),
  ]);

type RungEvidence = Pick<
  AssuranceManifest,
  "status" | "theorems" | "trustClosure" | "vectorCount"
>;

const closureSupports = (b: RungEvidence, rung: AssuranceRung): boolean => {
  const closure = b.trustClosure;
  if (closure === undefined || b.theorems.length === 0) return false;
  if (!Arr.every(closure.claims, (c) => c.closedTrust)) return false;
  return Arr.every(b.theorems, (t) =>
    Arr.some(
      closure.claims,
      (c) =>
        c.targetId === t.name &&
        c.targetKind === "prop" &&
        satisfiesTrustStatus(c.ownStatus, RUNG_TRUST_FLOOR[rung])
    )
  );
};

export const manifestRungCeiling = (
  b: RungEvidence
): Option.Option<AssuranceRung> => {
  if (b.status === "verified") return Option.some("Kernel-Proven");
  if (closureSupports(b, "SMT-Bounded")) return Option.some("SMT-Bounded");
  return b.vectorCount >= 1 &&
    (b.trustClosure === undefined || closureSupports(b, "Differential"))
    ? Option.some("Differential")
    : Option.none();
};

const rungAdmissible = (b: AssuranceBody): boolean =>
  b.rung === undefined ||
  Option.exists(manifestRungCeiling(b), satisfiesRung(b.rung));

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
  trustClosureMatches(b) &&
  (b.status === "verified"
    ? b.vectorCount >= 1 &&
      b.theorems.length >= 1 &&
      b.artifacts.length >= 1 &&
      b.assumptions.status === "verified" &&
      b.assumptions.sealed &&
      trustClosureClosedForVerified(b)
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
  trustClosure: S.optionalKey(TrustClosureReport),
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
  const trustClosure = expectedManifestTrustClosure(
    rest.assumptions,
    sortedTheorems
  );
  const closedPropIds =
    trustClosure === undefined
      ? new Set<string>()
      : new Set(
          Arr.map(
            Arr.filter(
              trustClosure.claims,
              (c) =>
                c.targetKind === "prop" &&
                c.ownStatus === "proved" &&
                c.closedTrust
            ),
            (c) => c.targetId
          )
        );
  const trustClosureClosed =
    trustClosure === undefined
      ? rest.assumptions.trustGraph === undefined
      : trustClosure.provedWithUnsettledDependencies.length === 0 &&
        Arr.every(sortedTheorems, (t) => closedPropIds.has(t.name));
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
    rest.assumptions.sealed &&
    trustClosureClosed;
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
    ...(trustClosure === undefined ? {} : { trustClosure }),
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

export type ReceiptStructureFailure =
  | "invalid-receipt"
  | "diagnostic-receipt-rejected"
  | "vacuous-theorem"
  | "invalid-policy"
  | "audit-budget-exceeded"
  | "receipt-digest-mismatch"
  | "receipt-backend-mismatch"
  | "receipt-module-mismatch"
  | "receipt-spec-mismatch"
  | "receipt-toolchain-mismatch"
  | "duplicate-claim"
  | "theorem-count-mismatch"
  | "missing-theorems"
  | "missing-proven-claim"
  | "disallowed-axiom-policy"
  | "wasm-check-required"
  | "evidence-binding-mismatch";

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
}): Result.Result<
  ReadonlyArray<RealizationEvidenceBinding>,
  ReceiptStructureFailure
> => {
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
