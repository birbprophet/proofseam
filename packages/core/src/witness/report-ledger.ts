import * as A from "effect/Array";
import * as Match from "effect/Match";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import { rpl, type WitnessReport } from "./core.ts";

export const cl = (v: string) => rpl(/[|`\r\n]+/g, " ")(v);

export const ASSURANCE_LEDGER_BUCKETS = [
  "proven",
  "tested",
  "trusted",
  "not-applicable",
] as const;
export const AssuranceLedgerBucket = S.Literals(ASSURANCE_LEDGER_BUCKETS);
export type AssuranceLedgerBucket = typeof AssuranceLedgerBucket.Type;

export const AssuranceLedgerRow = S.Struct({
  bucket: AssuranceLedgerBucket,
  label: S.String,
  count: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  summary: S.String,
  items: S.Array(S.String),
});
export type AssuranceLedgerRow = typeof AssuranceLedgerRow.Type;

const canonicalBucketOrder = (rows: ReadonlyArray<AssuranceLedgerRow>) =>
  rows.length === ASSURANCE_LEDGER_BUCKETS.length &&
  A.every(rows, (row, i) => row.bucket === ASSURANCE_LEDGER_BUCKETS[i]);

const AssuranceRung = S.Literals(C.ASSURANCE_RUNGS);
type AssuranceRung = typeof AssuranceRung.Type;

export const AssuranceLedger = S.Struct({
  status: C.AssuranceStatus,
  sealed: S.Boolean,
  rung: S.optionalKey(AssuranceRung),
  rows: S.Array(AssuranceLedgerRow).check(
    S.isMinLength(ASSURANCE_LEDGER_BUCKETS.length),
    S.isMaxLength(ASSURANCE_LEDGER_BUCKETS.length),
    S.makeFilter((rows) =>
      canonicalBucketOrder(rows)
        ? undefined
        : "ledger rows must cover all 4 buckets in canonical order"
    )
  ),
});
export type AssuranceLedger = typeof AssuranceLedger.Type;

interface VerdictEvidence {
  readonly obligations?: ReadonlyArray<C.Obligation> | undefined;
}

export type VerdictReport = WitnessReport &
  VerdictEvidence & { readonly strict?: boolean | undefined };

export interface AssuranceLedgerInput extends VerdictEvidence {
  readonly report?: VerdictReport | undefined;
  readonly assurance?: C.AssuranceManifest | undefined;
  readonly assumptions?: C.AssumptionsLedger | undefined;
  readonly status?: C.AssuranceStatus | undefined;
  readonly notApplicable?: ReadonlyArray<string> | undefined;
}

const bucketLabel = (bucket: AssuranceLedgerBucket): string =>
  Match.value(bucket).pipe(
    Match.when("proven", () => "Proven"),
    Match.when("tested", () => "Tested"),
    Match.when("trusted", () => "Trusted (TCB)"),
    Match.when("not-applicable", () => "Not applicable"),
    Match.exhaustive
  );

const bucketDescription = (bucket: AssuranceLedgerBucket): string =>
  Match.value(bucket).pipe(
    Match.when(
      "proven",
      () =>
        "Theorems verified by Lean kernel + independent kernel quorum under stated assumptions."
    ),
    Match.when(
      "tested",
      () =>
        "Properties checked via stateful MBT, conformance vectors, or boundary smokes."
    ),
    Match.when(
      "trusted",
      () =>
        "Unproved assumptions (axiom, opaque, FFI/external boundaries) explicitly enumerated."
    ),
    Match.when("not-applicable", () => "Out-of-scope properties."),
    Match.exhaustive
  );

const statusText = (status: C.AssuranceStatus): string =>
  Match.value(status).pipe(
    Match.when("verified", () => "verified"),
    Match.when("assumed", () => "assumed"),
    Match.when("inconclusive", () => "inconclusive"),
    Match.exhaustive
  );

const rungText = (rung: AssuranceRung): string =>
  Match.value(rung).pipe(
    Match.when("Kernel-Proven", () => "Kernel-Proven"),
    Match.when("SMT-Bounded", () => "SMT-Bounded"),
    Match.when("Differential", () => "Differential"),
    Match.exhaustive
  );

const assumptionBucket = (
  kind: C.AssumptionKind
): "trusted" | "not-applicable" =>
  Match.value(kind).pipe(
    Match.when("z3-only", () => "trusted" as const),
    Match.when("axiom", () => "trusted" as const),
    Match.when("assumption", () => "trusted" as const),
    Match.when("precondition", () => "trusted" as const),
    Match.when("ignored-domain", () => "not-applicable" as const),
    Match.exhaustive
  );

const formatAssumptionEntry = (entry: C.AssumptionEntry): string => {
  const trust =
    entry.trustStatus === undefined ? "" : ` [${entry.trustStatus}]`;
  return `${entry.kind} ${entry.id} (${entry.scope})${trust}: ${entry.statement}`;
};

const ledgerRow = (
  bucket: AssuranceLedgerBucket,
  items: ReadonlyArray<string>,
  note?: string
): AssuranceLedgerRow => {
  const unique = A.dedupe(items);
  const suffix = note === undefined ? "" : ` (${note})`;
  return {
    bucket,
    label: bucketLabel(bucket),
    count: unique.length,
    summary: `${bucketDescription(bucket)}${suffix}`,
    items: unique,
  };
};

const witnessTestedItems = (report?: WitnessReport): ReadonlyArray<string> =>
  report === undefined
    ? []
    : A.flatMap(report.findings, (f) => {
        const hasWitness =
          f.witness !== undefined ||
          (f.clauses !== undefined &&
            A.some(f.clauses, (c) => c.witness !== undefined));
        return hasWitness ? [`witness ${f.name}`] : [];
      });

const reportAxiomItems = (report?: WitnessReport): ReadonlyArray<string> =>
  report === undefined
    ? []
    : A.flatMap(report.findings, (f) =>
        f.declKind === "axiom" ? [`axiom ${f.name}`] : []
      );

const provenNoteFor = (manifest?: C.AssuranceManifest): string => {
  if (manifest === undefined) return "no sealed AssuranceManifest attached";
  if (manifest.status === "verified") return "sealed";
  return `status is ${statusText(manifest.status)}; ${String(manifest.theorems.length)} listed theorem(s) not counted as verified`;
};

const trustedNoteFor = (
  assumptions: C.AssumptionsLedger | undefined,
  itemCount: number,
  sealed: boolean
): string => {
  if (assumptions === undefined)
    return itemCount === 0 ? "no AssumptionsLedger attached" : "unsealed";
  return sealed ? "sealed" : "unsealed";
};

const classifyObligations = (
  obligations: ReadonlyArray<C.Obligation>,
  manifest: C.AssuranceManifest | undefined,
  entries: ReadonlyArray<C.AssumptionEntry>
) => {
  const trustedEntries: Array<string> = [];
  const notApplicableEntries: Array<string> = [];
  for (const entry of entries) {
    const target = assumptionBucket(entry.kind);
    if (target === "trusted") trustedEntries.push(formatAssumptionEntry(entry));
    else notApplicableEntries.push(formatAssumptionEntry(entry));
  }
  const covered = new Set(A.map(obligations, (o) => o.name));
  const disclosed = A.flatMap(entries, (e) =>
    e.kind === "ignored-domain" ? [] : [e.statement]
  );
  const proofLabel = (name: string, extra: ReadonlyArray<string>) => {
    const all = A.dedupe([...extra, ...disclosed]);
    const label = C.renderVerdict(
      A.isArrayNonEmpty(all)
        ? { kind: "proven-modulo", assumptions: all }
        : { kind: "proven-certified" }
    );
    return `${name}: ${label}`;
  };
  const provenItems: Array<string> = [];
  const tested: Array<string> = [];
  if (
    manifest?.status === "verified" &&
    !A.some(entries, (e) => e.kind === "z3-only")
  ) {
    for (const theorem of manifest.theorems) {
      if (!covered.has(theorem.name))
        provenItems.push(
          disclosed.length === 0 ? theorem.name : proofLabel(theorem.name, [])
        );
    }
  }
  let complete = true;
  for (const obligation of obligations) {
    const { name, verdict, provenance } = obligation;
    const bucket = C.obligationBucket(obligation);
    if (bucket !== "proven") complete = false;
    const extra = verdict.kind === "proven-modulo" ? verdict.assumptions : [];
    trustedEntries.push(...extra);
    if (bucket === "proven") {
      provenItems.push(proofLabel(name, extra));
    } else if (bucket === "not-applicable") {
      notApplicableEntries.push(`${name}: ${C.renderVerdict(verdict)}`);
    } else {
      const label = C.gatePasses(verdict, true)
        ? "TESTED"
        : C.renderVerdict(verdict);
      tested.push(`${name}: ${label} [${provenance}]`);
    }
  }
  return {
    provenItems,
    tested,
    complete,
    trustedEntries,
    notApplicableEntries,
  };
};

export const buildAssuranceLedger = (
  input: AssuranceLedgerInput
): AssuranceLedger => {
  const manifest = input.assurance ?? input.report?.assurance;
  const assumptions = manifest?.assumptions ?? input.assumptions;
  const status: C.AssuranceStatus =
    manifest?.status ??
    assumptions?.status ??
    (input.status === "assumed" ? "assumed" : "inconclusive");
  const sealed = assumptions?.sealed ?? false;
  const entries = assumptions?.entries ?? [];
  const obligations = [
    ...(input.report?.obligations ?? []),
    ...(input.obligations ?? []),
  ];
  const {
    provenItems,
    tested,
    complete,
    trustedEntries,
    notApplicableEntries,
  } = classifyObligations(obligations, manifest, entries);
  const vectorItems =
    manifest === undefined
      ? []
      : A.map(manifest.differentialVectors, (v) => `vector ${v.caseId}`);
  const externalItems =
    manifest === undefined
      ? []
      : A.map(manifest.allowedExternalDeps, (dep) => `external-dep ${dep}`);
  const testedItems = [
    ...tested,
    ...vectorItems,
    ...witnessTestedItems(input.report),
  ];
  const trustedItems = [
    ...trustedEntries,
    ...externalItems,
    ...reportAxiomItems(input.report),
  ];
  const notApplicableItems = [
    ...notApplicableEntries,
    ...(input.notApplicable ?? []),
  ];
  const rows: ReadonlyArray<AssuranceLedgerRow> = [
    ledgerRow("proven", provenItems, provenNoteFor(manifest)),
    ledgerRow(
      "tested",
      testedItems,
      testedItems.length === 0 ? "none recorded" : undefined
    ),
    ledgerRow(
      "trusted",
      trustedItems,
      trustedNoteFor(assumptions, trustedItems.length, sealed)
    ),
    ledgerRow(
      "not-applicable",
      notApplicableItems,
      notApplicableItems.length === 0 ? "none declared" : undefined
    ),
  ];
  return {
    status: complete || status !== "verified" ? status : "inconclusive",
    sealed,
    ...(!complete || manifest?.rung === undefined
      ? {}
      : { rung: manifest.rung }),
    rows,
  };
};

export const renderAssuranceLedger = (ledger: AssuranceLedger): string => {
  const rung =
    ledger.rung === undefined ? "" : ` | Rung: \`${rungText(ledger.rung)}\``;
  const header = `#### Assurance & TCB Ledger\n\nStatus: \`${statusText(ledger.status)}\` | Sealed: \`${ledger.sealed ? "yes" : "no"}\`${rung}\n\n| Bucket | Count | Summary | Items |\n| --- | --- | --- | --- |`;
  const rows = A.map(ledger.rows, (row) => {
    const items =
      row.items.length === 0
        ? "—"
        : A.join(
            A.map(row.items, (item) => `\`${cl(item)}\``),
            ", "
          );
    return `| **${row.label}** | ${String(row.count)} | ${cl(row.summary)} | ${items} |`;
  });
  return `${header}\n${A.join(rows, "\n")}`;
};
