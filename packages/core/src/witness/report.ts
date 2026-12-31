import * as A from "effect/Array";
import * as Match from "effect/Match";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  type DeclFinding,
  type DriftKind,
  rpl,
  type WitnessReport,
} from "./core.ts";
import { renderSpecDriftRepro, type WitnessReproSnippet } from "./repro.ts";

const cl = (v: string) => rpl(/[|`\r\n]+/g, " ")(v);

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

type VerdictReport = WitnessReport &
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

const renOf = (f: DeclFinding): string | undefined => {
  const direct = f.renamedTo ? Str.trim(f.renamedTo) : "";
  if (direct !== "") return direct;
  const m = /^renamed to ([^\s;,`]+)(?:[\s;,]|$)/.exec(Str.trim(f.detail));
  if (!m?.[1]) return undefined;
  const cap = rpl(/\.$/, "")(m[1]);
  return cap !== "" ? cap : undefined;
};

const reportFacts = (r: VerdictReport) => {
  const dec = (f: DeclFinding) =>
    A.join([f.kind, f.direction, renOf(f) ?? "", f.declKind], "\0");
  const pairBad = (a: DeclFinding, b: DeclFinding) =>
    dec(a) !== dec(b) ||
    (a.witness !== undefined &&
      b.witness !== undefined &&
      a.witness.input === b.witness.input &&
      (a.witness.baseOutcome !== b.witness.baseOutcome ||
        a.witness.headOutcome !== b.witness.headOutcome));
  const groups = new Map<string, Array<DeclFinding>>();
  for (const f of r.findings)
    groups.set(f.name, [...(groups.get(f.name) ?? []), f]);
  const conflicts = A.flatMap([...groups], ([name, g]) => {
    let bad = false;
    for (let i = 0; i < g.length && !bad; i += 1)
      for (let j = i + 1; j < g.length; j += 1) {
        const [a, b] = [g[i], g[j]];
        if (a && b && pairBad(a, b)) bad = true;
      }
    return g.length > 1 && bad ? [{ name, n: g.length }] : [];
  });
  const act = A.filter(r.findings, (f) => f.kind !== "REFACTOR_ONLY");
  const union = A.dedupe([
    ...r.unmentionedSymbols,
    ...A.flatMap(r.findings, (f) => (f.unmentioned ? [f.name] : [])),
  ]);
  const isSev = (k: DriftKind) =>
    k === "SILENT_WEAKENING" || k === "UNCOVERED_CHANGE";
  const sevVerdict = isSev(r.verdict);
  const sevFinding = A.some(
    r.findings,
    (f) =>
      isSev(f.kind) || f.direction === "weaker" || f.direction === "removed"
  );
  const specUnderRefactor = r.verdict === "REFACTOR_ONLY" && act.length > 0;
  const nonEquivRefactor = A.findFirst(
    r.findings,
    (f) =>
      f.kind === "REFACTOR_ONLY" &&
      f.direction !== "equivalent" &&
      !(f.declKind === "def" && f.direction === "added")
  );
  const isUnres = (f: DeclFinding) =>
    f.direction === "unknown" || f.direction === "incomparable";
  const witlessIncomp = A.findFirst(
    r.findings,
    (f) => f.direction === "incomparable" && f.witness === undefined
  );
  const unknownAny = A.some(r.findings, (f) => f.direction === "unknown");
  const emptyContradiction = act.length === 0 && r.verdict !== "REFACTOR_ONLY";
  const effBlock =
    r.blocking ||
    A.some(
      r.obligations ?? [],
      (o) => !C.gatePasses(o.verdict, r.strict ?? true)
    ) ||
    conflicts.length > 0 ||
    sevVerdict ||
    sevFinding ||
    specUnderRefactor ||
    nonEquivRefactor._tag === "Some" ||
    A.some(r.findings, isUnres) ||
    A.some(union, (name) => !A.some(act, (f) => f.name === name)) ||
    emptyContradiction;
  return {
    conflicts,
    act,
    union,
    sevVerdict,
    sevFinding,
    specUnderRefactor,
    nonEquivRefactor,
    witlessIncomp,
    unknownAny,
    emptyContradiction,
    effBlock,
    isUnres,
  };
};

export const effectiveBlocking = (r: VerdictReport): boolean =>
  reportFacts(r).effBlock;

const fenceFor = (source: string) => {
  let longest = 2;
  for (const match of Str.matchAll(/`+/g)(source))
    longest = Math.max(longest, match[0].length);
  return Str.repeat(longest + 1)("`");
};

const reproMarkdown = (r: WitnessReport) => {
  const snippets: Array<WitnessReproSnippet> = [];
  const seen = new Set<string>();
  for (const f of r.findings) {
    const snippet =
      f.witness !== undefined ? renderSpecDriftRepro(f) : f.reproSnippet;
    if (snippet === undefined || seen.has(snippet.source)) continue;
    seen.add(snippet.source);
    snippets.push(snippet);
  }
  if (snippets.length === 0) return "";
  return `\n\n#### Runnable repro snippets\n\n${A.join(
    A.map(snippets, (snippet) => {
      const fence = fenceFor(snippet.source);
      return `\`${cl(snippet.subject)}\`:\n\n${fence}js\n${snippet.source}\n${fence}`;
    }),
    "\n\n"
  )}`;
};

export const formatApprovals = (
  report: Pick<WitnessReport, "acceptedAxiomUses">
) => {
  const uses = report.acceptedAxiomUses ?? [];
  if (uses.length === 0) return "";
  const rows = A.map(
    uses,
    (use) => `- ${cl(use.declaration)} uses ${cl(use.axiom)}`
  );
  return `\n\nAccepted axiom uses (${String(uses.length)})\n${A.join(rows, "\n")}`;
};

export const renderPrReport = (r: VerdictReport): string => {
  const {
    conflicts,
    act,
    union,
    sevVerdict,
    sevFinding,
    specUnderRefactor,
    nonEquivRefactor,
    witlessIncomp,
    unknownAny,
    emptyContradiction,
    effBlock,
    isUnres,
  } = reportFacts(r);
  const ledger = `${formatApprovals(r)}\n\n${renderAssuranceLedger(
    buildAssuranceLedger({ report: r })
  )}`;
  const repro = reproMarkdown(r);
  const hd = `### Proofseam Spec-Drift Witness: \`${r.verdict}\` (${effBlock ? "BLOCK" : "PASS"})\nMode: \`${r.mode}\` | Toolchain: \`${cl(r.toolchain)}\` | Elapsed: \`${String(r.durationMs)}ms\``;
  const warns: Array<string> = A.map(
    conflicts,
    (c) =>
      `Inconsistent duplicate findings for \`${cl(c.name)}\`: conflicting decisions across ${String(c.n)} occurrences.`
  );
  if (unknownAny)
    warns.push("Unresolved unknown direction cannot pass cleanly.");
  if (sevFinding && r.verdict === "REFACTOR_ONLY")
    warns.push(`Report verdict \`${r.verdict}\` contradicts severe findings.`);
  if ((sevVerdict || sevFinding) && !r.blocking)
    warns.push("Severe verdict or findings contradict blocking: false.");
  if (specUnderRefactor) warns.push("Verdict contradicts actionable findings.");
  if (nonEquivRefactor._tag === "Some")
    warns.push(
      `REFACTOR_ONLY finding for \`${cl(nonEquivRefactor.value.name)}\` with direction \`${nonEquivRefactor.value.direction}\` contradicts equivalent refactor claim.`
    );
  if (witlessIncomp._tag === "Some")
    warns.push(
      `Witnessless incomparable finding for \`${cl(witlessIncomp.value.name)}\` remains unresolved and contradicts a clean pass.`
    );

  if (emptyContradiction && !r.blocking)
    warns.push(
      "Verdict contradicts blocking: false with no actionable findings."
    );
  const warn =
    warns.length > 0
      ? `\n\n${A.join(
          A.map(warns, (w) => `Warning: ${w}`),
          "\n"
        )}`
      : "";
  const us = A.map(union, (x) => `\`${cl(x)}\``);
  const unm = us.length > 0 ? `\n\nUnmentioned: ${A.join(us, ", ")}` : "";
  const isAdd = (f: DeclFinding) =>
    f.kind === "REFACTOR_ONLY" &&
    f.declKind === "def" &&
    f.direction === "added";
  const addNs = A.map(A.filter(r.findings, isAdd), (f) => `\`${cl(f.name)}\``);
  const addedLine =
    addNs.length > 0 ? `\n\nAdded definitions: ${A.join(addNs, ", ")}` : "";
  const discLine = `Disclosure (unmentioned): ${String(union.length)}.`;
  if (act.length === 0) {
    const clean = r.verdict === "REFACTOR_ONLY" && !effBlock;
    const msg = clean
      ? "No behavioral drift detected."
      : "No actionable findings rendered; the report verdict remains unresolved.";
    const unr0 = A.length(A.filter(r.findings, isUnres));
    return `${hd}${warn}\n\n${msg}\n\nObligations: removed=0, weakened=0, introduced=0, unresolved=${String(unr0)}. ${discLine}${unm}${addedLine}${ledger}${repro}`;
  }
  const counts = {
    removed: 0,
    weakened: 0,
    introduced: 0,
    unresolved: A.length(A.filter(r.findings, isUnres)),
  };
  for (const f of act) {
    if (isUnres(f)) continue;
    if (f.direction === "removed") counts.removed += 1;
    else if (f.kind === "SILENT_WEAKENING" || f.direction === "weaker")
      counts.weakened += 1;
    else counts.introduced += 1;
  }
  const summary = `\n\nObligations: removed=${String(counts.removed)}, weakened=${String(counts.weakened)}, introduced=${String(counts.introduced)}, unresolved=${String(counts.unresolved)}. Disclosure (unmentioned): ${String(union.length)}.`;
  const clauseSummary = (f: DeclFinding) =>
    !f.clauses || f.clauses.length === 0
      ? ""
      : `; clauses: ${A.join(
          A.map(f.clauses, (c) => {
            const w = c.witness
              ? ` (\`${cl(c.witness.input)}\`: base=\`${cl(c.witness.baseOutcome)}\`, head=\`${cl(c.witness.headOutcome)}\`)`
              : "";
            return `[${String(c.index)}] ${c.direction}${w}`;
          }),
          ", "
        )}`;
  const evOf = (f: DeclFinding) => {
    const base = f.witness
      ? `\`${cl(f.witness.input)}\`: base=\`${cl(f.witness.baseOutcome)}\`, head=\`${cl(f.witness.headOutcome)}\`${Str.trim(f.detail) ? `; ${cl(f.detail)}` : ""}`
      : cl(f.detail);
    return `${base}${clauseSummary(f)}`;
  };
  const row = (f: DeclFinding, ev: string) => {
    const to = renOf(f);
    const nm = to ? `\`${cl(f.name)}\` → \`${cl(to)}\`` : `\`${cl(f.name)}\``;
    return `| ${nm} (${f.declKind}) | \`${f.unmentioned ? `${f.kind} (UNMENTIONED)` : f.kind}\` | ${f.direction} | ${ev} |`;
  };
  const tbl = (hdr: string, fs: ReadonlyArray<DeclFinding>, prop: boolean) =>
    `\n\n| Declaration | Kind | Direction | ${hdr} |\n| --- | --- | --- | --- |\n${A.join(
      A.map(fs, (f) => {
        const b = evOf(f);
        if (!prop || !(f.causedBy && f.causedBy.length > 0)) return row(f, b);
        const via = A.join(
          A.map(f.causedBy ?? [], (x) => `\`${cl(x)}\``),
          ", "
        );
        return row(f, `via ${via}${b ? `; ${b}` : ""}`);
      }),
      "\n"
    )}`;
  const dirA = A.filter(act, (f) => f.origin !== "propagated");
  const propA = A.filter(act, (f) => f.origin === "propagated");
  if (propA.length === 0)
    return `${hd}${warn}${summary}${tbl("Witness / Detail", act, false)}${unm}${addedLine}${ledger}${repro}`;
  const dT = dirA.length > 0 ? tbl("Witness / Detail", dirA, false) : "";
  const pT = `\n\n#### Propagated Drift (${String(propA.length)})${tbl("Root Cause / Detail", propA, true)}`;
  return `${hd}${warn}${summary}${dT}${pT}${unm}${addedLine}${ledger}${repro}`;
};
