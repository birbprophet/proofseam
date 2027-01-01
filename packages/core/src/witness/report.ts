import * as A from "effect/Array";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  type DeclFinding,
  type DriftKind,
  rpl,
  type WitnessReport,
} from "./core.ts";
import {
  ASSURANCE_LEDGER_BUCKETS,
  AssuranceLedger,
  AssuranceLedgerBucket,
  type AssuranceLedgerInput,
  AssuranceLedgerRow,
  buildAssuranceLedger,
  cl,
  renderAssuranceLedger,
  type VerdictReport,
} from "./report-ledger.ts";
import { renderSpecDriftRepro, type WitnessReproSnippet } from "./repro.ts";

export {
  ASSURANCE_LEDGER_BUCKETS,
  AssuranceLedger,
  AssuranceLedgerBucket,
  type AssuranceLedgerInput,
  AssuranceLedgerRow,
  buildAssuranceLedger,
  renderAssuranceLedger,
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
