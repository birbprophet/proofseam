import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";

import * as C from "../contract/index.ts";
import { assayGatePassed, type ModuleAssayReport } from "./assay-gate.ts";
import {
  type ElaboratedDefInfo,
  type LeanAuditReport,
  type OleanArtifact,
  STD_AX,
} from "./types.ts";
import { extractAssumptionsFromAuditReport } from "./verdict-axioms.ts";

const ANTI_THEATER_KILL_FLOOR_PCT = 100;

export interface AntiTheaterEvidence {
  readonly audit: LeanAuditReport;
  readonly replay: {
    readonly checkerDigest: C.Sha256Digest;
    readonly modules: ReadonlyArray<OleanArtifact>;
    readonly rehashed: ReadonlyArray<OleanArtifact>;
  };
  readonly assay: ModuleAssayReport;
  readonly target: string;
  readonly theorem: string;
  readonly entry: string;
}

export interface AntiTheaterCandidate {
  readonly nodes: ReadonlyArray<string>;
  readonly receipt: C.AntiTheaterReceipt;
}

type Edge = readonly [string, string];

const closureFrom = (
  start: string,
  next: (name: string) => ReadonlyArray<string>
): ReadonlySet<string> => {
  const seen = new Set([start]);
  for (const name of seen) for (const other of next(name)) seen.add(other);
  return seen;
};

const isEmitter = (d: ElaboratedDefInfo | undefined): boolean =>
  d !== undefined && d.isPublic && !d.isAuxiliary && !d.isProp && !d.isType;

const callSlice = ({
  audit,
  entry,
  target,
}: AntiTheaterEvidence): ReadonlyArray<Edge> => {
  const defs = new Map(
    Arr.map(audit.elaboratedDefs ?? [], (d) => [d.name, d] as const)
  );
  const root = defs.get(entry);
  if (
    !isEmitter(root) ||
    root?.moduleName !== audit.receipt.moduleName ||
    !isEmitter(defs.get(target))
  )
    return [];
  const calls = (name: string) =>
    Arr.filter(
      defs.get(name)?.calls ?? [],
      (callee) => callee !== name && defs.has(callee)
    );
  const callers = new Map<string, Array<string>>();
  for (const name of defs.keys())
    for (const callee of calls(name))
      callers.set(callee, [...(callers.get(callee) ?? []), name]);
  const forward = closureFrom(entry, calls);
  const backward = closureFrom(target, (name) => callers.get(name) ?? []);
  const names: ReadonlyArray<string> = Arr.sort(
    Arr.filter([...forward], (name) => backward.has(name)),
    Order.String
  );
  return Arr.flatMap(names, (name) =>
    Arr.map(
      Arr.filter(calls(name), (callee) => backward.has(callee)),
      (callee) => [name, callee] as const
    )
  );
};

const activeAssumptions = ({
  audit,
  theorem,
}: AntiTheaterEvidence): ReadonlyArray<readonly [string, boolean]> => {
  const { receipt, metrics } = audit;
  const extracted = extractAssumptionsFromAuditReport({
    report: { receipt, metrics },
    granularity: "claim",
  });
  if (Result.isFailure(extracted))
    return [[`unparsed:${extracted.failure.message}`, true]];
  const pinned = `${receipt.moduleName}::${theorem}`;
  const named = new Map<string, boolean>();
  for (const e of extracted.success.entries)
    if (e.target === pinned)
      named.set(
        `${e.kind}:${e.name}`,
        e.kind !== "axiom" || !STD_AX.has(e.name)
      );
  for (const claim of receipt.claims)
    if (claim.status !== "proven") named.set(`claim:${claim.name}`, true);
  for (const name of metrics.internalAxiomViolations)
    named.set(`internal:${name}`, true);
  if (audit.parameterLaunderingTheorems.includes(theorem))
    named.set(`laundered:${theorem}`, true);
  return Arr.sortWith([...named], ([name]) => name, Order.String);
};

const replayedIntact = ({ audit, replay }: AntiTheaterEvidence): boolean =>
  Arr.some(replay.modules, (m) => m.moduleName === audit.receipt.moduleName) &&
  replay.rehashed.length === replay.modules.length &&
  Arr.every(replay.modules, (m, i) => replay.rehashed[i]?.sha256 === m.sha256);

const replayDigestOf = (
  evidence: AntiTheaterEvidence
): C.Sha256Digest | null => {
  if (!replayedIntact(evidence)) return null;
  const { audit, replay } = evidence;
  const { receipt } = audit;
  return C.sha256Digest(
    C.canonicalJson([
      "proofseam:kernel-replay/1",
      receipt.toolchain,
      receipt.moduleName,
      receipt.specHash,
      replay.checkerDigest,
      Arr.map(
        Arr.sortWith(replay.modules, (m) => m.moduleName, Order.String),
        (m) => [m.moduleName, m.sha256]
      ),
    ])
  );
};

const premiseOf = ({
  audit,
  theorem,
}: AntiTheaterEvidence): string | undefined => {
  const outcome = Arr.findFirst(audit.vacuity, (v) => v.name === theorem);
  if (outcome._tag === "None") return undefined;
  const { status, witnessTheorem } = outcome.value;
  if (status === "unconditioned") return `premise:unconditioned:${theorem}`;
  return status === "witnessed" && witnessTheorem !== undefined
    ? `premise:witness:${witnessTheorem}`
    : undefined;
};

export const assembleAntiTheaterCandidate = (
  evidence: AntiTheaterEvidence
): AntiTheaterCandidate => {
  const { audit, assay, target, theorem, entry } = evidence;
  const { receipt } = audit;
  const nodes: Array<string> = [];
  const ids = new Map<string, number>();
  const id = (name: string): number => {
    const known = ids.get(name);
    if (known !== undefined) return known;
    ids.set(name, nodes.length);
    return nodes.push(name) - 1;
  };
  const link = ([from, to]: Edge): readonly [number, number] => [
    id(from),
    id(to),
  ];
  const slice = callSlice(evidence);
  const { emission } = assay;
  const live =
    emission !== undefined &&
    emission.entry === entry &&
    emission.outputDigest === emission.artifactDigest;
  const artifact = `artifact:${emission?.artifactDigest ?? "missing"}`;
  const flows: ReadonlyArray<Edge> = [
    ...Arr.map(
      slice,
      ([caller, callee]) => [`output:${callee}`, `output:${caller}`] as const
    ),
    ...(live ? [[`output:${entry}`, artifact] as const] : []),
  ];
  const pin = Arr.findFirst(
    audit.elaboratedTheorems ?? [],
    (t) =>
      t.name === theorem &&
      t.isAuxiliary !== true &&
      t.typeRefs.includes(target)
  );
  const bound = pin._tag === "Some";
  const premise = bound ? premiseOf(evidence) : undefined;
  const premiseIds = premise === undefined ? [] : [id(premise)];
  const claim = Arr.findFirst(receipt.claims, (c) => c.name === theorem);
  const claimed = claim._tag === "Some" ? claim.value.status : "unverified";
  const reports = Arr.filter(assay.reports, (r) => r.target === target);
  const [report] = reports;
  const observed: C.SurfaceStatus =
    C.receiptDischargesAll(receipt) &&
    reports.length === 1 &&
    assayGatePassed(reports)
      ? claimed
      : "inconclusive";
  const assumptions = Arr.map(
    activeAssumptions(evidence),
    ([name, active]) => ({ id: id(`assumption:${name}`), active })
  );
  const replayDigest = replayDigestOf(evidence);
  return {
    nodes,
    receipt: {
      premise: premiseIds,
      witness: premiseIds[0] ?? null,
      kind:
        bound && pin.value.universality === "universal"
          ? "universal"
          : "groundRfl",
      surface: {
        productionEntries: slice.length === 0 ? [] : [id(entry)],
        calls: Arr.map(slice, link),
        verifiedFunction: id(target),
        verifiedOutputField: id(`output:${target}`),
        flows: Arr.map(flows, link),
        liveSinks: live ? [id(artifact)] : [],
      },
      ratio: {
        mutantsKilled: report?.killed ?? 0,
        mutantsTotal:
          report === undefined
            ? 0
            : Math.max(0, report.total - report.stillborn),
        minPct: ANTI_THEATER_KILL_FLOOR_PCT,
      },
      observed,
      claimed,
      ledger: {
        entries: assumptions,
        differentialWitnesses: [],
        humanSignOffs: [],
      },
      source: replayDigest === null ? "static" : "kernel",
      replayDigest,
      baseHash: receipt.specHash,
      headHash:
        assay.moduleName === receipt.moduleName
          ? assay.specHash
          : `foreign:${assay.moduleName}`,
    },
  };
};
