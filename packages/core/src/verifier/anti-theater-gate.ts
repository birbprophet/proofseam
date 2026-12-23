import { existsSync, realpathSync } from "node:fs";
import { dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Order from "effect/Order";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { nodeProbeHost, probeMemGuard, spawnOk } from "../mem.ts";
import {
  auditEvidenceDigest,
  type GateEvidenceScope,
  isSealedGateEvidence,
  isSealedKernelReplay,
  sealGateEvidence,
  verifyGateEvidence,
  verifyKernelReplayProvenance,
} from "./kernel-replay.ts";
import { prepareLeanEnv, scanClosure } from "./lean-audit.ts";
import {
  buildSandboxInvocation,
  execRaw,
  pickEnv,
  resolveBins,
  resolveSb,
  wrapErr,
} from "./sandbox.ts";
import { scanStatementSource } from "./statement-inspect.ts";
import {
  canon,
  CONST_RE,
  DEFAULT_MEMORY_MAX_MIB,
  KernelReplayProvenance,
  leanJ,
  type Lean4VerifierConfig,
  type LeanAuditReport,
  STD_AX,
  toErr,
  VerifierError,
  type VerifyRequest,
} from "./types.ts";
import {
  isForbiddenKernelAxiom,
  VerdictAssumptionKind,
  VerdictAxiomApproval,
  VerdictToken,
} from "./verdict-axioms.ts";

const MutationOutcome = S.Literals(["killed", "survived", "timeout", "error"]);
const MutationClass = S.Literals([
  "negateConclusion",
  "dropHypothesis",
  "flipComparison",
  "swapConstant",
]);
const MutationSpec = S.Struct({
  target: C.WellFormedString,
  kind: MutationClass,
  sourceHash: C.Sha256Digest,
  mutantHash: C.Sha256Digest,
});
type MutationSpec = typeof MutationSpec.Type;
const MutationResult = S.Struct({
  spec: MutationSpec,
  outcome: MutationOutcome,
});
type MutationResult = typeof MutationResult.Type;
const VacuityVerdict = S.Literals(["sound", "vacuous", "inconclusive"]);
type VacuityVerdict = typeof VacuityVerdict.Type;
const MutationLedger = S.Struct({
  required: S.Array(MutationSpec),
  results: S.Array(MutationResult),
});
type MutationLedger = typeof MutationLedger.Type;

export const DifferentialAssumptionWitness = S.Struct({
  target: VerdictToken,
  kind: VerdictAssumptionKind,
  name: VerdictToken,
  witnessDigest: C.Sha256Digest,
}).check(
  S.makeFilter((w) => {
    if (Str.includes("*")(w.target) || Str.includes("*")(w.name))
      return "wildcard differential witness is forbidden";
    if (w.kind === "axiom" && isForbiddenKernelAxiom(w.name))
      return "forbidden kernel axiom cannot have differential witness";
    return undefined;
  })
);
export type DifferentialAssumptionWitness =
  typeof DifferentialAssumptionWitness.Type;

export const AssayReport = S.Struct({
  target: C.WellFormedString,
  verdict: VacuityVerdict,
  total: S.Int,
  killed: S.Int,
  holes: S.Int,
  untested: S.Int,
  equivalent: S.Int,
  timedOut: S.Int,
  stillborn: S.Int,
  holeMessages: S.Array(S.String),
  warnings: S.Array(S.String),
});
export type AssayReport = typeof AssayReport.Type;

export const ModuleAssayReport = S.Struct({
  moduleName: C.WellFormedString,
  specHash: C.Sha256Digest,
  reports: S.Array(AssayReport),
});
export type ModuleAssayReport = typeof ModuleAssayReport.Type;

export const VacuityGateSummary = S.Struct({
  target: C.WellFormedString,
  verdict: VacuityVerdict,
  digest: C.Sha256Digest,
  mutantsTotal: S.Int,
  mutantsKilled: S.Int,
});
export type VacuityGateSummary = typeof VacuityGateSummary.Type;

export const AntiTheaterGateReport = S.Struct({
  moduleName: C.WellFormedString,
  specHash: C.Sha256Digest,
  receipt: C.AntiTheaterReceipt,
  verdict: C.AntiTheaterVerdict,
  assayReports: S.Array(AssayReport),
  vacuityGates: S.Array(VacuityGateSummary),
});
export type AntiTheaterGateReport = typeof AntiTheaterGateReport.Type;

export const DEFAULT_MIN_MUTANT_KILL_PCT = 100;

export interface VacuityGateOutcome {
  readonly moduleName: string;
  readonly target: string;
  readonly sourceHash: C.Sha256Digest;
  readonly required: ReadonlyArray<MutationSpec>;
  readonly results: ReadonlyArray<MutationResult>;
  readonly verdict: VacuityVerdict;
  readonly digest: C.Sha256Digest;
}

export interface SynthesizeAntiTheaterInput {
  readonly audit: LeanAuditReport;
  readonly baseSpecHash: C.Sha256Digest;
  readonly headSpecHash: C.Sha256Digest;
  readonly assaySpecHash?: C.Sha256Digest | undefined;
  readonly kernelReplay?: KernelReplayProvenance | undefined;
  readonly replayAuthKey?: string | Uint8Array | undefined;
  readonly productionEntryDefs?: ReadonlyArray<string> | undefined;
  readonly liveSinkDefs?: ReadonlyArray<string> | undefined;
  readonly vacuityGates?: ReadonlyArray<VacuityGateOutcome> | undefined;
  readonly assayReports?: ReadonlyArray<AssayReport> | undefined;
  readonly gateEvidenceHmac?: C.HmacSha256Tag | undefined;
  readonly differentialWitnessHmac?: C.HmacSha256Tag | undefined;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly minMutantKillPct?: number | undefined;
  readonly nonVacuityMode?: C.NonVacuityMode | undefined;
  readonly approvedAssumptions?:
    | ReadonlyArray<VerdictAxiomApproval>
    | undefined;
  readonly differentialWitnessAssumptions?:
    | ReadonlyArray<DifferentialAssumptionWitness>
    | undefined;
}

const STRICT_OPTS = { onExcessProperty: "error" } as const;
const decodeApproval = S.decodeUnknownResult(VerdictAxiomApproval, STRICT_OPTS);
const decodeDiffWitness = S.decodeUnknownResult(
  DifferentialAssumptionWitness,
  STRICT_OPTS
);
const decodeKernelReplay = S.decodeUnknownResult(
  KernelReplayProvenance,
  STRICT_OPTS
);
const decodeVerificationReceipt = S.decodeUnknownResult(
  C.VerificationReceipt,
  STRICT_OPTS
);

const mutationKey = S.encodeSync(S.fromJsonString(MutationSpec));
const ASSAY_SUMMARY_RE =
  /^(\d+)\s+mutants?:\s+(\d+)\s+killed,\s+(\d+)\s+holes?,\s+(\d+)\s+untested,\s+(\d+)\s+equivalent,\s+(\d+)\s+timed\s+out,\s+(\d+)\s+stillborn$/u;
const ASSAY_HOLE_RE = /error:\s+hole:\s+(.+)$/u;
const ASSAY_WARN_RE = /\bwarning:\s*(.*)$/iu;
const ASSAY_OTHER_ERR_RE = /\berror:\s+(?!hole:)(.+)$/iu;
const COMPILE_ELAB_FLAGS = [
  "-DautoImplicit=false",
  "-DwarningAsError=true",
] as const;

const STRICT_QUORUM_SUFFIX =
  "(?:; quorum=proven\\([^)]+\\); families=[^;]+; export=sha256:[0-9a-f]{64}; compare=(?:none|matched\\([^)]+\\)); tcbLoc=\\d+/\\d+; checkerNominalLoc=[^;]+(?:; preFilter=[^;]+)?)?";
const STRICT_KERNEL_FREE_RE = new RegExp(
  `^lean4 kernel: axiom-free proof(?:; non-vacuity=(?:unconditioned|witnessed|unwitnessed|vacuous))?; mem=(?:systemd|watchdog); sandbox=(?:bwrap|sandbox-exec)${STRICT_QUORUM_SUFFIX}$`,
  "u"
);
const STRICT_KERNEL_AXIOM_RE = new RegExp(
  `^lean4 kernel proof; axioms: ([^;]+)(?:; non-vacuity=(?:unconditioned|witnessed|unwitnessed|vacuous))?; mem=(?:systemd|watchdog); sandbox=(?:bwrap|sandbox-exec)${STRICT_QUORUM_SUFFIX}$`,
  "u"
);

const DEFAULT_LEAN_DIR = fileURLToPath(
  new URL("../../../../lean", import.meta.url)
);
const ASSAY_LIB_REL = join(
  ".lake",
  "packages",
  "assay",
  ".lake",
  "build",
  "lib",
  "lean"
);
const PLAUSIBLE_LIB_REL = join(
  ".lake",
  "packages",
  "plausible",
  ".lake",
  "build",
  "lib",
  "lean"
);

const digestToNat = (digest: C.Sha256Digest): number =>
  Number.parseInt(Str.slice(7, 15)(digest), 16);

const computeLedgerDigest = ({ required, results }: MutationLedger) =>
  C.sha256Digest(
    C.canonicalJson([
      "vacuity-gate/1",
      Arr.sort(
        Arr.map(required, (m) => mutationKey(m)),
        Str.Order
      ),
      Arr.sort(
        Arr.map(results, ({ spec, outcome }) => mutationKey(spec) + outcome),
        Str.Order
      ),
    ])
  );

interface VacuityBindContext {
  readonly moduleName: string;
  readonly expectedSourceHash: C.Sha256Digest | undefined;
  readonly auditedTheorems: ReadonlySet<string>;
}

const verifyVacuityLedger = (
  gate: VacuityGateOutcome,
  ctx: VacuityBindContext,
  authentic: boolean
): {
  readonly verdict: VacuityVerdict;
  readonly total: number;
  readonly killed: number;
} => {
  const failTotal = Math.max(gate.required.length, 1);
  const ledger: MutationLedger = {
    required: gate.required,
    results: gate.results,
  };
  if (!S.is(MutationLedger)(ledger))
    return { verdict: "inconclusive", total: failTotal, killed: 0 };
  if (
    !authentic ||
    ctx.expectedSourceHash === undefined ||
    !S.is(C.Sha256Digest)(ctx.expectedSourceHash) ||
    gate.moduleName !== ctx.moduleName ||
    !ctx.auditedTheorems.has(gate.target) ||
    gate.sourceHash !== ctx.expectedSourceHash ||
    gate.required.length === 0
  )
    return { verdict: "inconclusive", total: failTotal, killed: 0 };
  const expectedDigest = computeLedgerDigest(ledger);
  if (gate.digest !== expectedDigest)
    return { verdict: "inconclusive", total: failTotal, killed: 0 };
  const requiredKeys = new Set<string>();
  for (const m of gate.required) {
    if (m.target !== gate.target || m.sourceHash !== ctx.expectedSourceHash)
      return { verdict: "inconclusive", total: failTotal, killed: 0 };
    const k = mutationKey(m);
    if (requiredKeys.has(k))
      return { verdict: "inconclusive", total: failTotal, killed: 0 };
    requiredKeys.add(k);
  }
  const seenResultKeys = new Set<string>();
  const killedKeys = new Set<string>();
  for (const r of gate.results) {
    const k = mutationKey(r.spec);
    if (!requiredKeys.has(k) || seenResultKeys.has(k))
      return { verdict: "inconclusive", total: failTotal, killed: 0 };
    seenResultKeys.add(k);
    if (r.outcome === "killed") killedKeys.add(k);
  }
  const hasSurvived = Arr.some(gate.results, (r) => r.outcome === "survived");
  const hasNonNeg = Arr.some(
    gate.required,
    (m) => m.kind !== "negateConclusion"
  );
  const allKilledOutcome = Arr.every(
    gate.results,
    (r) => r.outcome === "killed"
  );
  const allReqKilled = Arr.every(gate.required, (m) =>
    killedKeys.has(mutationKey(m))
  );
  let computed: VacuityVerdict = "inconclusive";
  if (hasSurvived) computed = "vacuous";
  else if (hasNonNeg && allKilledOutcome && allReqKilled) computed = "sound";
  let effective: VacuityVerdict = "inconclusive";
  if (computed === "vacuous") effective = "vacuous";
  else if (computed === "sound" && gate.verdict === "sound")
    effective = "sound";
  return {
    verdict: effective,
    total: gate.required.length,
    killed: effective === "inconclusive" ? 0 : killedKeys.size,
  };
};

const inconclusiveAssay = (
  target: string,
  holeMessages: ReadonlyArray<string> = [],
  warnings: ReadonlyArray<string> = []
): AssayReport => ({
  target,
  verdict: holeMessages.length > 0 ? "vacuous" : "inconclusive",
  total: 0,
  killed: 0,
  holes: holeMessages.length,
  untested: 0,
  equivalent: 0,
  timedOut: 0,
  stillborn: 0,
  holeMessages,
  warnings,
});

const collectMatches = (
  lines: ReadonlyArray<string>,
  re: RegExp
): ReadonlyArray<string> =>
  Arr.flatMap(lines, (line) => {
    const match = re.exec(line);
    if (match === null) return [];
    const captured = Str.trim(match[1] ?? "");
    return [captured === "" ? line : captured];
  });

export const parseAssayOutput = ({
  target,
  output,
}: {
  readonly target: string;
  readonly output: string;
}): AssayReport => {
  const lines = Arr.map(Str.split(output, "\n"), (line) => Str.trim(line));
  const holeMessages = collectMatches(lines, ASSAY_HOLE_RE);
  const warnings = [
    ...collectMatches(lines, ASSAY_WARN_RE),
    ...collectMatches(lines, ASSAY_OTHER_ERR_RE),
  ];
  const summaries = Arr.flatMap(lines, (line) => {
    const match = ASSAY_SUMMARY_RE.exec(line);
    return match === null ? [] : [match];
  });
  const [summary] = summaries;
  if (summary === undefined || summaries.length !== 1)
    return inconclusiveAssay(target, holeMessages, warnings);
  const total = Number(summary[1]);
  const killed = Number(summary[2]);
  const holes = Number(summary[3]);
  const untested = Number(summary[4]);
  const equivalent = Number(summary[5]);
  const timedOut = Number(summary[6]);
  const stillborn = Number(summary[7]);
  const sum = killed + holes + untested + equivalent + timedOut + stillborn;
  if (!Number.isSafeInteger(total) || total <= 0 || sum !== total)
    return inconclusiveAssay(target, holeMessages, warnings);
  let verdict: VacuityVerdict = "sound";
  if (holes > 0 || holeMessages.length > 0) verdict = "vacuous";
  else if (untested > 0 || timedOut > 0 || killed === 0 || warnings.length > 0)
    verdict = "inconclusive";
  return {
    target,
    verdict,
    total,
    killed,
    holes,
    untested,
    equivalent,
    timedOut,
    stillborn,
    holeMessages,
    warnings,
  };
};

const evaluateAssayReport = (r: AssayReport, authentic: boolean) => {
  const nonNeg =
    Number.isSafeInteger(r.total) &&
    Number.isSafeInteger(r.killed) &&
    Number.isSafeInteger(r.holes) &&
    Number.isSafeInteger(r.untested) &&
    Number.isSafeInteger(r.equivalent) &&
    Number.isSafeInteger(r.timedOut) &&
    Number.isSafeInteger(r.stillborn) &&
    r.total > 0 &&
    r.killed >= 0 &&
    r.holes >= 0 &&
    r.untested >= 0 &&
    r.equivalent >= 0 &&
    r.timedOut >= 0 &&
    r.stillborn >= 0;
  const sum =
    r.killed + r.holes + r.untested + r.equivalent + r.timedOut + r.stillborn;
  const validCounts = nonNeg && sum === r.total;
  const tainted = r.warnings.length > 0 || !authentic;
  const sound =
    validCounts &&
    r.verdict === "sound" &&
    r.holes === 0 &&
    r.holeMessages.length === 0 &&
    r.untested === 0 &&
    r.timedOut === 0 &&
    r.killed > 0 &&
    !tainted;
  const testable = validCounts
    ? r.killed + r.holes + r.untested + r.timedOut
    : 1;
  return {
    target: r.target,
    sound,
    testable: tainted ? Math.max(testable, 1) : testable,
    killed: validCounts && !tainted ? r.killed : 0,
  };
};

export const assayGatePassed = (reports: ReadonlyArray<AssayReport>): boolean =>
  reports.length > 0 &&
  Arr.every(reports, (r) => evaluateAssayReport(r, true).sound);

export const selectModuleEmitterTargets = ({
  audit,
  moduleName,
}: {
  readonly audit: LeanAuditReport;
  readonly moduleName: string;
}): ReadonlyArray<string> => {
  const defs = audit.elaboratedDefs;
  if (defs === undefined) return [];
  return Arr.sort(
    Arr.map(
      Arr.filter(
        defs,
        (d) =>
          d.moduleName === moduleName &&
          (d.kind === "def" || !d.isType) &&
          d.isPublic &&
          !d.isAuxiliary &&
          !d.isDerived &&
          !d.isProp
      ),
      (d) => d.name
    ),
    Order.String
  );
};

const parseStrictKernelEvidence = (
  evidence: string
):
  | { readonly ok: true; readonly axioms: ReadonlyArray<string> }
  | { readonly ok: false } => {
  if (STRICT_KERNEL_FREE_RE.test(evidence)) return { ok: true, axioms: [] };
  const axMatch = STRICT_KERNEL_AXIOM_RE.exec(evidence);
  if (axMatch?.[1] === undefined) return { ok: false };
  const axioms = Arr.map(Str.split(",")(axMatch[1]), (s) => Str.trim(s));
  if (axioms.length === 0 || Arr.some(axioms, (a) => a === ""))
    return { ok: false };
  return { ok: true, axioms };
};

const parseEvidenceAxioms = (evidence: string): ReadonlyArray<string> => {
  const strict = parseStrictKernelEvidence(evidence);
  if (strict.ok) return strict.axioms;
  const m = /axioms:\s*([^;]+)/u.exec(evidence);
  if (m?.[1] === undefined) return [];
  return Arr.filter(
    Arr.map(Str.split(",")(m[1]), (s) => Str.trim(s)),
    (s) => s !== ""
  );
};

const deriveClaimedStatus = (
  receipt: C.VerificationReceipt
): C.SurfaceStatus => {
  if (receipt.mode !== "strict") return "inconclusive";
  if (receipt.theoremCount === 0 || receipt.claims.length === 0)
    return "unverified";
  if (Arr.some(receipt.claims, (c) => c.status === "inconclusive"))
    return "inconclusive";
  if (Arr.some(receipt.claims, (c) => c.status === "unverified"))
    return "unverified";
  if (Arr.some(receipt.claims, (c) => c.status === "assumed")) return "assumed";
  return C.receiptDischargesAll(receipt) ? "proven" : "inconclusive";
};

const normalizeMinPct = (value: number | undefined): number =>
  value !== undefined &&
  Number.isSafeInteger(value) &&
  value >= 1 &&
  value <= 100
    ? value
    : DEFAULT_MIN_MUTANT_KILL_PCT;

const reachesAny = (
  edges: ReadonlyArray<readonly [number, number]>,
  from: number,
  targets: ReadonlySet<number>
): boolean => {
  if (targets.has(from)) return true;
  const seen = new Set<number>([from]);
  const queue: Array<number> = [from];
  for (let i = 0; i < queue.length; i += 1) {
    const cur = queue[i];
    if (cur === undefined) continue;
    for (const [a, b] of edges) {
      if (a === cur && !seen.has(b)) {
        if (targets.has(b)) return true;
        seen.add(b);
        queue.push(b);
      }
    }
  }
  return false;
};

const reachesFromAny = (
  edges: ReadonlyArray<readonly [number, number]>,
  entries: ReadonlyArray<number>,
  target: number
): boolean => {
  const goal = new Set<number>([target]);
  return Arr.some(entries, (entry) => reachesAny(edges, entry, goal));
};

const gateScope = (audit: LeanAuditReport): GateEvidenceScope => ({
  moduleName: audit.receipt.moduleName,
  specHash: audit.receipt.specHash,
});

const gateEvidenceAuthenticator = (input: SynthesizeAntiTheaterInput) => {
  const scope = gateScope(input.audit);
  const signed = verifyGateEvidence({
    scope,
    evidence: [...(input.assayReports ?? []), ...(input.vacuityGates ?? [])],
    hmacSha256: input.gateEvidenceHmac,
    secret: input.replayAuthKey,
  });
  return (evidence: AssayReport | VacuityGateOutcome): boolean =>
    signed || isSealedGateEvidence({ scope, evidence });
};

const authenticateKernelReplay = ({
  audit,
  provenance,
  replayAuthKey,
}: {
  readonly audit: LeanAuditReport;
  readonly provenance: KernelReplayProvenance | undefined;
  readonly replayAuthKey: string | Uint8Array | undefined;
}): C.Sha256Digest | null => {
  const { receipt } = audit;
  if (provenance === undefined) return null;
  const decodedReceipt = decodeVerificationReceipt(receipt);
  if (Result.isFailure(decodedReceipt)) return null;
  if (
    receipt.mode !== "strict" ||
    receipt.theoremCount < 1 ||
    receipt.claims.length === 0 ||
    !C.withinAuditBudget(receipt) ||
    !Arr.every(receipt.claims, (c) => parseStrictKernelEvidence(c.evidence).ok)
  )
    return null;
  const decodedProv = decodeKernelReplay(provenance);
  if (Result.isFailure(decodedProv)) return null;
  const p = decodedProv.success;
  const actualReceiptDigest = C.receiptDigest(receipt);
  if (
    p.backend !== receipt.backend ||
    p.moduleName !== receipt.moduleName ||
    p.specHash !== receipt.specHash ||
    p.toolchain !== receipt.toolchain ||
    p.receiptDigest !== actualReceiptDigest ||
    p.evidenceDigest !== auditEvidenceDigest(audit) ||
    p.replayDigest === actualReceiptDigest
  )
    return null;
  const sealedOk = isSealedKernelReplay(provenance);
  const hmacOk =
    replayAuthKey !== undefined &&
    Result.isSuccess(
      verifyKernelReplayProvenance({ provenance, secret: replayAuthKey })
    );
  if (!sealedOk && !hmacOk) return null;
  return p.replayDigest;
};

export const synthesizeAntiTheaterReceipt = (
  input: SynthesizeAntiTheaterInput
): C.AntiTheaterReceipt => {
  const { audit } = input;
  const receipt = audit.receipt;
  const vacMode: C.NonVacuityMode = input.nonVacuityMode ?? "refute-vacuous";
  const minPct = normalizeMinPct(input.minMutantKillPct);

  const auditedTheorems = new Set(Arr.map(audit.vacuity, (v) => v.name));
  const vacBindCtx: VacuityBindContext = {
    moduleName: receipt.moduleName,
    expectedSourceHash: audit.moduleSourceHash,
    auditedTheorems,
  };
  const isAuthentic = gateEvidenceAuthenticator(input);
  const checkedVac = Arr.map(input.vacuityGates ?? [], (g) => ({
    target: g.target,
    digest: g.digest,
    ...verifyVacuityLedger(g, vacBindCtx, isAuthentic(g)),
  }));
  const checkedAssay = Arr.map(input.assayReports ?? [], (r) =>
    evaluateAssayReport(r, isAuthentic(r))
  );
  const assayByTarget = new Map(
    Arr.map(checkedAssay, (r) => [r.target, r] as const)
  );
  const defByName = new Map(
    Arr.map(audit.compiledDefs, (d) => [d.name, d] as const)
  );
  const elabDefs = audit.elaboratedDefs ?? [];
  const elabTheorems = audit.elaboratedTheorems ?? [];
  const elabDefByName = new Map(Arr.map(elabDefs, (d) => [d.name, d] as const));
  const elabThmByName = new Map(
    Arr.map(elabTheorems, (t) => [t.name, t] as const)
  );

  const provenClaims = Arr.filter(receipt.claims, (c) => c.status === "proven");
  const provenSet = new Set(Arr.map(provenClaims, (c) => c.name));
  const vacByName = new Map(
    Arr.map(audit.vacuity, (v) => [v.name, v] as const)
  );

  const explicitAssayTargets =
    input.assayTargets !== undefined && input.assayTargets.length > 0
      ? Arr.dedupe(input.assayTargets)
      : Arr.map(checkedAssay, (r) => r.target);
  const missingAssayTarget = Arr.some(
    explicitAssayTargets,
    (t) => !assayByTarget.has(t)
  );

  const userElabTheorems = Arr.filter(
    elabTheorems,
    (thm) => thm.isAuxiliary !== true
  );
  const userElabThmSet = new Set(Arr.map(userElabTheorems, (t) => t.name));

  const scopedTheorems: ReadonlyArray<string> =
    explicitAssayTargets.length > 0
      ? Arr.dedupe(
          Arr.sort(
            Arr.filter(
              Arr.flatMap(explicitAssayTargets, (t) => [
                ...(defByName.get(t)?.referencedByTheorems ?? []),
                ...Arr.map(
                  Arr.filter(
                    userElabTheorems,
                    (thm) =>
                      Arr.contains(thm.typeRefs, t) ||
                      Arr.contains(thm.valueRefs, t)
                  ),
                  (thm) => thm.name
                ),
              ]),
              (name) => userElabThmSet.has(name)
            ),
            Order.String
          )
        )
      : Arr.sort(
          Arr.filter(
            Arr.map(audit.vacuity, (v) => v.name),
            (name) => userElabThmSet.has(name)
          ),
          Order.String
        );

  const kind: "universal" | "groundRfl" =
    scopedTheorems.length > 0 &&
    Arr.every(
      scopedTheorems,
      (name) => elabThmByName.get(name)?.universality === "universal"
    )
      ? "universal"
      : "groundRfl";

  const soundVacByTarget = new Map<string, C.Sha256Digest>();
  for (const g of checkedVac) {
    if (g.verdict === "sound") soundVacByTarget.set(g.target, g.digest);
  }
  const theoremWitnessBinding = (name: string): string | undefined => {
    if (Arr.contains(audit.vacuousTheorems, name)) return undefined;
    const outcome = vacByName.get(name);
    if (outcome === undefined) return undefined;
    if (C.nonVacuityFailure(outcome, vacMode) !== undefined) return undefined;
    if (outcome.status === "unconditioned")
      return outcome.hypothesisCount === 0
        ? `unconditioned:${name}`
        : undefined;
    if (outcome.status === "witnessed")
      return outcome.witnessTheorem !== undefined &&
        provenSet.has(outcome.witnessTheorem)
        ? `witnessed:${name}:${outcome.witnessTheorem}`
        : undefined;
    if (outcome.status === "unwitnessed") {
      const vacDigest = soundVacByTarget.get(name);
      return vacDigest === undefined
        ? undefined
        : `vacuity-gate:${name}:${vacDigest}`;
    }
    return undefined;
  };
  const allGatesSound =
    audit.vacuousTheorems.length === 0 &&
    !missingAssayTarget &&
    Arr.every(checkedVac, (g) => g.verdict === "sound") &&
    Arr.every(checkedAssay, (r) => r.sound);
  const theoremBindings = Arr.map(
    scopedTheorems,
    (name) => [name, theoremWitnessBinding(name)] as const
  );
  const allWitnessed =
    scopedTheorems.length > 0 &&
    Arr.every(theoremBindings, ([, binding]) => binding !== undefined);
  const premiseIds: ReadonlyArray<number> =
    scopedTheorems.length === 0
      ? []
      : [
          digestToNat(
            C.sha256Digest(
              C.canonicalJson([
                "proofseam:anti-theater-nonvacuity/1",
                receipt.moduleName,
                receipt.specHash,
                ...Arr.map(theoremBindings, ([name, binding]) => [
                  name,
                  binding ?? `missing:${name}`,
                ]),
              ])
            )
          ),
        ];
  const witness: number | null =
    allWitnessed && allGatesSound ? (premiseIds[0] ?? null) : null;

  const targetDefs: ReadonlyArray<string> =
    explicitAssayTargets.length > 0
      ? explicitAssayTargets
      : selectModuleEmitterTargets({ audit, moduleName: receipt.moduleName });

  const allNodeNames = Arr.dedupe(
    Arr.sort(
      [
        ...Arr.map(elabDefs, (d) => d.name),
        ...Arr.map(elabTheorems, (t) => t.name),
      ],
      Order.String
    )
  );
  const nodeId = new Map(
    Arr.map(allNodeNames, (name, idx) => [name, idx] as const)
  );
  const calls: Array<readonly [number, number]> = [];
  for (const d of elabDefs) {
    const from = nodeId.get(d.name);
    if (from === undefined) continue;
    for (const callee of d.calls) {
      const to = nodeId.get(callee);
      if (to !== undefined && to !== from) calls.push([from, to]);
    }
  }
  const flows: Array<readonly [number, number]> = Arr.map(
    calls,
    ([caller, callee]) => [callee, caller] as const
  );

  const comparedDefNames = new Set<string>();
  for (const thm of userElabTheorems) {
    if (!provenSet.has(thm.name)) continue;
    for (const ref of thm.typeRefs) comparedDefNames.add(ref);
  }
  const hasUnsoundAssay =
    missingAssayTarget || Arr.some(checkedAssay, (r) => !r.sound);
  const isVerifiedPublicRootDef = (name: string): boolean => {
    const elab = elabDefByName.get(name);
    if (
      elab === undefined ||
      elab.moduleName !== receipt.moduleName ||
      !elab.isPublic ||
      elab.isAuxiliary ||
      elab.isProp
    )
      return false;
    const compiled = defByName.get(name);
    if (compiled === undefined || compiled.copyStatus.status === "left-out")
      return false;
    return Arr.every(
      compiled.duplicateCopies,
      (dup) => defByName.get(dup)?.copyStatus.status !== "left-out"
    );
  };

  const entryDefNames: ReadonlyArray<string> =
    input.productionEntryDefs !== undefined
      ? Arr.filter(Arr.dedupe(input.productionEntryDefs), (name) =>
          isVerifiedPublicRootDef(name)
        )
      : Arr.map(
          Arr.filter(elabDefs, (d) => isVerifiedPublicRootDef(d.name)),
          (d) => d.name
        );
  const productionEntries: ReadonlyArray<number> =
    targetDefs.length === 0
      ? []
      : Arr.flatMap(entryDefNames, (name) => {
          const id = nodeId.get(name);
          return id === undefined ? [] : [id];
        });

  const sinkCandidateNames: ReadonlyArray<string> =
    input.liveSinkDefs !== undefined
      ? Arr.filter(Arr.dedupe(input.liveSinkDefs), (name) =>
          isVerifiedPublicRootDef(name)
        )
      : Arr.map(
          Arr.filter(elabDefs, (d) => isVerifiedPublicRootDef(d.name)),
          (d) => d.name
        );
  const liveSinks: ReadonlyArray<number> =
    targetDefs.length === 0 || hasUnsoundAssay
      ? []
      : Arr.flatMap(sinkCandidateNames, (name) => {
          const id = nodeId.get(name);
          if (id === undefined) return [];
          const sinkReachesCompared =
            comparedDefNames.has(name) ||
            Arr.some(targetDefs, (t) => {
              const tid = nodeId.get(t);
              return (
                tid !== undefined &&
                comparedDefNames.has(t) &&
                reachesAny(flows, tid, new Set([id]))
              );
            });
          return sinkReachesCompared ? [id] : [];
        });
  const liveSinkSet = new Set(liveSinks);

  const unreachableId = allNodeNames.length;
  let verifiedFunction = unreachableId;
  let verifiedOutputField = unreachableId;
  if (targetDefs.length > 0) {
    const failedEntry = Arr.findFirst(targetDefs, (t) => {
      const tid = nodeId.get(t);
      const compiled = defByName.get(t);
      return (
        tid === undefined ||
        compiled === undefined ||
        compiled.copyStatus.status === "left-out" ||
        !reachesFromAny(calls, productionEntries, tid)
      );
    });
    if (failedEntry._tag === "Some") {
      verifiedFunction = nodeId.get(failedEntry.value) ?? unreachableId;
    } else {
      verifiedFunction = nodeId.get(targetDefs[0] ?? "") ?? unreachableId;
    }

    const failedSink = Arr.findFirst(targetDefs, (t) => {
      const tid = nodeId.get(t);
      const compiled = defByName.get(t);
      const assayRes = assayByTarget.get(t);
      return (
        tid === undefined ||
        compiled === undefined ||
        compiled.copyStatus.status === "left-out" ||
        (assayRes !== undefined && !assayRes.sound) ||
        !reachesAny(flows, tid, liveSinkSet)
      );
    });
    if (failedSink._tag === "Some") {
      verifiedOutputField = nodeId.get(failedSink.value) ?? unreachableId;
    } else {
      verifiedOutputField = nodeId.get(targetDefs[0] ?? "") ?? unreachableId;
    }
  }

  let mutantsTotal = 0;
  let mutantsKilled = 0;
  for (const g of checkedVac) {
    mutantsTotal += g.total;
    mutantsKilled += g.killed;
  }
  for (const r of checkedAssay) {
    mutantsTotal += r.testable;
    mutantsKilled += r.killed;
  }
  for (const t of explicitAssayTargets) {
    if (!assayByTarget.has(t)) mutantsTotal += 1;
  }

  const claimed = deriveClaimedStatus(receipt);
  const hasObservedFailure =
    audit.vacuousTheorems.length > 0 ||
    audit.parameterLaunderingTheorems.length > 0 ||
    audit.metrics.internalAxiomViolations.length > 0 ||
    !C.withinAuditBudget(receipt) ||
    missingAssayTarget ||
    Arr.some(checkedVac, (g) => g.verdict !== "sound") ||
    Arr.some(checkedAssay, (r) => !r.sound);
  const observed: C.SurfaceStatus = hasObservedFailure
    ? "inconclusive"
    : claimed;

  const validApprovals: Array<VerdictAxiomApproval> = [];
  for (const rawApproval of input.approvedAssumptions ?? []) {
    const decoded = decodeApproval(rawApproval);
    if (Result.isSuccess(decoded)) validApprovals.push(decoded.success);
  }
  const validDiffWitnesses: Array<DifferentialAssumptionWitness> = [];
  const witnessesSigned = verifyGateEvidence({
    scope: gateScope(audit),
    evidence: input.differentialWitnessAssumptions ?? [],
    hmacSha256: input.differentialWitnessHmac,
    secret: input.replayAuthKey,
  });
  for (const rawWitness of witnessesSigned
    ? (input.differentialWitnessAssumptions ?? [])
    : []) {
    const decoded = decodeDiffWitness(rawWitness);
    if (Result.isSuccess(decoded)) validDiffWitnesses.push(decoded.success);
  }

  interface LedgerItem {
    readonly key: string;
    readonly target: string;
    readonly kind: VerdictAssumptionKind;
    readonly name: string;
    readonly active: boolean;
    readonly linkable: boolean;
  }
  const items = new Map<string, LedgerItem>();
  const putItem = (item: LedgerItem) => {
    const prev = items.get(item.key);
    if (prev === undefined) {
      items.set(item.key, item);
      return;
    }
    items.set(item.key, {
      ...prev,
      active: prev.active || item.active,
      linkable: prev.linkable && item.linkable,
    });
  };
  const declaredAtomicNames = new Set<string>();
  for (const claim of receipt.claims) {
    for (const ax of parseEvidenceAxioms(claim.evidence)) {
      const isStd = STD_AX.has(ax);
      const forbidden = isForbiddenKernelAxiom(ax);
      putItem({
        key: `axiom:${claim.name}:${ax}`,
        target: claim.name,
        kind: "axiom",
        name: ax,
        active: !isStd,
        linkable: !isStd && !forbidden,
      });
    }
    if (claim.status === "assumed") {
      declaredAtomicNames.add(claim.name);
      const forbidden = isForbiddenKernelAxiom(claim.name);
      putItem({
        key: `assumed:${claim.name}`,
        target: claim.name,
        kind: "axiom",
        name: claim.name,
        active: true,
        linkable: !forbidden,
      });
    }
  }
  for (const viol of audit.metrics.internalAxiomViolations) {
    declaredAtomicNames.add(viol);
    putItem({
      key: `internal:${viol}`,
      target: receipt.moduleName,
      kind: "axiom",
      name: viol,
      active: true,
      linkable: false,
    });
  }
  for (const laundered of audit.parameterLaunderingTheorems) {
    putItem({
      key: `laundered:${laundered}`,
      target: laundered,
      kind: "axiom",
      name: laundered,
      active: true,
      linkable: false,
    });
  }
  const accountedAtomic =
    declaredAtomicNames.size + audit.parameterLaunderingTheorems.length;
  const unmatchedAtomic = Math.max(
    0,
    audit.metrics.atomicAssumptionCount - accountedAtomic
  );
  for (let k = 1; k <= unmatchedAtomic; k += 1) {
    putItem({
      key: `atomic:${receipt.moduleName}:${String(k)}`,
      target: receipt.moduleName,
      kind: "axiom",
      name: `unmatched-atomic-assumption#${String(k)}`,
      active: true,
      linkable: false,
    });
  }
  const sortedItems = Arr.sortWith(
    [...items.values()],
    (it) => it.key,
    Order.String
  );
  const ledgerEntries: Array<{
    readonly id: number;
    readonly active: boolean;
  }> = [];
  const differentialWitnesses: Array<number> = [];
  const humanSignOffs: Array<number> = [];
  for (const [idx, item] of sortedItems.entries()) {
    const id = idx + 1;
    ledgerEntries.push({ id, active: item.active });
    if (item.active && item.linkable) {
      const witnessed = Arr.some(
        validDiffWitnesses,
        (w) =>
          w.kind === item.kind &&
          (w.target === item.target || w.target === receipt.moduleName) &&
          w.name === item.name
      );
      if (witnessed) differentialWitnesses.push(id);
      const signed = Arr.some(
        validApprovals,
        (a) =>
          a.kind === item.kind &&
          (a.target === item.target || a.target === receipt.moduleName) &&
          a.name === item.name
      );
      if (signed) humanSignOffs.push(id);
    }
  }

  const provenance = input.kernelReplay ?? audit.kernelReplay;
  const authenticatedReplayDigest = authenticateKernelReplay({
    audit,
    provenance,
    replayAuthKey: input.replayAuthKey,
  });
  const source: "kernel" | "static" =
    authenticatedReplayDigest !== null ? "kernel" : "static";
  const replayDigest = authenticatedReplayDigest;

  const baseValid = S.is(C.Sha256Digest)(input.baseSpecHash);
  const headValid = S.is(C.Sha256Digest)(input.headSpecHash);
  const receiptHashValid = S.is(C.Sha256Digest)(receipt.specHash);
  const assayHashMatches =
    (input.assaySpecHash === undefined && checkedAssay.length === 0) ||
    (S.is(C.Sha256Digest)(input.assaySpecHash) &&
      input.assaySpecHash === input.headSpecHash);
  const replayHashMatches =
    provenance === undefined || provenance.specHash === input.headSpecHash;

  const baseHash = baseValid ? input.baseSpecHash : "missing-base-hash";
  let headHash = headValid ? input.headSpecHash : "missing-head-hash";
  if (!receiptHashValid || (headValid && receipt.specHash !== headHash)) {
    headHash =
      receipt.specHash === baseHash
        ? `mismatched-receipt-hash:${receipt.specHash}`
        : receipt.specHash || "invalid-receipt-spec-hash";
  } else if (!assayHashMatches) {
    headHash =
      input.assaySpecHash !== undefined && input.assaySpecHash !== baseHash
        ? input.assaySpecHash
        : "mismatched-assay-spec-hash";
  } else if (!replayHashMatches) {
    headHash =
      provenance.specHash !== baseHash
        ? provenance.specHash
        : "mismatched-replay-spec-hash";
  }

  return {
    premise: premiseIds,
    witness,
    kind,
    surface: {
      productionEntries,
      calls,
      verifiedFunction,
      verifiedOutputField,
      flows,
      liveSinks,
    },
    ratio: { mutantsKilled, mutantsTotal, minPct },
    observed,
    claimed,
    ledger: {
      entries: ledgerEntries,
      differentialWitnesses,
      humanSignOffs,
    },
    source,
    replayDigest,
    baseHash,
    headHash,
  };
};

export const evaluateAntiTheaterGate = (
  input: SynthesizeAntiTheaterInput
): AntiTheaterGateReport => {
  const receipt = synthesizeAntiTheaterReceipt(input);
  const decoded = C.decodeAntiTheaterReceipt(receipt);
  const verdict: C.AntiTheaterVerdict = Result.isSuccess(decoded)
    ? C.acceptAntiTheaterReceipt(decoded.success)
    : {
        accepted: false,
        refusals: [
          {
            check: "digest-integrity",
            reason: decoded.failure.message,
          },
        ],
      };
  const auditedTheorems = new Set(Arr.map(input.audit.vacuity, (v) => v.name));
  const vacBindCtx: VacuityBindContext = {
    moduleName: input.audit.receipt.moduleName,
    expectedSourceHash: input.audit.moduleSourceHash,
    auditedTheorems,
  };
  const isAuthentic = gateEvidenceAuthenticator(input);
  const vacuityGates: ReadonlyArray<VacuityGateSummary> = Arr.map(
    input.vacuityGates ?? [],
    (g) => {
      const verified = verifyVacuityLedger(g, vacBindCtx, isAuthentic(g));
      return {
        target: g.target,
        verdict: verified.verdict,
        digest: g.digest,
        mutantsTotal: verified.total,
        mutantsKilled: verified.killed,
      };
    }
  );
  const specHash: C.Sha256Digest = S.is(C.Sha256Digest)(
    input.audit.receipt.specHash
  )
    ? input.audit.receipt.specHash
    : C.sha256Digest(input.audit.receipt.specHash);
  return {
    moduleName: input.audit.receipt.moduleName,
    specHash,
    receipt,
    verdict,
    assayReports: input.assayReports ?? [],
    vacuityGates,
  };
};

const assayOpt = (name: string, value: number | undefined) =>
  value === undefined ? [] : [`set_option ${name} ${String(value)} in`];

const isValidOpt = (value: number | undefined, min: number) =>
  value === undefined || (Number.isSafeInteger(value) && value >= min);

const linkedRepoLeanDir = (): string | undefined => {
  const nm = resolve(DEFAULT_LEAN_DIR, "..", "node_modules");
  return existsSync(nm) ? join(dirname(canon(nm)), "lean") : undefined;
};

const resolveAssayLibDirs = (
  leanDir: string | undefined,
  projectDir: string
): readonly [string, string] | undefined => {
  const candidates = Arr.dedupe(
    Arr.filter(
      [leanDir, projectDir, DEFAULT_LEAN_DIR, linkedRepoLeanDir()],
      (d): d is string => d !== undefined && d !== ""
    )
  );
  for (const dir of candidates) {
    const assayLib = join(dir, ASSAY_LIB_REL);
    const plausibleLib = join(dir, PLAUSIBLE_LIB_REL);
    if (
      existsSync(join(assayLib, "Assay.olean")) &&
      existsSync(join(plausibleLib, "Plausible.olean"))
    )
      return [assayLib, plausibleLib] as const;
  }
  return undefined;
};

const assayErr = (
  moduleName: string,
  code: VerifierError["code"],
  message: string
) => VerifierError.make({ backend: "lean4", moduleName, code, message });

export const runModuleDefinitionHoleGate = Effect.fn(
  "runModuleDefinitionHoleGate"
)(function* ({
  config,
  request,
  targets,
  samples,
  maxSize,
  seed,
  leanDir,
}: {
  readonly config: Lean4VerifierConfig;
  readonly request: VerifyRequest;
  readonly targets: ReadonlyArray<string>;
  readonly samples?: number | undefined;
  readonly maxSize?: number | undefined;
  readonly seed?: number | undefined;
  readonly leanDir?: string | undefined;
}) {
  const mod = request.moduleName;
  const sandboxMode = config.sandboxMode ?? "strict";
  if (sandboxMode !== "strict" && sandboxMode !== "auto")
    return yield* assayErr(mod, "sandbox-unavailable", "OS sandbox required");
  const timeoutMs = config.timeoutMs ?? 60_000;
  const memoryMaxMiB = config.memoryMaxMiB ?? DEFAULT_MEMORY_MAX_MIB;
  if (
    !Number.isFinite(timeoutMs) ||
    timeoutMs <= 0 ||
    !Number.isSafeInteger(memoryMaxMiB) ||
    memoryMaxMiB < 64 ||
    !isValidOpt(samples, 1) ||
    !isValidOpt(maxSize, 0) ||
    !isValidOpt(seed, 0)
  )
    return yield* assayErr(mod, "invalid-input", "Invalid assay gate options");
  const uniqueTargets = Arr.dedupe(targets);
  if (uniqueTargets.length === 0)
    return yield* assayErr(
      mod,
      "invalid-input",
      "At least one Assay target definition is required"
    );
  const badTarget = Arr.findFirst(uniqueTargets, (t) => !CONST_RE.test(t));
  if (badTarget._tag === "Some")
    return yield* assayErr(
      mod,
      "invalid-input",
      `Invalid def target: ${badTarget.value}`
    );
  const projectDir = resolve(config.projectDir);
  const sc = yield* Effect.try({
    try: () => scanClosure({ c: config, dir: projectDir, req: request }),
    catch: toErr(mod),
  });
  if (request.specHash !== "unpinned" && request.specHash !== sc.specHash)
    return yield* assayErr(
      mod,
      "invalid-input",
      `spec hash ${sc.specHash} != pinned ${request.specHash}`
    );
  const scanError = Arr.findFirst(
    Arr.map(sc.files, ([m, raw]) =>
      scanStatementSource({
        raw,
        path: `${Str.replaceAll(".", sep)(m)}.lean`,
      })
    ),
    Result.isFailure
  );
  if (scanError._tag === "Some")
    return yield* assayErr(
      mod,
      scanError.value.failure.code,
      scanError.value.failure.message
    );
  const libs = resolveAssayLibDirs(leanDir, projectDir);
  if (libs === undefined)
    return yield* assayErr(
      mod,
      "process-failed",
      "Assay not built; run lake build Assay --wfail in lean/"
    );
  const [assayLib, plausibleLib] = libs;
  const fs = yield* FS.FileSystem;
  const spawner = yield* CPS.ChildProcessSpawner;
  const [env, eh] = pickEnv(process.env);
  const s0 = yield* resolveSb({
    s: spawner,
    c: { ...config, sandboxMode: "strict" },
    ep: env.PATH,
  });
  const [lean] = yield* Effect.try({
    try: () => resolveBins({ c: config, eh, ep: env.PATH }),
    catch: toErr(mod),
  });
  const mg = yield* probeMemGuard({
    run: spawnOk(spawner),
    host: nodeProbeHost(process.env),
    maxMiB: memoryMaxMiB,
  });
  const e1 = prepareLeanEnv({ lean, env, eh });
  const extraLeanPaths = [canon(assayLib), canon(plausibleLib)];
  return yield* Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-assay-" });
      const tmpDir = yield* fs.makeTempDirectoryScoped({
        prefix: "ps-assay-tmp-",
      });
      yield* Effect.forEach(
        sc.files,
        ([m, text]) => {
          const dst = join(dir, `${Str.replaceAll(".", sep)(m)}.lean`);
          return Effect.andThen(
            fs.makeDirectory(dirname(dst), { recursive: true }),
            fs.writeFileString(dst, text)
          );
        },
        { concurrency: 1 }
      );
      const [rS, rT] = [realpathSync(dir), realpathSync(tmpDir)];
      const sEnv = { ...e1, LEAN_SRC_PATH: rS };
      const runLean = (lbl: string, args: ReadonlyArray<string>) =>
        Effect.gen(function* () {
          if (!s0[0])
            return yield* assayErr(
              mod,
              "sandbox-unavailable",
              "OS sandbox required"
            );
          const inv = buildSandboxInvocation({
            platform: s0[2],
            sandboxBin: s0[1],
            stageDir: rS,
            tmpDir: rT,
            writableStage: true,
            extraLeanPaths,
            elanHome: eh,
            env: sEnv,
            command: lean,
            args,
          });
          const { out, err, status } = yield* execRaw({
            s: spawner,
            c0: inv.command,
            a0: inv.args,
            o: { cwd: rS, env: inv.env },
            g: mg,
          });
          return {
            out,
            err,
            code: status._tag === "Exited" ? Number(status.code) : -1,
          };
        }).pipe(
          Effect.timeout(Duration.millis(timeoutMs)),
          Effect.mapError(wrapErr({ mod, lbl, ms: timeoutMs }))
        );
      yield* Effect.forEach(
        sc.closure,
        (m) =>
          Effect.gen(function* () {
            const rel = Str.replaceAll(".", sep)(m);
            const compiled = yield* runLean(`assay compile ${m}`, [
              ...leanJ,
              ...COMPILE_ELAB_FLAGS,
              "-o",
              join(rS, `${rel}.olean`),
              join(rS, `${rel}.lean`),
            ]);
            const compileDiagnostics = Arr.join(
              Arr.filter(
                [Str.trim(compiled.out), Str.trim(compiled.err)],
                (s) => s !== ""
              ),
              "\n"
            );
            if (compiled.code !== 0 || compileDiagnostics !== "")
              return yield* assayErr(
                mod,
                "process-failed",
                compileDiagnostics ||
                  `Module ${m} compile exited ${String(compiled.code)}`
              );
          }),
        { concurrency: 1 }
      );
      const reports = yield* Effect.forEach(
        uniqueTargets,
        (target, idx) =>
          Effect.gen(function* () {
            const probeName = `AssayProbe_${String(idx)}.lean`;
            const probeSource = Arr.join(
              [
                "import Assay",
                `import ${mod}`,
                "",
                "set_option assay.failOnHole true in",
                ...assayOpt("assay.samples", samples),
                ...assayOpt("assay.maxSize", maxSize),
                ...assayOpt("assay.seed", seed),
                `#assay ${target}`,
                "",
              ],
              "\n"
            );
            yield* fs.writeFileString(join(dir, probeName), probeSource);
            const probed = yield* runLean(`assay probe ${target}`, [
              ...leanJ,
              join(rS, probeName),
            ]);
            const combined = `${probed.out}\n${probed.err}`;
            const baseReport = parseAssayOutput({ target, output: combined });
            const extraStderr = Arr.filter(
              Arr.map(Str.split(probed.err, "\n"), (l) => Str.trim(l)),
              (l) =>
                l !== "" &&
                !ASSAY_HOLE_RE.test(l) &&
                !ASSAY_WARN_RE.test(l) &&
                !ASSAY_OTHER_ERR_RE.test(l) &&
                !ASSAY_SUMMARY_RE.test(l)
            );
            const report: AssayReport =
              extraStderr.length === 0
                ? baseReport
                : {
                    ...baseReport,
                    warnings: [...baseReport.warnings, ...extraStderr],
                    verdict:
                      baseReport.verdict === "vacuous"
                        ? "vacuous"
                        : "inconclusive",
                  };
            if (
              probed.code !== 0 &&
              report.total === 0 &&
              report.holeMessages.length === 0
            )
              return yield* assayErr(
                mod,
                "process-failed",
                Str.trim(combined) ||
                  `Assay probe ${target} exited ${String(probed.code)}`
              );
            return sealGateEvidence({
              scope: { moduleName: mod, specHash: sc.specHash },
              evidence:
                probed.code !== 0 && report.verdict === "sound"
                  ? { ...report, verdict: "inconclusive" as const }
                  : report,
            });
          }),
        { concurrency: 1 }
      );
      return {
        moduleName: mod,
        specHash: sc.specHash,
        reports,
      } satisfies ModuleAssayReport;
    })
  ).pipe(Effect.mapError(toErr(mod)));
});
