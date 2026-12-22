import { existsSync, realpathSync } from "node:fs";
import { dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { nodeProbeHost, probeMemGuard, spawnOk } from "../mem.ts";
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
  VerdictAxiomApproval,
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
  readonly target: string;
  readonly required: ReadonlyArray<MutationSpec>;
  readonly results: ReadonlyArray<MutationResult>;
  readonly verdict: VacuityVerdict;
  readonly digest: C.Sha256Digest;
}

export interface SynthesizeAntiTheaterInput {
  readonly audit: LeanAuditReport;
  readonly theoremKinds: ReadonlyArray<
    readonly [string, "universal" | "groundRfl"]
  >;
  readonly expectedSpecHash?: C.Sha256Digest | undefined;
  readonly assaySpecHash?: C.Sha256Digest | undefined;
  readonly vacuityGates?: ReadonlyArray<VacuityGateOutcome> | undefined;
  readonly assayReports?: ReadonlyArray<AssayReport> | undefined;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly minMutantKillPct?: number | undefined;
  readonly nonVacuityMode?: C.NonVacuityMode | undefined;
  readonly approvedAssumptions?:
    | ReadonlyArray<VerdictAxiomApproval>
    | undefined;
  readonly differentialWitnessAssumptions?: ReadonlyArray<string> | undefined;
}

const mutationKey = S.encodeSync(S.fromJsonString(MutationSpec));
const ASSAY_SUMMARY_RE =
  /^(\d+)\s+mutants?:\s+(\d+)\s+killed,\s+(\d+)\s+holes?,\s+(\d+)\s+untested,\s+(\d+)\s+equivalent,\s+(\d+)\s+timed\s+out,\s+(\d+)\s+stillborn$/u;
const ASSAY_HOLE_RE = /error:\s+hole:\s+(.+)$/u;
const ASSAY_WARN_RE = /warning:\s+(.+)$/u;
const ASSAY_INCONCLUSIVE_WARN_RE =
  /no input satisfies|killed no broken version|not shown to constrain/iu;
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

const verifyVacuityLedger = (
  gate: VacuityGateOutcome
): {
  readonly verdict: VacuityVerdict;
  readonly total: number;
  readonly killed: number;
} => {
  const ledger: MutationLedger = {
    required: gate.required,
    results: gate.results,
  };
  if (!S.is(MutationLedger)(ledger))
    return {
      verdict: "inconclusive",
      total: Math.max(gate.required.length, 1),
      killed: 0,
    };
  const expectedDigest = computeLedgerDigest(ledger);
  if (gate.digest !== expectedDigest)
    return {
      verdict: "inconclusive",
      total: Math.max(gate.required.length, 1),
      killed: 0,
    };
  const requiredKeys = new Set(Arr.map(gate.required, (m) => mutationKey(m)));
  const killedKeys = new Set<string>();
  for (const r of gate.results) {
    const k = mutationKey(r.spec);
    if (r.outcome === "killed" && requiredKeys.has(k)) killedKeys.add(k);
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
  const effective: VacuityVerdict =
    computed !== "sound" ? computed : gate.verdict;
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
    const match = re.exec(line)?.[1];
    return match === undefined ? [] : [match];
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
  const warnings = collectMatches(lines, ASSAY_WARN_RE);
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
  else if (
    untested > 0 ||
    timedOut > 0 ||
    killed === 0 ||
    Arr.some(warnings, (w) => ASSAY_INCONCLUSIVE_WARN_RE.test(w))
  )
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

const evaluateAssayReport = (r: AssayReport) => {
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
  const hasWarn = Arr.some(r.warnings, (w) =>
    ASSAY_INCONCLUSIVE_WARN_RE.test(w)
  );
  const sound =
    validCounts &&
    r.verdict === "sound" &&
    r.holes === 0 &&
    r.holeMessages.length === 0 &&
    r.untested === 0 &&
    r.timedOut === 0 &&
    r.killed > 0 &&
    !hasWarn;
  const testable = validCounts
    ? r.killed + r.holes + r.untested + r.timedOut
    : 1;
  return {
    target: r.target,
    validCounts,
    hasWarn,
    sound,
    testable: hasWarn ? Math.max(testable, 1) : testable,
    killed: validCounts && !hasWarn ? r.killed : 0,
  };
};

export const assayGatePassed = (reports: ReadonlyArray<AssayReport>): boolean =>
  reports.length > 0 && Arr.every(reports, (r) => evaluateAssayReport(r).sound);

interface LeanToken {
  readonly text: string;
  readonly start: number;
  readonly end: number;
  readonly depth: number;
}

const tokenizeLean = (source: string): Array<LeanToken> => {
  const tokens: Array<LeanToken> = [];
  const lex =
    /\s+|--[^\n]*|\/-|r(#*)"|"(?:\\[\s\S]|[^"\\])*"|'(?:\\.|[^'\\])'|[\p{L}_][\p{L}\p{N}_'!?.]*|[0-9][\w.]*|:=|->|=>|<=|>=|!=|==|↔|./gu;
  let depth = 0;
  for (let m = lex.exec(source); m; m = lex.exec(source)) {
    let text = m[0];
    if (/^(?:\s|--)/u.test(text)) continue;
    if (text === "/-") {
      const comment = /\/-|-\//g;
      comment.lastIndex = lex.lastIndex;
      let level = 1;
      while (level > 0) {
        const marker = comment.exec(source);
        if (!marker) return [];
        level += marker[0] === "/-" ? 1 : -1;
      }
      lex.lastIndex = comment.lastIndex;
      continue;
    }
    if (m[1] !== undefined) {
      const closer = '"' + m[1];
      const stop = Option.getOrElse(
        Str.indexOf(closer)(Str.slice(lex.lastIndex)(source)),
        () => -1
      );
      if (stop < 0) return [];
      lex.lastIndex += stop + closer.length;
      text = '""';
    }
    if (/^[)\]}]$/.test(text)) depth -= 1;
    tokens.push({ text, start: m.index, end: lex.lastIndex, depth });
    if (/^[([{]$/.test(text)) depth += 1;
  }
  return tokens;
};

const tokenIndex = (
  tokens: ReadonlyArray<LeanToken>,
  predicate: (t: LeanToken, i: number) => boolean
) => Option.getOrElse(Arr.findFirstIndex(tokens, predicate), () => -1);

const locateTheoremHeader = (
  source: string,
  target: string
): ReadonlyArray<LeanToken> | undefined => {
  const tokens = tokenizeLean(source);
  const scopes: Array<string> = [];
  const hits: Array<number> = [];
  for (const [i, t] of tokens.entries()) {
    if (t.depth !== 0) continue;
    const name = tokens[i + 1]?.text ?? "";
    if (t.text === "namespace") scopes.push(name);
    if (t.text === "section") scopes.push("");
    if (t.text === "end") scopes.pop();
    if (
      (t.text === "theorem" || t.text === "lemma") &&
      Arr.join(Arr.filter([...scopes, name], Boolean), ".") === target
    )
      hits.push(i + 2);
  }
  const [start] = hits;
  if (start === undefined || hits.length !== 1) return undefined;
  const header: Array<LeanToken> = [];
  for (const token of tokens.slice(start)) {
    if (token.depth === 0 && token.text === ":=") return header;
    if (
      token.depth === 0 &&
      /^(let|where|theorem|lemma|def|example|end|match|by)$/.test(token.text)
    )
      return undefined;
    header.push(token);
  }
  return undefined;
};

export const classifyTheoremUniversality = ({
  source,
  target,
}: {
  readonly source: string;
  readonly target: string;
}): "universal" | "groundRfl" => {
  if (!S.is(C.WellFormedString)(source) || source.length > 1_048_576)
    return "groundRfl";
  const header = locateTheoremHeader(source, target);
  if (header === undefined) return "groundRfl";
  const colon = tokenIndex(header, (t) => t.depth === 0 && t.text === ":");
  if (colon < 0) return "groundRfl";
  const before = header.slice(0, colon);
  let goal = header.slice(colon + 1);
  if (goal.length === 0) return "groundRfl";
  let hasQuantifier = before.length > 0;
  while (goal.length > 0) {
    const first = goal[0];
    const last = goal.at(-1);
    if (first === undefined || last === undefined) return "groundRfl";
    if (
      first.text === "(" &&
      last.text === ")" &&
      Arr.every(goal.slice(1, -1), (t) => t.depth > first.depth)
    ) {
      goal = goal.slice(1, -1);
      continue;
    }
    const universal = first.text === "∀" || first.text === "forall";
    const split = tokenIndex(
      goal,
      (t) =>
        t.depth === first.depth &&
        (universal ? t.text === "," : /^(?:→|->)$/.test(t.text))
    );
    if (split < 0) break;
    hasQuantifier = true;
    goal = goal.slice(split + 1);
  }
  const first = goal[0];
  const last = goal.at(-1);
  if (first === undefined || last === undefined) return "groundRfl";
  const conclusion = Str.trim(Str.slice(first.start, last.end)(source));
  const trivial =
    conclusion === "True" ||
    (goal.length === 3 && goal[1]?.text === "=" && first.text === last.text);
  return hasQuantifier && !trivial ? "universal" : "groundRfl";
};

export const classifyTheoremKindsFromSources = ({
  files,
  theoremNames,
}: {
  readonly files: ReadonlyArray<readonly [string, string]>;
  readonly theoremNames: ReadonlyArray<string>;
}): ReadonlyArray<readonly [string, "universal" | "groundRfl"]> =>
  Arr.map(theoremNames, (target) => {
    const hits = Arr.filter(
      files,
      ([, source]) => locateTheoremHeader(source, target) !== undefined
    );
    if (hits.length !== 1) return [target, "groundRfl"] as const;
    const [, source] = hits[0] ?? ["", ""];
    return [target, classifyTheoremUniversality({ source, target })] as const;
  });

const DERIVED_INST_RE =
  /(?:^|\.)(?:inst(?:DecidableEq|Repr|BEq|Inhabited|Hashable|Ord|Nonempty|LawfulBEq|ReflBEq|ToString)|_private\b|_)/u;

export const selectModuleEmitterTargets = ({
  audit,
  moduleName,
}: {
  readonly audit: LeanAuditReport;
  readonly moduleName: string;
}): ReadonlyArray<string> =>
  Arr.sort(
    Arr.map(
      Arr.filter(
        Arr.filter(
          audit.compiledDefs,
          (d) => d.moduleName === moduleName && d.kind === "def"
        ),
        (d) => !DERIVED_INST_RE.test(d.name)
      ),
      (d) => d.name
    ),
    Order.String
  );

const parseEvidenceAxioms = (evidence: string): ReadonlyArray<string> => {
  const m = /axioms:\s*([^;]+)/u.exec(evidence);
  if (m?.[1] === undefined) return [];
  return Arr.filter(
    Arr.map(Str.split(",")(m[1]), (s) => Str.trim(s)),
    (s) => s !== ""
  );
};

const isKernelEvidence = (evidence: string): boolean =>
  Str.includes("lean4 kernel")(evidence) ||
  Str.includes("independent-kernel")(evidence);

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

export const synthesizeAntiTheaterReceipt = (
  input: SynthesizeAntiTheaterInput
): C.AntiTheaterReceipt => {
  const { audit } = input;
  const receipt = audit.receipt;
  const vacMode: C.NonVacuityMode = input.nonVacuityMode ?? "refute-vacuous";
  const minPct = normalizeMinPct(input.minMutantKillPct);

  const checkedVac = Arr.map(input.vacuityGates ?? [], (g) => ({
    target: g.target,
    ...verifyVacuityLedger(g),
  }));
  const checkedAssay = Arr.map(input.assayReports ?? [], evaluateAssayReport);
  const assayByTarget = new Map(
    Arr.map(checkedAssay, (r) => [r.target, r] as const)
  );
  const defByName = new Map(
    Arr.map(audit.compiledDefs, (d) => [d.name, d] as const)
  );
  const provenClaims = Arr.filter(receipt.claims, (c) => c.status === "proven");
  const provenSet = new Set(Arr.map(provenClaims, (c) => c.name));
  const vacByName = new Map(
    Arr.map(audit.vacuity, (v) => [v.name, v] as const)
  );
  const theoremKinds = new Map(input.theoremKinds);

  const explicitAssayTargets =
    input.assayTargets !== undefined && input.assayTargets.length > 0
      ? input.assayTargets
      : Arr.map(checkedAssay, (r) => r.target);
  const missingAssayTarget = Arr.some(
    explicitAssayTargets,
    (t) => !assayByTarget.has(t)
  );

  const scopedTheorems: ReadonlyArray<string> =
    explicitAssayTargets.length > 0
      ? Arr.dedupe(
          Arr.sort(
            Arr.flatMap(
              explicitAssayTargets,
              (t) => defByName.get(t)?.referencedByTheorems ?? []
            ),
            Order.String
          )
        )
      : Arr.map(audit.vacuity, (v) => v.name);

  const kind: "universal" | "groundRfl" =
    scopedTheorems.length > 0 &&
    Arr.every(scopedTheorems, (name) => theoremKinds.get(name) === "universal")
      ? "universal"
      : "groundRfl";

  const soundVacSet = new Set(
    Arr.map(
      Arr.filter(checkedVac, (g) => g.verdict === "sound"),
      (g) => g.target
    )
  );
  const soundAssayDefSet = new Set(
    Arr.map(
      Arr.filter(checkedAssay, (r) => r.sound),
      (r) => r.target
    )
  );
  const isTheoremNonVacuous = (name: string): boolean => {
    if (Arr.contains(audit.vacuousTheorems, name)) return false;
    const outcome = vacByName.get(name);
    if (outcome === undefined) return false;
    if (C.nonVacuityFailure(outcome, vacMode) !== undefined) return false;
    if (outcome.status === "unconditioned") return true;
    if (outcome.status === "witnessed")
      return outcome.witnessTheorem !== undefined;
    if (outcome.status === "unwitnessed") {
      if (soundVacSet.has(name)) return true;
      return Arr.some(
        audit.compiledDefs,
        (d) =>
          soundAssayDefSet.has(d.name) &&
          Arr.contains(d.referencedByTheorems, name)
      );
    }
    return false;
  };
  const premiseIds = Arr.flatMap(scopedTheorems, (name, idx) =>
    isTheoremNonVacuous(name) ? [idx + 1] : []
  );
  const allGatesSound =
    audit.vacuousTheorems.length === 0 &&
    !missingAssayTarget &&
    Arr.every(checkedVac, (g) => g.verdict === "sound") &&
    Arr.every(checkedAssay, (r) => r.sound);
  const witness =
    scopedTheorems.length > 0 &&
    premiseIds.length === scopedTheorems.length &&
    allGatesSound
      ? (premiseIds[0] ?? null)
      : null;

  const targetDefs =
    explicitAssayTargets.length > 0
      ? explicitAssayTargets
      : selectModuleEmitterTargets({ audit, moduleName: receipt.moduleName });
  let entryReachable = false;
  let sinkReachable = false;
  if (targetDefs.length > 0) {
    const resolved = Arr.map(targetDefs, (name) => defByName.get(name));
    entryReachable = Arr.every(
      resolved,
      (d) => d !== undefined && d.copyStatus.status !== "left-out"
    );
    sinkReachable =
      entryReachable &&
      !missingAssayTarget &&
      Arr.every(resolved, (d) => {
        if (d === undefined) return false;
        const assayRes = assayByTarget.get(d.name);
        if (assayRes !== undefined && !assayRes.sound) return false;
        const dupsOk = Arr.every(
          d.duplicateCopies,
          (dup) => defByName.get(dup)?.copyStatus.status !== "left-out"
        );
        return (
          dupsOk &&
          Arr.some(d.referencedByTheorems, (thm) => provenSet.has(thm))
        );
      });
  } else {
    entryReachable = receipt.theoremCount >= 1 && scopedTheorems.length >= 1;
    sinkReachable =
      entryReachable &&
      allGatesSound &&
      Arr.every(scopedTheorems, (thm) => provenSet.has(thm));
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

  const validApprovals = Arr.filter(input.approvedAssumptions ?? [], (a) =>
    S.is(VerdictAxiomApproval)(a)
  );
  const diffWitnessSet = new Set(input.differentialWitnessAssumptions ?? []);
  interface LedgerItem {
    readonly key: string;
    readonly target: string;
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
  for (const claim of receipt.claims) {
    for (const ax of parseEvidenceAxioms(claim.evidence)) {
      const isStd = STD_AX.has(ax);
      const forbidden = isForbiddenKernelAxiom(ax);
      putItem({
        key: `axiom:${claim.name}:${ax}`,
        target: claim.name,
        name: ax,
        active: !isStd,
        linkable: !isStd && !forbidden,
      });
    }
    if (claim.status === "assumed") {
      const forbidden = isForbiddenKernelAxiom(claim.name);
      putItem({
        key: `assumed:${claim.name}`,
        target: claim.name,
        name: claim.name,
        active: true,
        linkable: !forbidden,
      });
    }
  }
  for (const viol of audit.metrics.internalAxiomViolations) {
    putItem({
      key: `internal:${viol}`,
      target: receipt.moduleName,
      name: viol,
      active: true,
      linkable: false,
    });
  }
  for (const laundered of audit.parameterLaunderingTheorems) {
    putItem({
      key: `laundered:${laundered}`,
      target: laundered,
      name: laundered,
      active: true,
      linkable: false,
    });
  }
  const hasActiveItem = Arr.some([...items.values()], (it) => it.active);
  if (audit.metrics.atomicAssumptionCount > 0 && !hasActiveItem) {
    putItem({
      key: `atomic:${receipt.moduleName}`,
      target: receipt.moduleName,
      name: "atomic-assumption",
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
      if (diffWitnessSet.has(item.name) || diffWitnessSet.has(item.key))
        differentialWitnesses.push(id);
      const signed = Arr.some(
        validApprovals,
        (a) =>
          (a.target === item.target || a.target === receipt.moduleName) &&
          a.name === item.name
      );
      if (signed) humanSignOffs.push(id);
    }
  }

  const kernelOk =
    S.is(C.VerifierBackendKind)(receipt.backend) &&
    receipt.mode === "strict" &&
    receipt.theoremCount >= 1 &&
    receipt.claims.length > 0 &&
    Arr.every(receipt.claims, (c) => isKernelEvidence(c.evidence)) &&
    C.withinAuditBudget(receipt) &&
    S.is(C.VerificationReceipt)(receipt);
  const source: "kernel" | "static" = kernelOk ? "kernel" : "static";
  const replayDigest = kernelOk ? C.receiptDigest(receipt) : null;

  const validSpecHash = S.is(C.Sha256Digest)(receipt.specHash);
  const headHash = receipt.specHash;
  let baseHash = headHash;
  if (!validSpecHash) {
    baseHash = headHash === "" ? "invalid-spec-hash" : "";
  } else if (
    input.expectedSpecHash !== undefined &&
    input.expectedSpecHash !== headHash
  ) {
    baseHash = input.expectedSpecHash;
  } else if (
    input.assaySpecHash !== undefined &&
    input.assaySpecHash !== headHash
  ) {
    baseHash = input.assaySpecHash;
  }

  return {
    premise: premiseIds,
    witness,
    kind,
    surface: {
      productionEntries: entryReachable ? [0] : [],
      calls: entryReachable ? [[0, 1]] : [],
      verifiedFunction: 1,
      verifiedOutputField: 2,
      flows: sinkReachable ? [[2, 3]] : [],
      liveSinks: sinkReachable ? [3] : [],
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
  const vacuityGates: ReadonlyArray<VacuityGateSummary> = Arr.map(
    input.vacuityGates ?? [],
    (g) => {
      const verified = verifyVacuityLedger(g);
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

const resolveAssayLibDirs = (
  leanDir: string | undefined,
  projectDir: string
): readonly [string, string] | undefined => {
  const candidates = Arr.dedupe(
    Arr.filter(
      [leanDir, projectDir, DEFAULT_LEAN_DIR],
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
      "lean-leanassay not built; run lake build Assay --wfail in lean/"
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
              "-o",
              join(rS, `${rel}.olean`),
              join(rS, `${rel}.lean`),
            ]);
            if (compiled.code !== 0)
              return yield* assayErr(
                mod,
                "process-failed",
                Str.trim(`${compiled.out}\n${compiled.err}`) ||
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
            const report = parseAssayOutput({ target, output: combined });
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
            return probed.code !== 0 && report.verdict === "sound"
              ? { ...report, verdict: "inconclusive" as const }
              : report;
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
