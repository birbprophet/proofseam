import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import {
  Nat,
  Sha256Digest,
  Unit,
  WellFormedString as NE,
  WellFormedText as Txt,
} from "./text-primitives.ts";

const { Struct: St, Array: A, makeFilter: F, optionalKey: Opt } = S;
const { Literal: L, Literals: Lit, Boolean: B, Union: U } = S;

export const AuditSurfaceMetrics = St({
  customDefCount: Nat,
  atomicAssumptionCount: Nat,
  internalAxiomViolations: A(NE),
  specAndAssumptionsLoc: Nat,
  proofMachineryLoc: Nat,
});
export type AuditSurfaceMetrics = typeof AuditSurfaceMetrics.Type;
export const CopyEnumStatus = U([
  St({ status: Lit(["compared", "support", "reached"]) }),
  St({ status: L("left-out"), reason: NE }),
]);
export type CopyEnumStatus = typeof CopyEnumStatus.Type;
export const CompiledDefAuditEntry = St({
  name: NE,
  moduleName: NE,
  kind: Lit(["def", "abbrev", "instance", "opaque"]),
  bodyDigest: Sha256Digest,
  referencedByTheorems: A(NE),
  copyStatus: CopyEnumStatus,
  duplicateCopies: A(NE),
});
export type CompiledDefAuditEntry = typeof CompiledDefAuditEntry.Type;
export const ProofseamDiagnosticCode = Lit([
  "PROOFSEAM_FORBIDDEN_SYNTAX",
  "PROOFSEAM_UNEXPECTED_AXIOM",
  "PROOFSEAM_NONDETERMINISM",
  "PROOFSEAM_UNSAFE_CODE",
  "PROOFSEAM_BASELINE_REGRESSION",
  "PROOFSEAM_CIRCULAR_OBLIGATION",
  "PROOFSEAM_VACUOUS_OBLIGATION",
  "PROOFSEAM_UNRESOLVED_OBLIGATION",
  "PROOFSEAM_MAGIC_CONSTANT",
  "PROOFSEAM_ANALYZER_REFUSAL",
]);
export type ProofseamDiagnosticCode = typeof ProofseamDiagnosticCode.Type;
export const RepairRecipe = St({
  code: ProofseamDiagnosticCode,
  category: Lit(["verifier", "boundary", "baseline"]),
  title: NE,
  summary: NE,
  before: NE,
  after: NE,
});
export type RepairRecipe = typeof RepairRecipe.Type;
export interface DiagnosticFinding {
  readonly refusal?: true;
  readonly code: ProofseamDiagnosticCode;
  readonly severity: "error" | "warning";
  readonly file: string;
  readonly line?: number;
  readonly message: string;
}
const RECIPES: ReadonlyArray<RepairRecipe> = [
  {
    code: "PROOFSEAM_FORBIDDEN_SYNTAX",
    category: "verifier",
    title: "Forbidden Lean syntax",
    summary: "Remove sorry/admit/skipKernelTC.",
    before: "theorem ok := by sorry",
    after: "theorem ok := trivial",
  },
  {
    code: "PROOFSEAM_UNEXPECTED_AXIOM",
    category: "verifier",
    title: "Unexpected axiom",
    summary: "Replace axiom with a proved theorem.",
    before: "axiom ok : P",
    after: "theorem ok : P := by omega",
  },
  {
    code: "PROOFSEAM_NONDETERMINISM",
    category: "boundary",
    title: "Nondeterministic global",
    summary: "Use Effect Clock or Random.",
    before: "Date.now()",
    after: "yield* Clock.currentTimeMillis",
  },
  {
    code: "PROOFSEAM_UNSAFE_CODE",
    category: "boundary",
    title: "Unsafe/dynamic code",
    summary: "Remove eval or new Function.",
    before: "new Function('x', 'return x')",
    after: "(x: number) => x",
  },
  {
    code: "PROOFSEAM_BASELINE_REGRESSION",
    category: "baseline",
    title: "Baseline regression",
    summary: "Fix finding; baselines never regress.",
    before: "New finding in sealed file",
    after: "Resolve finding in sealed file",
  },
  {
    code: "PROOFSEAM_CIRCULAR_OBLIGATION",
    category: "verifier",
    title: "Circular proof obligation",
    summary: "Derive the compared value independently of its expected value.",
    before: "const installed = target; assert(installed === target)",
    after: "const installed = install(request); assert(installed === target)",
  },
  {
    code: "PROOFSEAM_VACUOUS_OBLIGATION",
    category: "verifier",
    title: "Vacuous proof obligation",
    summary:
      "State a condition that some input or reachable state can falsify.",
    before: "assert(fee === fee)",
    after: "assert(fee === mulDivBps(amount, 5n, 10_000n))",
  },
  {
    code: "PROOFSEAM_UNRESOLVED_OBLIGATION",
    category: "verifier",
    title: "Unresolved proof obligation",
    summary:
      "Fix the syntax error, or split the file if analysis exhausted its work-limit budget, so its obligations resolve.",
    before: "checkTape({ gen, prop: (x) => { assert(x === f(x) })",
    after: "checkTape({ gen, prop: (x) => { assert(x === f(x)); } })",
  },
  {
    code: "PROOFSEAM_MAGIC_CONSTANT",
    category: "boundary",
    title: "Hardcoded magic constant in money/risk math",
    summary:
      "Read economic and risk parameters from versioned governed config or live chain state.",
    before: "const fee = (amount * 30n) / 10_000n;",
    after: "const fee = (amount * config.feeBps) / config.bpsScale;",
  },
  {
    code: "PROOFSEAM_ANALYZER_REFUSAL",
    category: "boundary",
    title: "Declared math file was not analyzed",
    summary:
      "Fix the syntax error, unsupported file type, or missing parser. A baseline cannot accept this.",
    before: "src/math/fee.py under --math-path src/math/**",
    after: "src/math/fee.ts under --math-path src/math/**",
  },
];
export const DIAGNOSTIC_REGISTRY: ReadonlyMap<
  ProofseamDiagnosticCode,
  RepairRecipe
> = new Map(Arr.map(RECIPES, (r) => [r.code, r] as const));
export const explainDiagnostic = (code: string): Option.Option<RepairRecipe> =>
  S.is(ProofseamDiagnosticCode)(code)
    ? Option.fromNullishOr(DIAGNOSTIC_REGISTRY.get(code))
    : Option.none();
export const formatExplain = (x: RepairRecipe) =>
  `${x.code} [${x.category}] - ${x.title}\n${x.summary}\nBefore: ${x.before}\nAfter:  ${x.after}`;
export interface ObligationBudgetDetail {
  readonly steps: number;
  readonly workLimit: number;
}

type TV =
  | { readonly _tag: "none" }
  | { readonly _tag: "bool"; readonly value: boolean }
  | { readonly _tag: "int" | "str" | "bytes" | "enum"; readonly value: string }
  | { readonly _tag: "list" | "tuple"; readonly value: ReadonlyArray<TV> }
  | { readonly _tag: "struct"; readonly value: Record<string, TV> };
export type TaggedValue = TV;
const isNE = S.is(NE);
const recKey = F(
  (r: Record<string, TV>) => Arr.every(Rec.keys(r), isNE) || "k"
);
export const TaggedValue: S.Codec<TV> = S.suspend(() =>
  S.TaggedUnion({
    none: {},
    bool: { value: B },
    int: { value: S.String.check(S.isPattern(/^(?:0|-?[1-9][0-9]*)$/)) },
    str: { value: Txt },
    bytes: { value: S.String.check(S.isPattern(/^(?:[0-9a-f]{2})*$/)) },
    list: { value: A(TaggedValue) },
    tuple: { value: A(TaggedValue) },
    struct: { value: S.Record(S.String, TaggedValue).check(recKey) },
    enum: { value: NE },
  })
);
export const WorkerRequest = S.TaggedUnion({
  echo: { value: TaggedValue },
  eval: { input: TaggedValue },
  check_q: { input: TaggedValue, output: TaggedValue },
});
export const WorkerReply = S.TaggedUnion({
  ok: { value: TaggedValue },
  err: { code: NE, message: NE },
});
export const HarnessCheckReport = St({
  preflight: B,
  codecEcho: B,
  determinism: B,
  fixtureCitation: B,
  targetInvocation: B,
  acceptanceRate: B,
  mutantKill: B,
  failures: A(NE),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  plantedMutantsTotal: Nat,
  plantedMutantsKilled: Nat,
  durationMs: Nat,
}).check(
  F((r) => r.plantedMutantsKilled <= r.plantedMutantsTotal || "mutants")
);
const Kind = Lit([
  "value_mismatch",
  "error_mismatch",
  "refusal_asymmetry",
  "postcondition_violation",
  "protocol_error",
]);
export const DifferentialSummary = St({
  total: Nat,
  accepted: Nat,
  agreed: Nat,
  discrepancies: Nat,
  inconclusive: Opt(Nat),
  status: Opt(Lit(["conclusive", "inconclusive"])),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  durationMs: Nat,
  counterexamples: A(
    St({
      kind: Kind,
      shrunk: TaggedValue,
      left: WorkerReply,
      right: WorkerReply,
      steps: Nat,
    })
  ),
}).check(
  F((s) => {
    const inc = s.inconclusive ?? 0;
    const statusOk =
      s.status === undefined ||
      s.status === (inc > 0 ? "inconclusive" : "conclusive");
    return (
      (Num.between(s.accepted, { minimum: s.agreed, maximum: s.total }) &&
        s.accepted + inc <= s.total &&
        statusOk) ||
      "n"
    );
  })
);
export type WorkerRequest = typeof WorkerRequest.Type;
export type WorkerReply = typeof WorkerReply.Type;
export type HarnessCheckReport = typeof HarnessCheckReport.Type;
export type DiscrepancyKind = typeof Kind.Type;
export type DifferentialSummary = typeof DifferentialSummary.Type;
