import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  makeVerificationPolicy,
  NonVacuityMode,
  VerificationPolicy,
} from "../policy.ts";
import {
  AssuranceRung,
  Sha256Digest as H,
  WellFormedString as NE,
  Nat,
  Pos,
  VerifierBackendKind,
  digestOf,
  kit,
  strictlySortedStrings,
} from "../text.ts";

const { Struct: St, Array: A, makeFilter: F } = S;
const { Literals: Lit, optionalKey: Opt, Boolean: B } = S;
const { uniqueBy } = kit;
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
export const premiseRows = (ps: ReadonlyArray<SurvivingPremise>) =>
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
export const TOOL_BINARY_NAMES = [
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
export const HMAC_PREFIX = "hmac-sha256:";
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
export const vacuityOk = (
  vs: ReadonlyArray<TheoremVacuityOutcome> | undefined
) =>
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
