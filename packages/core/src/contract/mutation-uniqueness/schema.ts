import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  isNonBlankWellFormed,
  NonBlankWellFormedString as NB,
} from "../seam-value.ts";
import { isConfinedPath } from "../source-glob.ts";
import { Nat, Sha256Digest as H, WellFormedText as Txt } from "../text.ts";

export const MUTATION_UNIQUENESS_SCHEMA_VERSION =
  "mutation-uniqueness/1" as const;

export const MAX_MUTATION_UNIQUENESS_FAULTS = 256;
export const MAX_MUTATION_UNIQUENESS_PROOFS = 256;
export const MAX_MUTATION_UNIQUENESS_SEAM_MUTATIONS = 256;
export const MAX_MUTATION_UNIQUENESS_SOURCES = 256;
export const MAX_MUTATION_UNIQUENESS_SOURCE_CHARS = 1_048_576;
export const MAX_MUTATION_UNIQUENESS_JSON_CHARS =
  MAX_MUTATION_UNIQUENESS_SOURCE_CHARS * 4;
export const MAX_MUTATION_UNIQUENESS_DIAGNOSTICS = 256;
export const MAX_MUTATION_UNIQUENESS_PATH_LENGTH = 1024;
export const MAX_MUTATION_UNIQUENESS_ID_LENGTH = 128;
export const MAX_MUTATION_UNIQUENESS_SYMBOL_LENGTH = 256;

export const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
const ID_RE = /^[A-Za-z0-9][A-Za-z0-9_.:/#-]*$/u;
const THEOREM_RE =
  /^(?:[\p{L}_][\p{L}\p{M}\p{N}_'!?′″‴\u208A-\u208E\u207A-\u207E]*|«[^«»\r\n]+»)(?:\.(?:[\p{L}_][\p{L}\p{M}\p{N}_'!?′″‴\u208A-\u208E\u207A-\u207E]*|«[^«»\r\n]+»))*$/u;

const isAsciiCtrl = Num.between({ minimum: 0x0000, maximum: 0x001f });
const isZeroWidth = Num.between({ minimum: 0x200b, maximum: 0x200f });
const isBidiCtrl = Num.between({ minimum: 0x202a, maximum: 0x202e });
const isInvisibleOp = Num.between({ minimum: 0x2060, maximum: 0x206f });

const hasInvisibleOrControl = (text: string): boolean => {
  for (let i = 0; i < text.length; i += 1) {
    const code = Option.getOrElse(Str.charCodeAt(i)(text), () => -1);
    if (
      isAsciiCtrl(code) ||
      code === 0x007f ||
      isZeroWidth(code) ||
      isBidiCtrl(code) ||
      isInvisibleOp(code) ||
      code === 0xfeff
    )
      return true;
  }
  return false;
};

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, NullOr } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const StrictInt = S.Int.check(
  S.makeFilter(
    (n: number) =>
      (Number.isSafeInteger(n) && !Object.is(n, -0)) ||
      "exitCode must be a safe integer (not -0)"
  )
);

export const UniquenessRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_MUTATION_UNIQUENESS_PATH_LENGTH &&
        !hasInvisibleOrControl(p) &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type UniquenessRepoPath = typeof UniquenessRepoPath.Type;

export const UniquenessId = NB.check(
  S.makeFilter(
    (id: string) =>
      (id.length <= MAX_MUTATION_UNIQUENESS_ID_LENGTH &&
        !hasInvisibleOrControl(id) &&
        Str.trim(id) === id &&
        ID_RE.test(id)) ||
      "id must be a non-blank identifier without whitespace or control chars"
  )
);
export type UniquenessId = typeof UniquenessId.Type;

export const TheoremSymbol = NB.check(
  S.makeFilter(
    (sym: string) =>
      (sym.length <= MAX_MUTATION_UNIQUENESS_SYMBOL_LENGTH &&
        !hasInvisibleOrControl(sym) &&
        Str.trim(sym) === sym &&
        THEOREM_RE.test(sym)) ||
      "theorem must be a valid Lean declaration identifier"
  )
);
export type TheoremSymbol = typeof TheoremSymbol.Type;

export const CheckLabel = NB.check(
  S.makeFilter(
    (s: string) =>
      (isNonBlankWellFormed(s) &&
        s.length <= MAX_MUTATION_UNIQUENESS_SYMBOL_LENGTH &&
        !hasInvisibleOrControl(s) &&
        Str.trim(s) === s) ||
      "check must be a non-blank single-line label without control chars"
  )
);
export type CheckLabel = typeof CheckLabel.Type;

export const ProofScopeKind = Lit(["universal", "ground-example"]);
export type ProofScopeKind = typeof ProofScopeKind.Type;

export const ClassifiedProofScope = Lit([
  "universal",
  "ground-example",
  "vacuous",
]);
export type ClassifiedProofScope = typeof ClassifiedProofScope.Type;

export const OracleKind = Lit(["mbt", "property", "spock"]);
export type OracleKind = typeof OracleKind.Type;

export const SeamSide = Lit(["reference", "candidate"]);
export type SeamSide = typeof SeamSide.Type;

export const PlantedFaultEntry = St({
  id: UniquenessId,
  file: UniquenessRepoPath,
  find: NB,
  replace: Txt,
  occurrence: Opt(StrictNat),
});
export type PlantedFaultEntry = typeof PlantedFaultEntry.Type;

export const ProofClaimEntry = St({
  id: UniquenessId,
  file: UniquenessRepoPath,
  theorem: TheoremSymbol,
  claimedScope: ProofScopeKind,
  statement: Opt(NB),
  proofBody: Opt(Txt),
});
export type ProofClaimEntry = typeof ProofClaimEntry.Type;

export const OracleBinding = St({
  kind: OracleKind,
  target: UniquenessRepoPath,
  check: CheckLabel,
});
export type OracleBinding = typeof OracleBinding.Type;

export const SeamMutationObservation = St({
  killed: B,
  exitCode: StrictInt,
  timedOut: Opt(B),
  killedBy: Opt(CheckLabel),
});
export type SeamMutationObservation = typeof SeamMutationObservation.Type;

export const OneSidedSeamMutationEntry = St({
  id: UniquenessId,
  seam: UniquenessId,
  side: SeamSide,
  file: UniquenessRepoPath,
  referenceFile: Opt(UniquenessRepoPath),
  candidateFile: Opt(UniquenessRepoPath),
  find: NB,
  replace: Txt,
  occurrence: Opt(StrictNat),
  oracle: OracleBinding,
  observation: Opt(SeamMutationObservation),
});
export type OneSidedSeamMutationEntry = typeof OneSidedSeamMutationEntry.Type;

export const MutationUniquenessSource = St({
  path: UniquenessRepoPath,
  content: NullOr(Txt),
});
export type MutationUniquenessSource = typeof MutationUniquenessSource.Type;

export const MutationUniquenessInput = St({
  schemaVersion: L(MUTATION_UNIQUENESS_SCHEMA_VERSION),
  requireUniversal: Opt(B),
  sources: Opt(A(MutationUniquenessSource)),
  faults: Opt(A(PlantedFaultEntry)),
  proofs: Opt(A(ProofClaimEntry)),
  seamMutations: Opt(A(OneSidedSeamMutationEntry)),
});
export type MutationUniquenessInput = typeof MutationUniquenessInput.Type;

export const MutationUniquenessViolationCode = Lit([
  "invalid-input",
  "oversized-input",
  "prototype-pollution",
  "empty-input",
  "duplicate-source-path",
  "source-missing",
  "duplicate-fault-id",
  "duplicate-fault-spec",
  "noop-fault",
  "duplicate-mutated-output",
  "target-missing",
  "ambiguous-target",
  "occurrence-out-of-range",
  "duplicate-proof-id",
  "theorem-missing",
  "theorem-mismatch",
  "unparseable-theorem",
  "vacuous-proof",
  "ground-example-masquerading-as-universal",
  "ground-example-disallowed",
  "duplicate-seam-mutation-id",
  "two-sided-mutation",
  "invalid-oracle-binding",
  "oracle-missing",
  "oracle-check-unbound",
  "observation-missing",
  "mutant-survived",
  "oracle-timed-out",
  "oracle-attribution-mismatch",
]);
export type MutationUniquenessViolationCode =
  typeof MutationUniquenessViolationCode.Type;

export const MutationUniquenessFinding = St({
  code: MutationUniquenessViolationCode,
  target: S.String,
  message: S.String,
});
export type MutationUniquenessFinding = typeof MutationUniquenessFinding.Type;

export const VerifiedFaultRecord = St({
  id: S.String,
  file: S.String,
  sourceKind: Lit(["fault", "seam-mutation"]),
  side: Opt(SeamSide),
  seam: Opt(S.String),
  applied: B,
  originalDigest: NullOr(H),
  mutatedDigest: NullOr(H),
  matchCount: StrictNat,
});
export type VerifiedFaultRecord = typeof VerifiedFaultRecord.Type;

export const VerifiedProofRecord = St({
  id: S.String,
  file: S.String,
  theorem: S.String,
  claimedScope: ProofScopeKind,
  classifiedScope: ClassifiedProofScope,
  universalBinders: A(S.String),
  unusedBinders: A(S.String),
  digest: NullOr(H),
});
export type VerifiedProofRecord = typeof VerifiedProofRecord.Type;

export const VerifiedSeamMutationRecord = St({
  id: S.String,
  seam: S.String,
  side: SeamSide,
  file: S.String,
  oracleKind: OracleKind,
  oracleTarget: S.String,
  oracleCheck: S.String,
  applied: B,
  mutatedDigest: NullOr(H),
  oracleVerified: B,
  killed: NullOr(B),
});
export type VerifiedSeamMutationRecord = typeof VerifiedSeamMutationRecord.Type;

export const MutationUniquenessTotals = St({
  faults: StrictNat,
  uniqueMutatedOutputs: StrictNat,
  proofs: StrictNat,
  universalProofs: StrictNat,
  groundExampleLocks: StrictNat,
  vacuousProofs: StrictNat,
  seamMutations: StrictNat,
  verifiedOracles: StrictNat,
  violations: StrictNat,
});
export type MutationUniquenessTotals = typeof MutationUniquenessTotals.Type;

export const MutationUniquenessVerdict = St({
  schemaVersion: L(MUTATION_UNIQUENESS_SCHEMA_VERSION),
  accepted: B,
  totals: MutationUniquenessTotals,
  faults: A(VerifiedFaultRecord),
  proofs: A(VerifiedProofRecord),
  seamMutations: A(VerifiedSeamMutationRecord),
  violations: A(MutationUniquenessFinding),
  inputDigest: H,
  sourcesDigest: H,
  verdictDigest: H,
});
export type MutationUniquenessVerdict = typeof MutationUniquenessVerdict.Type;

export const sortedUnique = (items: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...items]), Order.String);
