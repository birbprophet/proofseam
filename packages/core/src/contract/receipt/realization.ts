import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  Sha256Digest as H,
  WellFormedString as NE,
  digestOf,
  kit,
  strict,
  strictlySortedStrings,
} from "../text.ts";
import { CaseId } from "./verification.ts";

const { Struct: St, Array: A, makeFilter: F } = S;
const { Literals: Lit, Literal: L, Boolean: B } = S;
const { sortBy, uniqueBy } = kit;
export const TheoremSignature = St({
  name: NE,
  statementHash: NE,
  statement: NE,
  allowedAxioms: A(NE),
});
export type TheoremSignature = typeof TheoremSignature.Type;
export const RealizationKind = Lit(["schema-vectors", "no-std-rust"]);
export type RealizationKind = typeof RealizationKind.Type;
export const ConformanceVector = St({
  caseId: CaseId,
  inputJson: NE,
  expectedJson: NE,
});
export type ConformanceVector = typeof ConformanceVector.Type;
export const conformanceVectorDigest = (v: ConformanceVector) =>
  digestOf("differential-vector/1", [v.caseId, v.inputJson, v.expectedJson]);
export const differentialVectorsDigest = (
  vs: ReadonlyArray<ConformanceVector>
) =>
  digestOf("differential-vectors/1", [
    Arr.map(
      sortBy(vs, (v) => v.caseId),
      (v) => [v.caseId, conformanceVectorDigest(v)]
    ),
  ]);
export const checkedDifferentialVectorsDigest = (
  vs: ReadonlyArray<ConformanceVector>
): Result.Result<H, "empty-vectors" | "duplicate-case-id"> => {
  if (vs.length === 0) return Result.fail("empty-vectors");
  return uniqueBy(vs, (v) => v.caseId)
    ? Result.succeed(differentialVectorsDigest(vs))
    : Result.fail("duplicate-case-id");
};
export const RealizedArtifact = St({
  moduleName: NE,
  specHash: NE,
  kind: RealizationKind,
  relativePath: NE,
  contentHash: NE,
  vectors: A(ConformanceVector),
});
export type RealizedArtifact = typeof RealizedArtifact.Type;
export const STANDARD_KERNEL_AXIOMS = [
  "Classical.choice",
  "Quot.sound",
  "propext",
] as const;
export const KernelAxiom = Lit(STANDARD_KERNEL_AXIOMS);
export type KernelAxiom = typeof KernelAxiom.Type;
type EvidenceBody = Omit<RealizationEvidenceBinding, "evidenceDigest">;
const computeEvidenceDigest = (b: EvidenceBody) =>
  digestOf("rust-equiv-evidence/1", [
    b.schemaVersion,
    b.moduleName,
    b.kind,
    b.artifactDigest,
    b.extractionDigest,
    b.theoremDigest,
    b.vectorsDigest,
    b.specHash,
    b.toolchain,
    b.wasmChecked,
    b.axioms,
  ]);
export const RealizationEvidenceBinding = St({
  schemaVersion: L("rust-equiv-evidence/1"),
  moduleName: NE,
  kind: RealizationKind,
  artifactDigest: H,
  extractionDigest: H,
  theoremDigest: H,
  vectorsDigest: H,
  specHash: H,
  toolchain: NE,
  wasmChecked: B,
  axioms: A(KernelAxiom),
  evidenceDigest: H,
}).check(
  F((b) =>
    !strictlySortedStrings(b.axioms)
      ? "non-canonical kernel axioms"
      : b.evidenceDigest === computeEvidenceDigest(b) ||
        "evidence digest mismatch"
  )
);
export type RealizationEvidenceBinding = typeof RealizationEvidenceBinding.Type;
const EVIDENCE_PREFIX = "proofseam:rust-equiv/1:";
const evidenceJson = S.fromJsonString(RealizationEvidenceBinding);
const encodeEvidence = S.encodeSync(evidenceJson);
export const parseRealizationEvidence = (
  raw: string
): Result.Result<
  RealizationEvidenceBinding,
  "malformed-evidence" | "non-canonical-evidence" | S.SchemaError
> => {
  if (!Str.startsWith(EVIDENCE_PREFIX)(raw))
    return Result.fail("malformed-evidence");
  const decoded = S.decodeResult(evidenceJson)(
    Str.slice(EVIDENCE_PREFIX.length)(raw),
    strict
  );
  if (Result.isFailure(decoded)) return decoded;
  return raw === `${EVIDENCE_PREFIX}${encodeEvidence(decoded.success)}`
    ? decoded
    : Result.fail("non-canonical-evidence");
};
