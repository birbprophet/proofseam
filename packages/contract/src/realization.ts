import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { digestOf, strictlySortedStrings } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { WellFormedString } from "./text.ts";

export const CaseId = WellFormedString.pipe(Schema.brand("CaseId"));
export type CaseId = typeof CaseId.Type;

export const RealizationKind = Schema.Literals([
  "schema-vectors",
  "no-std-rust",
]);
export type RealizationKind = typeof RealizationKind.Type;

export const ConformanceVector = Schema.Struct({
  caseId: CaseId,
  inputJson: WellFormedString,
  expectedJson: WellFormedString,
});
export type ConformanceVector = typeof ConformanceVector.Type;

export const conformanceVectorDigest = (v: ConformanceVector): Sha256Digest =>
  digestOf("differential-vector/1", [v.caseId, v.inputJson, v.expectedJson]);

const vectorOrder: Order.Order<ConformanceVector> = Order.mapInput(
  Order.String,
  (v: ConformanceVector) => v.caseId
);

export const differentialVectorsDigest = (
  vectors: ReadonlyArray<ConformanceVector>
): Sha256Digest =>
  digestOf("differential-vectors/1", [
    Arr.map(Arr.sort(vectors, vectorOrder), (v) => [
      v.caseId,
      conformanceVectorDigest(v),
    ]),
  ]);

export const checkedDifferentialVectorsDigest = (
  vectors: ReadonlyArray<ConformanceVector>
): Result.Result<Sha256Digest, "empty-vectors" | "duplicate-case-id"> => {
  if (vectors.length === 0) return Result.fail("empty-vectors");
  const ids = Arr.map(vectors, (v) => v.caseId);
  if (new Set(ids).size !== ids.length) return Result.fail("duplicate-case-id");
  return Result.succeed(differentialVectorsDigest(vectors));
};

export const RealizedArtifact = Schema.Struct({
  moduleName: WellFormedString,
  specHash: WellFormedString,
  kind: RealizationKind,
  relativePath: WellFormedString,
  contentHash: WellFormedString,
  vectors: Schema.Array(ConformanceVector),
});
export type RealizedArtifact = typeof RealizedArtifact.Type;

export const STANDARD_KERNEL_AXIOMS = [
  "Classical.choice",
  "Quot.sound",
  "propext",
] as const;

export const KernelAxiom = Schema.Literals(STANDARD_KERNEL_AXIOMS);
export type KernelAxiom = typeof KernelAxiom.Type;

type EvidenceBody = Omit<RealizationEvidenceBinding, "evidenceDigest">;

const computeEvidenceDigest = (b: EvidenceBody): Sha256Digest =>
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

export const RealizationEvidenceBinding = Schema.Struct({
  schemaVersion: Schema.Literal("rust-equiv-evidence/1"),
  moduleName: WellFormedString,
  kind: RealizationKind,
  artifactDigest: Sha256Digest,
  extractionDigest: Sha256Digest,
  theoremDigest: Sha256Digest,
  vectorsDigest: Sha256Digest,
  specHash: Sha256Digest,
  toolchain: WellFormedString,
  wasmChecked: Schema.Boolean,
  axioms: Schema.Array(KernelAxiom),
  evidenceDigest: Sha256Digest,
}).check(
  Schema.makeFilter((b) => {
    if (!strictlySortedStrings(b.axioms)) return "non-canonical kernel axioms";
    return (
      b.evidenceDigest === computeEvidenceDigest(b) ||
      "evidence digest mismatch"
    );
  })
);
export type RealizationEvidenceBinding = typeof RealizationEvidenceBinding.Type;

const EVIDENCE_PREFIX = "proofseam:rust-equiv/1:";
const evidenceJson = Schema.fromJsonString(RealizationEvidenceBinding);
const encodeEvidence = Schema.encodeSync(evidenceJson);

export const parseRealizationEvidence = (
  raw: string
): Result.Result<
  RealizationEvidenceBinding,
  "malformed-evidence" | "non-canonical-evidence" | Schema.SchemaError
> => {
  if (!Str.startsWith(EVIDENCE_PREFIX)(raw))
    return Result.fail("malformed-evidence");
  const payload = Str.slice(EVIDENCE_PREFIX.length)(raw);
  const decoded = Schema.decodeResult(evidenceJson)(payload, {
    onExcessProperty: "error",
  });
  if (Result.isFailure(decoded)) return decoded;
  const canonical = `${EVIDENCE_PREFIX}${encodeEvidence(decoded.success)}`;
  return raw === canonical ? decoded : Result.fail("non-canonical-evidence");
};
