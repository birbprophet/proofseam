import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { digestOf, strictlySortedStrings } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { WellFormedString as NE } from "./text.ts";

export const CONTRACT_ANCHOR_SCHEMA_VERSION = "contract-anchor/1";
export const ANCHOR_RESULT_SCHEMA_VERSION = "contract-anchor-result/1";

export const AnchorProofMode = S.Literal("rfl");
export type AnchorProofMode = typeof AnchorProofMode.Type;

export const AnchorRefusalReason = S.Literals([
  "anchor-module-mismatch",
  "anchor-not-verified",
  "guarantee-hash-mismatch",
  "guarantee-symbol-mismatch",
  "invalid-anchor",
  "invalid-candidate",
  "proof-mode-mismatch",
  "target-symbol-mismatch",
]);
export type AnchorRefusalReason = typeof AnchorRefusalReason.Type;

export const guaranteeStatementHash = (statement: string): Sha256Digest =>
  digestOf("contract-guarantee/1", [statement]);

export const guaranteeHashesMatch: {
  (observed: unknown): (expected: unknown) => boolean;
  (expected: unknown, observed: unknown): boolean;
} = dual(
  2,
  (expected: unknown, observed: unknown): boolean =>
    S.is(Sha256Digest)(expected) &&
    S.is(Sha256Digest)(observed) &&
    expected === observed
);

const AnchorShape = S.Struct({
  schemaVersion: S.Literal(CONTRACT_ANCHOR_SCHEMA_VERSION),
  anchorModule: NE,
  guaranteeSymbol: NE,
  targetSymbol: NE,
  guaranteeHash: Sha256Digest,
  proofMode: AnchorProofMode,
  anchorDigest: Sha256Digest,
});

export type ContractAnchorInput = Omit<
  typeof AnchorShape.Type,
  "schemaVersion" | "anchorDigest"
>;

export const contractAnchorDigest = (
  input: ContractAnchorInput
): Sha256Digest =>
  digestOf(CONTRACT_ANCHOR_SCHEMA_VERSION, [
    input.anchorModule,
    input.guaranteeSymbol,
    input.targetSymbol,
    input.guaranteeHash,
    input.proofMode,
  ]);

export const ContractAnchor = AnchorShape.check(
  S.makeFilter(
    (anchor) =>
      anchor.anchorDigest === contractAnchorDigest(anchor) ||
      "anchor digest mismatch"
  )
);
export type ContractAnchor = typeof ContractAnchor.Type;

export const makeContractAnchor = (
  input: ContractAnchorInput
): Result.Result<ContractAnchor, S.SchemaError> =>
  S.decodeResult(ContractAnchor)(
    {
      ...input,
      schemaVersion: CONTRACT_ANCHOR_SCHEMA_VERSION,
      anchorDigest: contractAnchorDigest(input),
    },
    { onExcessProperty: "error" }
  );

export const decodeContractAnchor = (
  input: unknown
): Result.Result<ContractAnchor, S.SchemaError> =>
  S.decodeUnknownResult(ContractAnchor)(input, {
    onExcessProperty: "error",
  });

export const AnchorCandidate = S.Struct({
  anchorModule: NE,
  guaranteeSymbol: NE,
  targetSymbol: NE,
  observedGuaranteeHash: Sha256Digest,
  proofMode: NE,
  anchorVerified: S.Boolean,
});
export type AnchorCandidate = typeof AnchorCandidate.Type;

export const decodeAnchorCandidate = (
  input: unknown
): Result.Result<AnchorCandidate, S.SchemaError> =>
  S.decodeUnknownResult(AnchorCandidate)(input, {
    onExcessProperty: "error",
  });

const VerifiedAnchorResultShape = S.Struct({
  schemaVersion: S.Literal(ANCHOR_RESULT_SCHEMA_VERSION),
  status: S.Literal("verified"),
  verified: S.Literal(true),
  anchorDigest: Sha256Digest,
  guaranteeHash: Sha256Digest,
  proofMode: AnchorProofMode,
  refusals: S.Tuple([]),
  resultDigest: Sha256Digest,
});

const RejectedAnchorResultShape = S.Struct({
  schemaVersion: S.Literal(ANCHOR_RESULT_SCHEMA_VERSION),
  status: S.Literal("rejected"),
  verified: S.Literal(false),
  anchorDigest: S.optionalKey(Sha256Digest),
  guaranteeHash: S.optionalKey(Sha256Digest),
  proofMode: S.optionalKey(AnchorProofMode),
  refusals: S.NonEmptyArray(AnchorRefusalReason),
  resultDigest: Sha256Digest,
});

const AnchorResultShape = S.Union([
  VerifiedAnchorResultShape,
  RejectedAnchorResultShape,
]);

type AnchorResultBody =
  | Omit<typeof VerifiedAnchorResultShape.Type, "resultDigest">
  | Omit<typeof RejectedAnchorResultShape.Type, "resultDigest">;

export const anchorResultDigest = (result: AnchorResultBody): Sha256Digest =>
  digestOf(ANCHOR_RESULT_SCHEMA_VERSION, [
    result.status,
    result.verified,
    result.anchorDigest ?? null,
    result.guaranteeHash ?? null,
    result.proofMode ?? null,
    result.refusals,
  ]);

export const AnchorVerificationResult = AnchorResultShape.check(
  S.makeFilter((result) => {
    if (
      result.status === "rejected" &&
      !strictlySortedStrings(result.refusals)
    ) {
      return "non-canonical anchor refusals";
    }
    return (
      result.resultDigest === anchorResultDigest(result) ||
      "anchor result digest mismatch"
    );
  })
);
export type AnchorVerificationResult = typeof AnchorVerificationResult.Type;

export const decodeAnchorVerificationResult = (
  input: unknown
): Result.Result<AnchorVerificationResult, S.SchemaError> =>
  S.decodeUnknownResult(AnchorVerificationResult)(input, {
    onExcessProperty: "error",
  });

const sealResult = (body: AnchorResultBody): AnchorVerificationResult => ({
  ...body,
  resultDigest: anchorResultDigest(body),
});

const canonicalRefusals = (
  reasons: ReadonlyArray<AnchorRefusalReason>
): readonly [AnchorRefusalReason, ...Array<AnchorRefusalReason>] => {
  const sorted = Arr.dedupe(Arr.sort(reasons, Order.String));
  const [first, ...rest] = sorted;
  return first === undefined ? ["invalid-candidate"] : [first, ...rest];
};

const collectCandidateRefusals = (
  anchor: ContractAnchor,
  candidate: AnchorCandidate
): Array<AnchorRefusalReason> => {
  const reasons: Array<AnchorRefusalReason> = [];
  if (candidate.anchorModule !== anchor.anchorModule)
    reasons.push("anchor-module-mismatch");
  if (candidate.guaranteeSymbol !== anchor.guaranteeSymbol)
    reasons.push("guarantee-symbol-mismatch");
  if (candidate.targetSymbol !== anchor.targetSymbol)
    reasons.push("target-symbol-mismatch");
  if (
    !guaranteeHashesMatch(anchor.guaranteeHash, candidate.observedGuaranteeHash)
  )
    reasons.push("guarantee-hash-mismatch");
  if (candidate.proofMode !== anchor.proofMode)
    reasons.push("proof-mode-mismatch");
  if (!candidate.anchorVerified) reasons.push("anchor-not-verified");
  return reasons;
};

export const verifyContractAnchor: {
  (candidateInput: unknown): (anchorInput: unknown) => AnchorVerificationResult;
  (anchorInput: unknown, candidateInput: unknown): AnchorVerificationResult;
} = dual(
  2,
  (anchorInput: unknown, candidateInput: unknown): AnchorVerificationResult => {
    const decodedAnchor = decodeContractAnchor(anchorInput);
    const decodedCandidate = decodeAnchorCandidate(candidateInput);
    if (Result.isFailure(decodedAnchor)) {
      const reasons: Array<AnchorRefusalReason> = Result.isFailure(
        decodedCandidate
      )
        ? ["invalid-anchor", "invalid-candidate"]
        : ["invalid-anchor"];
      return sealResult({
        schemaVersion: ANCHOR_RESULT_SCHEMA_VERSION,
        status: "rejected",
        verified: false,
        refusals: canonicalRefusals(reasons),
      });
    }
    const anchor = decodedAnchor.success;
    if (Result.isFailure(decodedCandidate)) {
      return sealResult({
        schemaVersion: ANCHOR_RESULT_SCHEMA_VERSION,
        status: "rejected",
        verified: false,
        anchorDigest: anchor.anchorDigest,
        guaranteeHash: anchor.guaranteeHash,
        proofMode: anchor.proofMode,
        refusals: ["invalid-candidate"],
      });
    }
    const reasons = collectCandidateRefusals(anchor, decodedCandidate.success);
    if (reasons.length > 0) {
      return sealResult({
        schemaVersion: ANCHOR_RESULT_SCHEMA_VERSION,
        status: "rejected",
        verified: false,
        anchorDigest: anchor.anchorDigest,
        guaranteeHash: anchor.guaranteeHash,
        proofMode: anchor.proofMode,
        refusals: canonicalRefusals(reasons),
      });
    }
    return sealResult({
      schemaVersion: ANCHOR_RESULT_SCHEMA_VERSION,
      status: "verified",
      verified: true,
      anchorDigest: anchor.anchorDigest,
      guaranteeHash: anchor.guaranteeHash,
      proofMode: anchor.proofMode,
      refusals: [],
    });
  }
);
