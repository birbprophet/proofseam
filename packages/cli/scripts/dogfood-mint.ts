import type * as C from "@proofseam/core/contract";
import {
  type MintedAntiTheaterReceipt,
  verifyMintedAntiTheaterReceipt,
} from "@proofseam/core/verifier/anti-theater-mint";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";

export interface MintBinding {
  readonly moduleName: string;
  readonly target: string;
  readonly theorem: string;
  readonly entry: string;
  readonly seed: number;
  readonly artifactPath: string;
}

export const MINT_BINDINGS: ReadonlyArray<MintBinding> = [
  {
    moduleName: "proofseam.tsconformance",
    target: "Proofseam.TSConformance.replay",
    theorem: "Proofseam.TSConformance.replay_sound",
    entry: "Proofseam.TSConformance.vectors",
    seed: 61,
    artifactPath: "packages/core/test/verifier/lean-ts-conformance.jsonl",
  },
  {
    moduleName: "proofseam.kcheck.conformance",
    target: "Proofseam.KCheck.Conformance.permits",
    theorem: "Proofseam.KCheck.Conformance.permits_iff",
    entry: "Proofseam.KCheck.Conformance.vectors",
    seed: 61,
    artifactPath: "rust/proofseam-kcheck/vectors/conformance.ndjson",
  },
];

export interface MintAttribution {
  readonly binding: MintBinding;
  readonly artifactDigest: C.Sha256Digest;
  readonly kernel: ReadonlyArray<C.VerificationReceipt>;
}

export const bindMint = ({
  binding,
  artifactDigest,
  kernel,
  minted,
}: MintAttribution & {
  readonly minted: MintedAntiTheaterReceipt;
}): Result.Result<MintedAntiTheaterReceipt, string> => {
  const refuse = (reason: string) =>
    Result.fail(`${binding.moduleName}: ${reason}`);
  if (
    minted.moduleName !== binding.moduleName ||
    minted.target !== binding.target ||
    minted.theorem !== binding.theorem ||
    minted.entry !== binding.entry ||
    minted.seed !== binding.seed
  )
    return refuse("mint does not match its binding");
  const receipts = Arr.filter(
    kernel,
    (r) => r.moduleName === binding.moduleName
  );
  if (receipts.length !== 1)
    return refuse(`expected 1 kernel receipt, got ${String(receipts.length)}`);
  if (receipts[0]?.specHash !== minted.specHash)
    return refuse("mint spec hash differs from the kernel receipt");
  if (receipts[0].policy?.policyDigest !== minted.policyDigest)
    return refuse("mint policy differs from the kernel receipt");
  if (minted.assay.emission?.artifactDigest !== artifactDigest)
    return refuse("mint artifact differs from the committed artifact");
  return Result.succeed(minted);
};

export const attributeMint = (
  input: MintAttribution & { readonly minted: unknown }
): Result.Result<MintedAntiTheaterReceipt, string> => {
  const verified = verifyMintedAntiTheaterReceipt(input.minted);
  return Result.isFailure(verified)
    ? Result.fail(`${input.binding.moduleName}: ${verified.failure}`)
    : bindMint({ ...input, minted: verified.success });
};
