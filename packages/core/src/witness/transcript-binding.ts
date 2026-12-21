import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";

const strict = { onExcessProperty: "error" } as const;

export const WitnessBindingSource = S.Literals([
  "human-acknowledged",
  "kernel-verified",
  "untrusted-ai",
  "untrusted-proposal",
  "prose-mention",
  "diagnostic-audit",
]);
export type WitnessBindingSource = typeof WitnessBindingSource.Type;
export const WitnessHumanVerdict = S.Literals(["intended", "bug"]);
export type WitnessHumanVerdict = typeof WitnessHumanVerdict.Type;

export const SpecDriftWitnessEvidence = S.Struct({
  baseSpecHash: C.Sha256Digest,
  headSpecHash: C.Sha256Digest,
  subject: C.WellFormedString,
  obligation: C.WellFormedString,
  concreteInput: C.WellFormedText,
  baseOutcome: C.WellFormedText,
  headOutcome: C.WellFormedText,
  source: WitnessBindingSource,
  humanVerdict: WitnessHumanVerdict,
});
export type SpecDriftWitnessEvidence = typeof SpecDriftWitnessEvidence.Type;
export const WitnessReplayAttestation = S.Struct({
  source: WitnessBindingSource,
  status: C.TranscriptClaimStatus,
});
export type WitnessReplayAttestation = typeof WitnessReplayAttestation.Type;
export interface WitnessTranscriptBindingInput {
  readonly evidence: SpecDriftWitnessEvidence;
  readonly replay: WitnessReplayAttestation;
}

const frameParts = (parts: ReadonlyArray<string>): string =>
  Arr.reduceRight(parts, "", (rest, part) => C.lengthFrame(part, rest));

export const witnessObligationHash = (
  evidence: Pick<
    SpecDriftWitnessEvidence,
    "baseSpecHash" | "headSpecHash" | "subject" | "obligation"
  >
): C.Sha256Digest =>
  C.sha256Digest(
    frameParts([
      "proofseam:spec-drift-obligation/1",
      evidence.baseSpecHash,
      evidence.headSpecHash,
      evidence.subject,
      evidence.obligation,
    ])
  );

export const witnessHumanTranscriptVerdict = (
  verdict: WitnessHumanVerdict
): C.TranscriptHumanVerdict => (verdict === "bug" ? "regression" : "intended");
const trustedEventSource = (
  source: WitnessBindingSource,
  trusted: "human-acknowledged" | "kernel-verified"
): C.TranscriptEventSource => (source === trusted ? trusted : "untrusted-ai");

export const projectWitnessTranscriptEvent = (
  evidence: SpecDriftWitnessEvidence
): C.TranscriptEvent => ({
  claimHash: witnessObligationHash(evidence),
  input: evidence.concreteInput,
  beforeOutcome: evidence.baseOutcome,
  afterOutcome: evidence.headOutcome,
  verdict: witnessHumanTranscriptVerdict(evidence.humanVerdict),
  source: trustedEventSource(evidence.source, "human-acknowledged"),
  status: "unverified",
});
export const projectWitnessReplayEvent = (
  input: WitnessTranscriptBindingInput
): C.TranscriptEvent => ({
  ...projectWitnessTranscriptEvent(input.evidence),
  source: trustedEventSource(input.replay.source, "kernel-verified"),
  status:
    input.replay.source === "kernel-verified"
      ? input.replay.status
      : "unverified",
});
export const projectWitnessTranscript = (
  input: WitnessTranscriptBindingInput
): C.WitnessTranscript =>
  C.sealWitnessTranscript({
    claimHash: witnessObligationHash(input.evidence),
    events: [
      projectWitnessTranscriptEvent(input.evidence),
      projectWitnessReplayEvent(input),
    ],
  });

export const WitnessTranscriptBinding = S.Struct({
  schemaVersion: S.Literal("witness-transcript-binding/1"),
  evidence: SpecDriftWitnessEvidence,
  replay: WitnessReplayAttestation,
  claimHash: C.Sha256Digest,
  transcript: C.WitnessTranscript,
});
export type WitnessTranscriptBinding = typeof WitnessTranscriptBinding.Type;

const entryKey = (entry: C.TranscriptChainEntry): string =>
  frameParts([
    C.encodeTranscriptEvent(entry.event),
    entry.prevHash,
    entry.payloadHash,
    entry.entryHash,
  ]);
const transcriptKey = (transcript: C.WitnessTranscript): string =>
  frameParts([
    transcript.claimHash,
    transcript.headHash,
    String(transcript.entries.length),
    ...Arr.map(transcript.entries, entryKey),
  ]);

export const decodeWitnessTranscriptBinding = (input: unknown) =>
  S.decodeUnknownResult(WitnessTranscriptBinding)(input, strict);
export const bindWitnessTranscript = (
  input: WitnessTranscriptBindingInput
): WitnessTranscriptBinding => ({
  schemaVersion: "witness-transcript-binding/1",
  evidence: { ...input.evidence },
  replay: { ...input.replay },
  claimHash: witnessObligationHash(input.evidence),
  transcript: projectWitnessTranscript(input),
});

export type WitnessTranscriptBindingCheckId =
  | "binding-schema"
  | "obligation-binding"
  | "event-projection"
  | "acknowledgement-source"
  | "replay-source"
  | "decision-binding"
  | "transcript-chain";
export interface WitnessTranscriptBindingRefusal {
  readonly check: WitnessTranscriptBindingCheckId;
  readonly reason: string;
}
export interface WitnessTranscriptBindingVerdict {
  readonly accepted: boolean;
  readonly refusals: ReadonlyArray<WitnessTranscriptBindingRefusal>;
  readonly transcript?: C.TranscriptVerdict | undefined;
}

export const verifyWitnessTranscriptBinding = (
  input: unknown
): WitnessTranscriptBindingVerdict => {
  const decoded = decodeWitnessTranscriptBinding(input);
  if (decoded._tag === "Failure")
    return {
      accepted: false,
      refusals: [
        { check: "binding-schema", reason: "binding does not match schema" },
      ],
    };
  const binding = decoded.success;
  const refusals: Array<WitnessTranscriptBindingRefusal> = [];
  const add = (check: WitnessTranscriptBindingCheckId, reason: string) => {
    refusals.push({ check, reason });
  };
  if (binding.claimHash !== witnessObligationHash(binding.evidence))
    add("obligation-binding", "claim hash does not bind the obligation");
  const projected = projectWitnessTranscript(binding);
  if (transcriptKey(binding.transcript) !== transcriptKey(projected))
    add("event-projection", "transcript is not the deterministic projection");
  if (binding.evidence.source !== "human-acknowledged")
    add("acknowledgement-source", "witness is not human-acknowledged");
  if (binding.replay.source !== "kernel-verified")
    add("replay-source", "replay is not kernel-verified");
  const events = Arr.map(binding.transcript.entries, (entry) => entry.event);
  const expectedVerdict = witnessHumanTranscriptVerdict(
    binding.evidence.humanVerdict
  );
  const hasDecision = Arr.some(
    C.acknowledgedWitnesses(events),
    (witness) =>
      witness.claimHash === binding.claimHash &&
      witness.input === binding.evidence.concreteInput &&
      witness.beforeOutcome === binding.evidence.baseOutcome &&
      witness.afterOutcome === binding.evidence.headOutcome &&
      witness.verdict === expectedVerdict
  );
  if (!hasDecision)
    add(
      "decision-binding",
      "human-acknowledged witness does not carry the evidence verdict"
    );
  const transcript = C.verifyWitnessTranscript(binding.transcript);
  if (!transcript.accepted)
    add("transcript-chain", "contract transcript gate rejected the chain");
  return { accepted: refusals.length === 0, refusals, transcript };
};
