import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as S from "effect/Schema";

import { Sha256Digest, sha256Digest } from "./merkle.ts";
import { WellFormedString, WellFormedText } from "./text.ts";

const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));

export const TranscriptEventSource = S.Literals([
  "untrusted-ai",
  "kernel-verified",
  "human-acknowledged",
]);
export type TranscriptEventSource = typeof TranscriptEventSource.Type;

export const TranscriptHumanVerdict = S.Literals(["intended", "regression"]);
export type TranscriptHumanVerdict = typeof TranscriptHumanVerdict.Type;

export const TranscriptClaimStatus = S.Literals([
  "unverified",
  "inconclusive",
  "proven",
  "refuted",
]);
export type TranscriptClaimStatus = typeof TranscriptClaimStatus.Type;

const witnessFields = {
  claimHash: WellFormedString,
  input: WellFormedText,
  beforeOutcome: WellFormedText,
  afterOutcome: WellFormedText,
  verdict: TranscriptHumanVerdict,
};

export const TranscriptWitnessRecord = S.Struct(witnessFields);
export type TranscriptWitnessRecord = typeof TranscriptWitnessRecord.Type;

export const TranscriptEvent = S.Struct({
  ...witnessFields,
  source: TranscriptEventSource,
  status: TranscriptClaimStatus,
});
export type TranscriptEvent = typeof TranscriptEvent.Type;

export const stripUntrusted = (
  events: ReadonlyArray<TranscriptEvent>
): ReadonlyArray<TranscriptEvent> =>
  Arr.filter(events, (e) => e.source !== "untrusted-ai");

export const projectStatus: {
  (
    claimHash: string
  ): (events: ReadonlyArray<TranscriptEvent>) => TranscriptClaimStatus;
  (
    events: ReadonlyArray<TranscriptEvent>,
    claimHash: string
  ): TranscriptClaimStatus;
} = dual(
  2,
  (
    events: ReadonlyArray<TranscriptEvent>,
    claimHash: string
  ): TranscriptClaimStatus =>
    Arr.reduce<TranscriptEvent, TranscriptClaimStatus>(
      stripUntrusted(events),
      "unverified",
      (status, e) =>
        e.source === "kernel-verified" && e.claimHash === claimHash
          ? e.status
          : status
    )
);

const toWitnessRecord = (e: TranscriptEvent): TranscriptWitnessRecord => ({
  claimHash: e.claimHash,
  input: e.input,
  beforeOutcome: e.beforeOutcome,
  afterOutcome: e.afterOutcome,
  verdict: e.verdict,
});

export const acknowledgedWitnesses = (
  events: ReadonlyArray<TranscriptEvent>
): ReadonlyArray<TranscriptWitnessRecord> =>
  Arr.map(
    Arr.filter(
      stripUntrusted(events),
      (e) => e.source === "human-acknowledged"
    ),
    toWitnessRecord
  );

export const lengthFrame: {
  (rest: string): (s: string) => string;
  (s: string, rest: string): string;
} = dual(
  2,
  (s: string, rest: string): string =>
    `${String(Array.from(s).length)}_${s}${rest}`
);

export const encodeTranscriptEvent = (e: TranscriptEvent): string =>
  Arr.reduceRight(
    [
      e.source,
      e.claimHash,
      e.status,
      e.input,
      e.beforeOutcome,
      e.afterOutcome,
      e.verdict,
    ],
    "",
    (rest, part) => lengthFrame(part, rest)
  );

export type TranscriptChainHash = (previous: string, encoded: string) => string;

export const chainHashes: {
  (
    link: TranscriptChainHash,
    init: string
  ): (events: ReadonlyArray<TranscriptEvent>) => ReadonlyArray<string>;
  (
    events: ReadonlyArray<TranscriptEvent>,
    link: TranscriptChainHash,
    init: string
  ): ReadonlyArray<string>;
} = dual(
  3,
  (
    events: ReadonlyArray<TranscriptEvent>,
    link: TranscriptChainHash,
    init: string
  ): ReadonlyArray<string> => {
    const out: Array<string> = [];
    let previous = init;
    for (const e of events) {
      previous = link(previous, encodeTranscriptEvent(e));
      out.push(previous);
    }
    return out;
  }
);

export const encodeTranscript = (
  events: ReadonlyArray<TranscriptEvent>
): ReadonlyArray<string> => chainHashes(events, lengthFrame, "");

export const TRANSCRIPT_GENESIS: Sha256Digest = sha256Digest(
  "proofseam:witness-transcript/1"
);

const entryDigest = (prevHash: string, payloadHash: string): Sha256Digest =>
  sha256Digest(lengthFrame(prevHash, payloadHash));

export const transcriptLinkHash: {
  (encoded: string): (previous: string) => string;
  (previous: string, encoded: string): string;
} = dual(2, (previous: string, encoded: string): string =>
  entryDigest(previous, sha256Digest(encoded))
);

export const TranscriptChainEntry = S.Struct({
  event: TranscriptEvent,
  prevHash: Sha256Digest,
  payloadHash: Sha256Digest,
  entryHash: Sha256Digest,
});
export type TranscriptChainEntry = typeof TranscriptChainEntry.Type;

export const WitnessTranscript = S.Struct({
  claimHash: WellFormedString,
  entries: S.Array(TranscriptChainEntry),
  headHash: Sha256Digest,
});
export type WitnessTranscript = typeof WitnessTranscript.Type;

export const decodeWitnessTranscript = (input: unknown) =>
  S.decodeUnknownResult(WitnessTranscript)(input, {
    onExcessProperty: "error",
  });

export const sealWitnessTranscript = (seal: {
  readonly claimHash: string;
  readonly events: ReadonlyArray<TranscriptEvent>;
  readonly genesis?: Sha256Digest;
}): WitnessTranscript => {
  const entries: Array<TranscriptChainEntry> = [];
  let prevHash = seal.genesis ?? TRANSCRIPT_GENESIS;
  for (const event of seal.events) {
    const payloadHash = sha256Digest(encodeTranscriptEvent(event));
    const entryHash = entryDigest(prevHash, payloadHash);
    entries.push({ event, prevHash, payloadHash, entryHash });
    prevHash = entryHash;
  }
  return { claimHash: seal.claimHash, entries, headHash: prevHash };
};

const CHECKS = [
  "non-empty",
  "genesis-link",
  "payload-integrity",
  "entry-integrity",
  "chain-continuity",
  "head-anchor",
  "kernel-proven",
] as const;
export const TRANSCRIPT_CHECKS = CHECKS;
export const TranscriptCheckId = S.Literals(CHECKS);
export type TranscriptCheckId = typeof TranscriptCheckId.Type;

export const TranscriptCheckResult = S.Struct({
  check: TranscriptCheckId,
  passed: S.Boolean,
  reason: S.String,
});
export type TranscriptCheckResult = typeof TranscriptCheckResult.Type;

export const TranscriptRefusal = S.Struct({
  check: TranscriptCheckId,
  reason: S.String,
});
export type TranscriptRefusal = typeof TranscriptRefusal.Type;

export const TranscriptVerdict = S.Struct({
  accepted: S.Boolean,
  status: TranscriptClaimStatus,
  validPrefix: Nat,
  refusals: S.Array(TranscriptRefusal),
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.refusals.length === 0) &&
    (!v.accepted || v.status === "proven")
      ? undefined
      : "accepted iff no refusals and accepted implies proven"
  )
);
export type TranscriptVerdict = typeof TranscriptVerdict.Type;

const badIndices = (
  entries: ReadonlyArray<TranscriptChainEntry>,
  ok: (e: TranscriptChainEntry, i: number) => boolean
): ReadonlyArray<number> =>
  Arr.flatMap(entries, (e, i) => (ok(e, i) ? [] : [i]));

const indexFailure = (
  label: string,
  bad: ReadonlyArray<number>
): string | undefined =>
  bad.length === 0
    ? undefined
    : `${label} at ${Arr.join(
        Arr.map(bad, (i) => `${i}`),
        ","
      )}`;

const payloadOk = (e: TranscriptChainEntry) =>
  e.payloadHash === sha256Digest(encodeTranscriptEvent(e.event));
const entryOk = (e: TranscriptChainEntry) =>
  e.entryHash === entryDigest(e.prevHash, e.payloadHash);
const linkOk =
  (entries: ReadonlyArray<TranscriptChainEntry>) =>
  (e: TranscriptChainEntry, i: number) =>
    i === 0 ? true : e.prevHash === entries[i - 1]?.entryHash;

const failures = {
  "non-empty": (t) =>
    t.entries.length > 0 ? undefined : "empty transcript chain",
  "genesis-link": (t, genesis) => {
    const first = t.entries[0];
    return first === undefined || first.prevHash === genesis
      ? undefined
      : "first entry does not link to genesis";
  },
  "payload-integrity": (t) =>
    indexFailure("payload hash mismatch", badIndices(t.entries, payloadOk)),
  "entry-integrity": (t) =>
    indexFailure("entry hash mismatch", badIndices(t.entries, entryOk)),
  "chain-continuity": (t) =>
    indexFailure("broken link", badIndices(t.entries, linkOk(t.entries))),
  "head-anchor": (t, genesis) =>
    t.headHash === (t.entries.at(-1)?.entryHash ?? genesis)
      ? undefined
      : "head hash does not anchor last entry",
  "kernel-proven": (t) => {
    if (t.entries.length === 0) return undefined;
    const status = projectStatus(
      Arr.map(t.entries, (e) => e.event),
      t.claimHash
    );
    return status === "proven" ? undefined : `trusted status ${status}`;
  },
} satisfies Record<
  TranscriptCheckId,
  (t: WitnessTranscript, genesis: Sha256Digest) => string | undefined
>;

export const evaluateTranscriptChecks: {
  (
    genesis?: Sha256Digest
  ): (transcript: WitnessTranscript) => ReadonlyArray<TranscriptCheckResult>;
  (
    transcript: WitnessTranscript,
    genesis?: Sha256Digest
  ): ReadonlyArray<TranscriptCheckResult>;
} = dual(
  (args) =>
    args.length >= 1 && typeof args[0] !== "string" && args[0] !== undefined,
  (
    transcript: WitnessTranscript,
    genesis: Sha256Digest = TRANSCRIPT_GENESIS
  ): ReadonlyArray<TranscriptCheckResult> =>
    Arr.map(CHECKS, (check) => {
      const reason = failures[check](transcript, genesis);
      return reason === undefined
        ? { check, passed: true, reason: "ok" }
        : { check, passed: false, reason };
    })
);

export const transcriptValidPrefix: {
  (
    genesis?: Sha256Digest
  ): (entries: ReadonlyArray<TranscriptChainEntry>) => number;
  (
    entries: ReadonlyArray<TranscriptChainEntry>,
    genesis?: Sha256Digest
  ): number;
} = dual(
  (args) =>
    args.length >= 1 && typeof args[0] !== "string" && args[0] !== undefined,
  (
    entries: ReadonlyArray<TranscriptChainEntry>,
    genesis: Sha256Digest = TRANSCRIPT_GENESIS
  ): number => {
    const link = linkOk(entries);
    let n = 0;
    for (const e of entries) {
      const anchored = n === 0 ? e.prevHash === genesis : link(e, n);
      if (!(anchored && payloadOk(e) && entryOk(e))) break;
      n += 1;
    }
    return n;
  }
);

export const verifyWitnessTranscript: {
  (
    genesis?: Sha256Digest
  ): (transcript: WitnessTranscript) => TranscriptVerdict;
  (transcript: WitnessTranscript, genesis?: Sha256Digest): TranscriptVerdict;
} = dual(
  (args) =>
    args.length >= 1 && typeof args[0] !== "string" && args[0] !== undefined,
  (
    transcript: WitnessTranscript,
    genesis: Sha256Digest = TRANSCRIPT_GENESIS
  ): TranscriptVerdict => {
    const refusals = Arr.map(
      Arr.filter(
        evaluateTranscriptChecks(transcript, genesis),
        (c) => !c.passed
      ),
      (c) => ({ check: c.check, reason: c.reason })
    );
    const intact = !Arr.some(
      refusals,
      (r) => r.check !== "kernel-proven" && r.check !== "non-empty"
    );
    return {
      accepted: refusals.length === 0,
      status: intact
        ? projectStatus(
            Arr.map(transcript.entries, (e) => e.event),
            transcript.claimHash
          )
        : "unverified",
      validPrefix: transcriptValidPrefix(transcript.entries, genesis),
      refusals,
    };
  }
);
