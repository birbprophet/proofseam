import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const h = C.sha256Digest;
const event = (p: Partial<C.TranscriptEvent> = {}): C.TranscriptEvent => ({
  claimHash: "claim",
  input: "1",
  beforeOutcome: "a",
  afterOutcome: "b",
  verdict: "intended",
  source: "kernel-verified",
  status: "proven",
  ...p,
});
const sealed = (events: ReadonlyArray<C.TranscriptEvent>) =>
  C.sealWitnessTranscript({ claimHash: "claim", events });
const checks = (t: C.WitnessTranscript, genesis?: C.Sha256Digest) =>
  Arr.map(C.verifyWitnessTranscript(t, genesis).refusals, (r) => r.check);
const at = (
  t: C.WitnessTranscript,
  index: number,
  update: (e: C.TranscriptChainEntry) => C.TranscriptChainEntry
): C.WitnessTranscript => ({
  ...t,
  entries: Arr.map(t.entries, (e, i) => (i === index ? update(e) : e)),
});

describe("WitnessTranscript gate", () => {
  it("accepts the sealed baseline and projects acknowledged witnesses", () => {
    const t = sealed([
      event(),
      event({ source: "human-acknowledged", status: "unverified" }),
      event({ source: "untrusted-ai", status: "unverified" }),
    ]);
    const verdict = C.verifyWitnessTranscript(t);
    assert.isTrue(
      verdict.accepted &&
        verdict.status === "proven" &&
        verdict.validPrefix === 3 &&
        C.acknowledgedWitnesses(Arr.map(t.entries, (e) => e.event)).length ===
          1 &&
        C.acknowledgedWitnesses([event({ source: "untrusted-ai" })]).length ===
          0 &&
        C.stripUntrusted([event({ source: "untrusted-ai" })]).length === 0 &&
        C.lengthFrame("ab", "c") === "2_abc" &&
        C.projectStatus([event({ status: "refuted" })], "claim") ===
          "refuted" &&
        C.projectStatus(
          [event({ source: "human-acknowledged", status: "proven" })],
          "claim"
        ) === "unverified" &&
        C.projectStatus(
          [event({ source: "untrusted-ai", status: "proven" })],
          "claim"
        ) === "unverified"
    );
  });

  it("separates every integrity failure check", () => {
    const good = sealed([event(), event({ claimHash: "other" })]);
    assert.isTrue(
      checks(good).length === 0 &&
        checks(good, h("other-genesis")).includes("genesis-link") &&
        checks(sealed([])).includes("non-empty") &&
        checks(
          at(good, 0, (e) => ({
            ...e,
            event: { ...e.event, input: "tampered" },
          }))
        ).includes("payload-integrity") &&
        checks(at(good, 1, (e) => ({ ...e, entryHash: h("wrong") }))).includes(
          "entry-integrity"
        ) &&
        checks(at(good, 1, (e) => ({ ...e, prevHash: h("wrong") }))).includes(
          "chain-continuity"
        ) &&
        checks({ ...good, headHash: h("wrong") }).includes("head-anchor") &&
        checks(sealed([event({ status: "unverified" })])).includes(
          "kernel-proven"
        )
    );
  });

  it("decodes strictly and enforces verdict consistency", () => {
    const good = sealed([event()]);
    const base = {
      status: "unverified" as const,
      validPrefix: 1,
      refusals: [],
    };
    assert.isTrue(
      S.is(C.WitnessTranscript)(good) &&
        Result.isFailure(C.decodeWitnessTranscript({ ...good, extra: 1 })) &&
        !S.is(C.WitnessTranscript)({
          ...good,
          entries: [
            { ...good.entries[0], event: { ...event(), input: "\uD800" } },
          ],
        }) &&
        !S.is(C.TranscriptVerdict)({ ...base, accepted: true }) &&
        !S.is(C.TranscriptVerdict)({ ...base, accepted: false }) &&
        S.is(C.TranscriptVerdict)({
          ...base,
          accepted: true,
          status: "proven",
        })
    );
  });
});
