import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Option from "effect/Option";

const h = C.sha256Digest;
const evidence = (
  over: Partial<W.SpecDriftWitnessEvidence> = {}
): W.SpecDriftWitnessEvidence => ({
  baseSpecHash: h("base-spec"),
  headSpecHash: h("head-spec"),
  subject: "Spec.f",
  obligation: "SPEC_CHANGED:incomparable",
  concreteInput: "0",
  baseOutcome: "1",
  headOutcome: "2",
  source: "human-acknowledged",
  humanVerdict: "bug",
  ...over,
});
const replay = (
  over: Partial<W.WitnessReplayAttestation> = {}
): W.WitnessReplayAttestation => ({
  source: "kernel-verified",
  status: "proven",
  ...over,
});
const bind = (ev = evidence(), rp = replay()) =>
  W.bindWitnessTranscript({ evidence: ev, replay: rp });
const checks = (verdict: W.WitnessTranscriptBindingVerdict) =>
  Arr.map(verdict.refusals, (refusal) => refusal.check);
const must = <T>(value: T | undefined): T => value ?? assert.fail("missing");
const verify = (binding: W.WitnessTranscriptBinding) =>
  W.verifyWitnessTranscriptBinding(binding);

describe("witness transcript binding", () => {
  it("binds a valid acknowledged witness and replays it deterministically", () => {
    const input = { evidence: evidence(), replay: replay() };
    const first = W.bindWitnessTranscript(input);
    assert.deepStrictEqual(first, W.bindWitnessTranscript(input));
    assert.strictEqual(
      first.claimHash,
      W.witnessObligationHash(input.evidence)
    );
    assert.deepStrictEqual(
      Arr.map(first.transcript.entries, (entry) => entry.event.source),
      ["human-acknowledged", "kernel-verified"]
    );
    assert.strictEqual(
      first.transcript.entries[0]?.event.verdict,
      "regression"
    );
    const verdict = verify(first);
    assert.isTrue(verdict.accepted);
    assert.deepStrictEqual(verdict.refusals, []);
    assert.strictEqual(verdict.transcript?.status, "proven");
    assert.strictEqual(verdict.transcript?.validPrefix, 2);
    assert.isFalse(W.verifyWitnessTranscriptBinding({}).accepted);
    assert.isTrue(
      verify(bind(evidence({ humanVerdict: "intended" }))).accepted
    );
  });

  it("never lets weaker evidence replace human acknowledgement or kernel replay", () => {
    const weak = [
      "prose-mention",
      "untrusted-proposal",
      "untrusted-ai",
      "diagnostic-audit",
    ] as const;
    for (const source of weak) {
      const ack = verify(bind(evidence({ source })));
      assert.isFalse(ack.accepted, source);
      assert.include(checks(ack), "acknowledgement-source", source);
      const replayed = verify(bind(evidence(), replay({ source })));
      assert.isFalse(replayed.accepted, source);
      assert.include(checks(replayed), "replay-source", source);
    }
    assert.isFalse(
      verify(bind(evidence({ source: "kernel-verified" }))).accepted
    );
    assert.isFalse(
      verify(bind(evidence(), replay({ source: "human-acknowledged" })))
        .accepted
    );
    assert.isFalse(
      verify(bind(evidence(), replay({ status: "refuted" }))).accepted
    );
  });

  it("fails closed when any bound evidence field changes", () => {
    const mutations: ReadonlyArray<
      readonly [
        string,
        Partial<W.SpecDriftWitnessEvidence>,
        ReadonlyArray<W.WitnessTranscriptBindingCheckId>,
      ]
    > = [
      [
        "source tag",
        { source: "diagnostic-audit" },
        ["event-projection", "acknowledgement-source"],
      ],
      [
        "subject",
        { subject: "Spec.g" },
        ["obligation-binding", "event-projection"],
      ],
      [
        "obligation",
        { obligation: "SILENT_WEAKENING:weaker" },
        ["obligation-binding", "event-projection"],
      ],
      [
        "base spec hash",
        { baseSpecHash: h("other-base") },
        ["obligation-binding", "event-projection"],
      ],
      [
        "head spec hash",
        { headSpecHash: h("other-head") },
        ["obligation-binding", "event-projection"],
      ],
      [
        "concrete input",
        { concreteInput: "1" },
        ["event-projection", "decision-binding"],
      ],
      [
        "base outcome",
        { baseOutcome: "2" },
        ["event-projection", "decision-binding"],
      ],
      [
        "head outcome",
        { headOutcome: "1" },
        ["event-projection", "decision-binding"],
      ],
      [
        "human verdict",
        { humanVerdict: "intended" },
        ["event-projection", "decision-binding"],
      ],
    ];
    for (const [label, patch, expected] of mutations) {
      const original = bind();
      const verdict = verify({
        ...original,
        evidence: { ...original.evidence, ...patch },
      });
      assert.isFalse(verdict.accepted, label);
      assert.deepStrictEqual(checks(verdict), expected, label);
    }
  });

  it("rejects a re-sealed chain after transcript event tampering", () => {
    const original = bind();
    const events = Arr.map(original.transcript.entries, (entry, index) =>
      index === 0 ? { ...entry.event, input: "1" } : entry.event
    );
    const transcript = C.sealWitnessTranscript({
      claimHash: original.claimHash,
      events,
    });
    assert.isTrue(C.verifyWitnessTranscript(transcript).accepted);

    const verdict = verify({ ...original, transcript });

    assert.isFalse(verdict.accepted);
    assert.deepStrictEqual(checks(verdict), [
      "event-projection",
      "decision-binding",
    ]);
    assert.isTrue(verdict.transcript?.accepted);
  });

  it("fails closed when a transcript event source tag changes", () => {
    const original = bind();
    const entries = Arr.map(original.transcript.entries, (entry, index) =>
      index === 1
        ? {
            ...entry,
            event: { ...entry.event, source: "human-acknowledged" as const },
          }
        : entry
    );
    const verdict = verify({
      ...original,
      transcript: { ...original.transcript, entries },
    });
    assert.isFalse(verdict.accepted);
    assert.include(checks(verdict), "event-projection");
    assert.include(checks(verdict), "transcript-chain");
  });

  it.live(
    "traces an actual diffLeanSpecs witness through binding and replay",
    () =>
      E.gen(function* () {
        const bound =
          "theorem bound (x : Nat) : f x ≥ x := by unfold f; omega\n";
        const report = yield* W.diffLeanSpecs({
          baseSource: `def f (x : Nat) : Nat := x + 1\n${bound}`,
          headSource: `def f (x : Nat) : Nat := x + 2\n${bound}`,
        });
        const finding = must(
          Option.getOrUndefined(
            Arr.findFirst(report.findings, (x) => x.name === "f")
          )
        );
        const witness = must(finding.witness);
        const input = {
          evidence: evidence({
            baseSpecHash: report.baseHash,
            headSpecHash: report.headHash,
            subject: finding.name,
            obligation: `${finding.kind}:${finding.direction}`,
            concreteInput: witness.input,
            baseOutcome: witness.baseOutcome,
            headOutcome: witness.headOutcome,
          }),
          replay: replay(),
        };
        const binding = W.bindWitnessTranscript(input);
        assert.deepStrictEqual(binding, W.bindWitnessTranscript(input));
        assert.isTrue(verify(binding).accepted);
        assert.strictEqual(verify(binding).transcript?.status, "proven");
        assert.isFalse(
          verify({
            ...binding,
            evidence: { ...binding.evidence, subject: "other" },
          }).accepted
        );
      })
  );
});
