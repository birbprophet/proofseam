import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

const h = C.sha256Digest;

const WEAK_SOURCES = [
  "prose-mention",
  "untrusted-proposal",
  "untrusted-ai",
  "diagnostic-audit",
] as const;

const checks = (v: W.WitnessTranscriptBindingVerdict) =>
  Arr.map(v.refusals, (r) => r.check);

describe("@proofseam/core/witness transcript-binding MBT oracle", () => {
  it.effect(
    "binds valid witnesses and rejects weaker sources, role swaps, mutations, and re-sealed injections",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0b1d_5ea1,
          runs: 120,
          gen: (t) => {
            const n = String(t.int(1, 500));
            const evidence: W.SpecDriftWitnessEvidence = {
              baseSpecHash: h(`base-${n}`),
              headSpecHash: h(`head-${n}`),
              subject: `Spec.f_${n}`,
              obligation:
                t.int(0, 1) === 0
                  ? "SPEC_CHANGED:incomparable"
                  : "SILENT_WEAKENING:weaker",
              concreteInput: String(t.int(0, 1000)),
              baseOutcome: `b-${n}`,
              headOutcome: `h-${n}`,
              source: "human-acknowledged",
              humanVerdict: t.int(0, 1) === 0 ? "bug" : "intended",
            };
            const replay: W.WitnessReplayAttestation = {
              source: "kernel-verified",
              status: "proven",
            };
            const weak = t.pick(WEAK_SOURCES) ?? "untrusted-ai";
            const mutation = t.int(0, 7);
            return { evidence, replay, weak, mutation };
          },
          prop: ({ evidence, replay, weak, mutation }) =>
            Effect.sync(() => {
              const bound = W.bindWitnessTranscript({ evidence, replay });
              assert.deepStrictEqual(
                bound,
                W.bindWitnessTranscript({ evidence, replay })
              );
              assert.strictEqual(
                bound.claimHash,
                W.witnessObligationHash(evidence)
              );
              const ok = W.verifyWitnessTranscriptBinding(bound);
              assert.isTrue(
                ok.accepted &&
                  ok.refusals.length === 0 &&
                  ok.transcript?.status === "proven"
              );
              const weakAck = W.verifyWitnessTranscriptBinding(
                W.bindWitnessTranscript({
                  evidence: { ...evidence, source: weak },
                  replay,
                })
              );
              assert.isFalse(weakAck.accepted);
              assert.include(checks(weakAck), "acknowledgement-source");
              const weakRep = W.verifyWitnessTranscriptBinding(
                W.bindWitnessTranscript({
                  evidence,
                  replay: { ...replay, source: weak },
                })
              );
              assert.isFalse(weakRep.accepted);
              assert.include(checks(weakRep), "replay-source");
              for (const bad of [
                W.bindWitnessTranscript({
                  evidence: { ...evidence, source: "kernel-verified" },
                  replay,
                }),
                W.bindWitnessTranscript({
                  evidence,
                  replay: { ...replay, source: "human-acknowledged" },
                }),
                W.bindWitnessTranscript({
                  evidence,
                  replay: { ...replay, status: "refuted" },
                }),
              ])
                assert.isFalse(W.verifyWitnessTranscriptBinding(bad).accepted);
              const patches: ReadonlyArray<
                Partial<W.SpecDriftWitnessEvidence>
              > = [
                { subject: `${evidence.subject}_tampered` },
                { obligation: "OTHER:tampered" },
                { baseSpecHash: h("tampered-base") },
                { headSpecHash: h("tampered-head") },
                { concreteInput: `${evidence.concreteInput}_1` },
                { baseOutcome: `${evidence.baseOutcome}_1` },
                { headOutcome: `${evidence.headOutcome}_1` },
                {
                  humanVerdict:
                    evidence.humanVerdict === "bug" ? "intended" : "bug",
                },
              ];
              const mutated = W.verifyWitnessTranscriptBinding({
                ...bound,
                evidence: { ...bound.evidence, ...patches[mutation] },
              });
              assert.isFalse(mutated.accepted);
              assert.include(checks(mutated), "event-projection");
              const resealed = C.sealWitnessTranscript({
                claimHash: bound.claimHash,
                events: Arr.map(bound.transcript.entries, (e, i) =>
                  i === 0
                    ? { ...e.event, input: `${e.event.input}_injected` }
                    : e.event
                ),
              });
              const inj = W.verifyWitnessTranscriptBinding({
                ...bound,
                transcript: resealed,
              });
              assert.isTrue(C.verifyWitnessTranscript(resealed).accepted);
              assert.isFalse(inj.accepted);
              assert.include(checks(inj), "decision-binding");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
