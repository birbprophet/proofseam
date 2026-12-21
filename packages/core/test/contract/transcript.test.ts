import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const h = C.sha256Digest;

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

describe("WitnessTranscript MBT oracle", () => {
  it.effect(
    "enforces hash-chain integrity, source projection, and injection refusal",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x7a1e_5ea1,
          runs: 120,
          gen: (t) => {
            const claim = `claim-${String(t.int(1, 200))}`;
            const mk = (
              source: C.TranscriptEventSource,
              status: C.TranscriptClaimStatus,
              claimHash = claim
            ): C.TranscriptEvent => ({
              claimHash,
              input: String(t.int(0, 1000)),
              beforeOutcome: `b-${String(t.int(0, 50))}`,
              afterOutcome: `a-${String(t.int(0, 50))}`,
              verdict: t.int(0, 1) === 0 ? "intended" : "regression",
              source,
              status,
            });
            const events: ReadonlyArray<C.TranscriptEvent> = [
              mk("kernel-verified", "proven"),
              mk("human-acknowledged", "unverified"),
              mk("untrusted-ai", "proven"),
            ];
            return { claim, events, mk };
          },
          prop: ({ claim, events, mk }) =>
            Effect.sync(() => {
              const good = C.sealWitnessTranscript({
                claimHash: claim,
                events,
              });
              const v = C.verifyWitnessTranscript(good);
              assert.isTrue(
                v.accepted &&
                  v.status === "proven" &&
                  v.validPrefix === events.length &&
                  C.acknowledgedWitnesses(events).length === 1 &&
                  C.stripUntrusted([mk("untrusted-ai", "proven")]).length ===
                    0 &&
                  C.projectStatus(
                    [mk("human-acknowledged", "proven")],
                    claim
                  ) === "unverified" &&
                  C.projectStatus([mk("untrusted-ai", "proven")], claim) ===
                    "unverified" &&
                  C.projectStatus([mk("kernel-verified", "refuted")], claim) ===
                    "refuted" &&
                  C.lengthFrame("ab", "c") !== C.lengthFrame("a", "bc")
              );
              assert.include(checks(good, h("other-genesis")), "genesis-link");
              assert.include(
                checks(
                  C.sealWitnessTranscript({ claimHash: claim, events: [] })
                ),
                "non-empty"
              );
              assert.include(
                checks(
                  at(good, 0, (e) => ({
                    ...e,
                    event: { ...e.event, input: `${e.event.input}-tampered` },
                  }))
                ),
                "payload-integrity"
              );
              assert.include(
                checks(at(good, 1, (e) => ({ ...e, entryHash: h("wrong") }))),
                "entry-integrity"
              );
              assert.include(
                checks(at(good, 1, (e) => ({ ...e, prevHash: h("wrong") }))),
                "chain-continuity"
              );
              assert.include(
                checks({ ...good, headHash: h("wrong") }),
                "head-anchor"
              );
              assert.include(
                checks(
                  C.sealWitnessTranscript({
                    claimHash: claim,
                    events: [mk("kernel-verified", "unverified")],
                  })
                ),
                "kernel-proven"
              );
              assert.isTrue(
                S.is(C.WitnessTranscript)(good) &&
                  Result.isFailure(
                    C.decodeWitnessTranscript({ ...good, extra: 1 })
                  ) &&
                  !S.is(C.TranscriptVerdict)({
                    status: "unverified",
                    validPrefix: 1,
                    refusals: [],
                    accepted: true,
                  })
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
