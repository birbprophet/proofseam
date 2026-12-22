import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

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
            const events = Arr.makeBy(t.int(1, 5), () =>
              mk(
                t.pick(C.TranscriptEventSource.literals) ?? "untrusted-ai",
                t.pick(C.TranscriptClaimStatus.literals) ?? "proven",
                t.pick([claim, claim, "foreign"])
              )
            );
            const index = t.int(0, events.length - 1);
            return { claim, events, mk, index };
          },
          prop: ({ claim, events, mk, index }) =>
            Effect.sync(() => {
              const good = C.sealWitnessTranscript({
                claimHash: claim,
                events,
              });
              const v = C.verifyWitnessTranscript(good);
              const status =
                Arr.filter(
                  events,
                  (e) => e.source === "kernel-verified" && e.claimHash === claim
                ).at(-1)?.status ?? "unverified";
              assert.deepStrictEqual(
                [v.status, v.accepted, v.validPrefix],
                [status, status === "proven", events.length]
              );
              const noise = mk("untrusted-ai", "proven");
              const noisy = [noise, ...events, noise];
              assert.strictEqual(C.projectStatus(noisy, claim), status);
              assert.notInclude(C.stripUntrusted(noisy), noise);
              assert.lengthOf(
                C.acknowledgedWitnesses(noisy),
                Arr.filter(events, (e) => e.source === "human-acknowledged")
                  .length
              );
              assert.include(checks(good, h("other-genesis")), "genesis-link");
              assert.include(
                checks(
                  C.sealWitnessTranscript({ claimHash: claim, events: [] })
                ),
                "non-empty"
              );
              const event = events[index];
              assert.isDefined(event);
              const wrong = h("wrong");
              const spliced = C.sealWitnessTranscript({
                claimHash: claim,
                events: events.slice(index),
                genesis: wrong,
              });
              const frames = Arr.makeBy(event.input.length + 1, (i) =>
                C.lengthFrame(
                  Str.slice(0, i)(event.input),
                  Str.slice(i)(event.input)
                )
              );
              assert.lengthOf(Arr.dedupe(frames), frames.length);
              for (const [check, patch] of [
                ...Arr.map(
                  Rec.toEntries(event),
                  ([k, x]) =>
                    [
                      "payload-integrity",
                      { event: { ...event, [k]: `${x}-` } },
                    ] as const
                ),
                ["entry-integrity", { entryHash: wrong }],
                [
                  index === 0 ? "genesis-link" : "chain-continuity",
                  spliced.entries[0],
                ],
              ] as const) {
                const bad = at(good, index, (e) => ({ ...e, ...patch }));
                assert.include(checks(bad), check);
                const { status: trusted, validPrefix } =
                  C.verifyWitnessTranscript(bad);
                assert.deepStrictEqual(
                  [trusted, validPrefix],
                  ["unverified", index]
                );
              }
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
                    ...v,
                    status: "proven",
                    accepted: !v.accepted,
                  }) &&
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
