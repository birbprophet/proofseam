import { Buffer } from "node:buffer";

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
        let completed = 0;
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
            const samples = (): ReadonlyArray<
              ReadonlyArray<C.TranscriptEvent>
            > => {
              const drawn = Arr.makeBy(t.int(1, 4), () =>
                mk(
                  t.pick(C.TranscriptEventSource.literals) ?? "untrusted-ai",
                  t.pick(C.TranscriptClaimStatus.literals) ?? "proven",
                  t.pick([claim, claim, "foreign"])
                )
              );
              const singles = Arr.flatMap(
                C.TranscriptEventSource.literals,
                (source) =>
                  Arr.flatMap(C.TranscriptClaimStatus.literals, (status) => [
                    [mk(source, status)],
                    [mk(source, status, "foreign")],
                  ])
              );
              return [[], ...singles, events, [...events, ...drawn]];
            };
            return { claim, events, mk, samples };
          },
          prop: ({ claim, events, mk, samples }) =>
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
                    status: "proven",
                    validPrefix: 1,
                    refusals: [{ check: "non-empty", reason: "no" }],
                    accepted: true,
                  }) &&
                  !S.is(C.TranscriptVerdict)({
                    status: "unverified",
                    validPrefix: 1,
                    refusals: [],
                    accepted: true,
                  })
              );
              const seal = (es: ReadonlyArray<C.TranscriptEvent>) =>
                C.sealWitnessTranscript({ claimHash: claim, events: es });
              const noise = mk("untrusted-ai", "proven");
              for (const sample of samples()) {
                const v = C.verifyWitnessTranscript(seal(sample));
                const of = (source: C.TranscriptEventSource) =>
                  Arr.filter(sample, (e) => e.source === source);
                const status =
                  Arr.filter(
                    of("kernel-verified"),
                    (e) => e.claimHash === claim
                  ).at(-1)?.status ?? "unverified";
                assert.deepStrictEqual(
                  [v.status, v.accepted, v.validPrefix],
                  [status, status === "proven", sample.length]
                );
                const strip = ({
                  source: _source,
                  status: _status,
                  ...rest
                }: C.TranscriptEvent) => rest;
                const noisy = [
                  noise,
                  ...Arr.flatMap(sample, (e) => [e, noise]),
                ];
                for (const seen of [sample, noisy]) {
                  assert.strictEqual(C.projectStatus(seen, claim), status);
                  assert.deepStrictEqual(
                    C.stripUntrusted(seen),
                    Arr.filter(sample, (e) => e.source !== "untrusted-ai")
                  );
                  assert.deepStrictEqual(
                    C.acknowledgedWitnesses(seen),
                    Arr.map(of("human-acknowledged"), strip)
                  );
                }
              }
              const wrong = h("wrong");
              for (const [index, event] of events.entries()) {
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
                    { prevHash: wrong },
                  ],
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
              }
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
      }),
    30_000
  );

  it.effect(
    "frames text by code points at every split",
    () =>
      Effect.gen(function* () {
        const text = ["7", "_", "é", "e\u0301", "中", "😀", "\u{10FFFF}"];
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x7a1e_f4a3,
          runs: 30,
          gen: (t) =>
            Arr.join([...text, ...Arr.makeBy(4, () => t.pick(text) ?? "")], ""),
          prop: (input) =>
            Effect.sync(() => {
              const points = Array.from(input);
              const frames = Arr.map([0, ...points], (_, i) => {
                const [head, tail] = Arr.splitAt(points, i);
                const [s, rest] = [Arr.join(head, ""), Arr.join(tail, "")];
                const starts = Arr.filter(
                  [...Buffer.from(s, "utf8")],
                  (byte) => byte < 0x80 || byte >= 0xc0
                );
                const frame = C.lengthFrame(s, rest);
                assert.strictEqual(frame, `${starts.length}_${input}`);
                return frame;
              });
              assert.lengthOf(Arr.dedupe(frames), frames.length);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 30);
      }),
    30_000
  );
});
