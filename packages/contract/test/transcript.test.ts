import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

type E = C.TranscriptEvent;
type T = C.WitnessTranscript;

const kernelProven: E = {
  claimHash: "c",
  input: "x",
  beforeOutcome: "0",
  afterOutcome: "1",
  verdict: "intended",
  source: "kernel-verified",
  status: "proven",
};
const ai = (status: C.TranscriptClaimStatus, claimHash = "c"): E => ({
  ...kernelProven,
  claimHash,
  source: "untrusted-ai",
  status,
});
const kernel = (status: C.TranscriptClaimStatus, claimHash = "c"): E => ({
  ...kernelProven,
  claimHash,
  status,
});
const ack = (input: string): E => ({
  ...kernelProven,
  input,
  source: "human-acknowledged",
  status: "unverified",
});

const events: ReadonlyArray<E> = [
  ai("proven"),
  kernel("inconclusive"),
  ack("w1"),
  ai("refuted", "d"),
  kernel("proven"),
];
const seal = (
  es: ReadonlyArray<E>,
  genesis: C.Sha256Digest = C.TRANSCRIPT_GENESIS
): T => C.sealWitnessTranscript({ claimHash: "c", events: es, genesis });
const baseline: T = seal(events);
const at = (t: T, i: number) => t.entries[i] ?? assert.fail("entry");
const setEntry = (t: T, i: number, e: C.TranscriptChainEntry): T => ({
  ...t,
  entries: Arr.map(t.entries, (x, j) => (j === i ? e : x)),
});
const last = baseline.entries.length - 1;
const forged = C.sha256Digest("forged");
const relink = (prevHash: C.Sha256Digest, e: C.TranscriptChainEntry) =>
  seal([e.event], prevHash).entries[0] ?? assert.fail("entry");

const failed = (t: T) =>
  Arr.map(C.verifyWitnessTranscript(t).refusals, (x) => x.check);

const lastRelinked = relink(forged, at(baseline, last));
const separations: ReadonlyArray<readonly [C.TranscriptCheckId, T]> = [
  [
    "non-empty",
    { claimHash: "c", entries: [], headHash: C.TRANSCRIPT_GENESIS },
  ],
  ["genesis-link", seal(events, forged)],
  [
    "payload-integrity",
    setEntry(baseline, 0, { ...at(baseline, 0), event: ai("unverified") }),
  ],
  [
    "entry-integrity",
    {
      ...setEntry(baseline, last, { ...at(baseline, last), entryHash: forged }),
      headHash: forged,
    },
  ],
  [
    "chain-continuity",
    {
      ...setEntry(baseline, last, lastRelinked),
      headHash: lastRelinked.entryHash,
    },
  ],
  ["head-anchor", { ...baseline, headHash: at(baseline, last - 1).entryHash }],
  ["kernel-proven", seal([...events, kernel("refuted")])],
];

const naive = (t: T) =>
  t.entries.length === 0 ||
  Arr.some(t.entries, (e) => e.event.status === "proven");

const variants: ReadonlyArray<E> = [
  kernelProven,
  { ...kernelProven, source: "untrusted-ai" },
  { ...kernelProven, source: "human-acknowledged" },
  { ...kernelProven, status: "refuted" },
  { ...kernelProven, verdict: "regression" },
  { ...kernelProven, claimHash: "c1", input: "" },
  { ...kernelProven, claimHash: "c", input: "1x" },
  { ...kernelProven, input: "x0", beforeOutcome: "" },
  { ...kernelProven, input: "x", beforeOutcome: "01" },
  { ...kernelProven, input: "1_x" },
  { ...kernelProven, input: "𝔸" },
  { ...kernelProven, input: "ab" },
];

describe("WitnessTranscript gate", () => {
  it("accepts the sealed baseline with every check passing", () => {
    assert.deepStrictEqual(C.verifyWitnessTranscript(baseline), {
      accepted: true,
      status: "proven",
      validPrefix: events.length,
      refusals: [],
    });
    const results = C.evaluateTranscriptChecks(baseline);
    assert.deepStrictEqual(
      Arr.map(results, (r) => r.check),
      [...C.TRANSCRIPT_CHECKS]
    );
    assert.isTrue(Arr.every(results, (r) => r.passed));
    assert.deepStrictEqual(
      Arr.map(baseline.entries, (e) => e.entryHash),
      C.chainHashes(events, C.transcriptLinkHash, C.TRANSCRIPT_GENESIS)
    );
    const customGenesis = C.sha256Digest("custom-genesis");
    const custom = seal(events, customGenesis);
    assert.deepStrictEqual(C.verifyWitnessTranscript(custom, customGenesis), {
      accepted: true,
      status: "proven",
      validPrefix: events.length,
      refusals: [],
    });
    assert.deepStrictEqual(
      C.transcriptValidPrefix(custom.entries, customGenesis),
      events.length
    );
    assert.deepStrictEqual(failed(custom), ["genesis-link"]);
    const emptyCustom = seal([], customGenesis);
    assert.deepStrictEqual(
      Arr.map(
        C.verifyWitnessTranscript(emptyCustom, customGenesis).refusals,
        (r) => r.check
      ),
      ["non-empty"]
    );
  });

  it("separates all seven checks with single-failure witnesses", () => {
    assert.deepStrictEqual(
      Arr.map(separations, ([c]) => c),
      [...C.TRANSCRIPT_CHECKS]
    );
    for (const [check, t] of separations) {
      assert.isTrue(naive(t));
      assert.isTrue(Result.isSuccess(C.decodeWitnessTranscript(t)));
      const verdict = C.verifyWitnessTranscript(t);
      assert.isFalse(verdict.accepted);
      assert.deepStrictEqual(failed(t), [check]);
      assert.isTrue(S.is(C.TranscriptVerdict)(verdict));
      const passing = Arr.filter(
        C.evaluateTranscriptChecks(t),
        (x) => x.passed
      );
      assert.strictEqual(passing.length, C.TRANSCRIPT_CHECKS.length - 1);
    }
  });

  it("reports unverified status whenever chain integrity is broken", () => {
    for (const [check, t] of separations) {
      const { status } = C.verifyWitnessTranscript(t);
      assert.strictEqual(
        status,
        check === "kernel-proven" ? "refuted" : "unverified"
      );
    }
  });

  it("evaluates every integrity check without short-circuiting", () => {
    const first = at(baseline, 0);
    const worst: T = {
      claimHash: "c",
      entries: [
        { ...first, prevHash: forged, event: ai("refuted"), entryHash: forged },
        { ...at(baseline, 1), prevHash: C.sha256Digest("other") },
      ],
      headHash: C.TRANSCRIPT_GENESIS,
    };
    assert.deepStrictEqual(failed(worst), [
      ...Arr.drop(C.TRANSCRIPT_CHECKS, 1),
    ]);
  });

  it("untrustedAi_noninterference: stripping untrusted events is invisible", () => {
    const stripped = C.stripUntrusted(events);
    assert.isTrue(Arr.every(stripped, (e) => e.source !== "untrusted-ai"));
    assert.strictEqual(stripped.length, 3);
    for (const c of ["c", "d", "e"]) {
      assert.strictEqual(
        C.projectStatus(stripped, c),
        C.projectStatus(events, c)
      );
    }
    assert.deepStrictEqual(
      C.acknowledgedWitnesses(stripped),
      C.acknowledgedWitnesses(events)
    );
  });

  it("untrustedAi_insert and untrustedAi_replace hold at every position", () => {
    const pool = [
      ai("proven"),
      ai("refuted"),
      ai("proven", "d"),
      ai("inconclusive"),
    ];
    for (let i = 0; i <= events.length; i += 1) {
      const pre = events.slice(0, i);
      const suf = events.slice(i);
      for (const e of pool) {
        for (const e2 of pool) {
          for (const c of ["c", "d"]) {
            const withE = [...pre, e, ...suf];
            const withE2 = [...pre, e2, ...suf];
            assert.strictEqual(
              C.projectStatus(withE, c),
              C.projectStatus([...pre, ...suf], c)
            );
            assert.strictEqual(
              C.projectStatus(withE, c),
              C.projectStatus(withE2, c)
            );
            assert.deepStrictEqual(
              C.acknowledgedWitnesses(withE),
              C.acknowledgedWitnesses(withE2)
            );
          }
        }
      }
    }
  });

  it("untrustedAi_list_noninterference and list_replace hold for arbitrary sublists", () => {
    const mids: ReadonlyArray<ReadonlyArray<E>> = [
      [],
      [ai("proven")],
      [ai("proven"), ai("proven", "d"), ai("refuted")],
      Arr.replicate(ai("proven"), 8),
    ];
    for (let i = 0; i <= events.length; i += 1) {
      const pre = events.slice(0, i);
      const suf = events.slice(i);
      for (const mid of mids) {
        for (const mid2 of mids) {
          const a = [...pre, ...mid, ...suf];
          const b = [...pre, ...mid2, ...suf];
          assert.strictEqual(
            C.projectStatus(a, "c"),
            C.projectStatus([...pre, ...suf], "c")
          );
          assert.strictEqual(C.projectStatus(a, "c"), C.projectStatus(b, "c"));
          assert.deepStrictEqual(
            C.acknowledgedWitnesses(a),
            C.acknowledgedWitnesses(b)
          );
        }
      }
    }
  });

  it("untrustedAi_cannot_mint_proven: all-untrusted transcripts never accept", () => {
    const only = [ai("proven"), ai("proven"), ai("proven", "d")];
    for (const n of [0, 1, 2, 3]) {
      const t = only.slice(0, n);
      assert.notStrictEqual(C.projectStatus(t, "c"), "proven");
      assert.isFalse(C.verifyWitnessTranscript(seal(t)).accepted);
    }
    const t = seal(only);
    assert.deepStrictEqual(failed(t), ["kernel-proven"]);
    assert.strictEqual(C.verifyWitnessTranscript(t).status, "unverified");
  });

  it("kernelVerified_mints_proven: concrete witness", () => {
    assert.strictEqual(C.projectStatus([kernelProven], "c"), "proven");
    assert.strictEqual(
      C.projectStatus([{ ...kernelProven, source: "untrusted-ai" }], "c"),
      "unverified"
    );
    assert.strictEqual(
      C.projectStatus([{ ...kernelProven, source: "human-acknowledged" }], "c"),
      "unverified"
    );
    assert.strictEqual(C.projectStatus([kernelProven], "d"), "unverified");
    assert.deepStrictEqual(
      C.acknowledgedWitnesses([
        { ...kernelProven, source: "human-acknowledged" },
      ]),
      [
        {
          claimHash: "c",
          input: "x",
          beforeOutcome: "0",
          afterOutcome: "1",
          verdict: "intended",
        },
      ]
    );
    assert.isTrue(C.verifyWitnessTranscript(seal([kernelProven])).accepted);
  });

  it("acknowledged_witness_monotone: appending never drops witnesses", () => {
    const base = C.acknowledgedWitnesses(events);
    assert.strictEqual(base.length, 1);
    for (const suffix of [[], [ack("w2")], [ai("proven"), kernel("refuted")]]) {
      const grown = C.acknowledgedWitnesses([...events, ...suffix]);
      for (const w of base)
        assert.isTrue(
          Arr.some(grown, (g) => JSON.stringify(g) === JSON.stringify(w))
        );
    }
  });

  it("encodeEvent_injective: distinct events never share an encoding", () => {
    const encoded = Arr.map(variants, C.encodeTranscriptEvent);
    assert.strictEqual(new Set(encoded).size, variants.length);
    assert.strictEqual(C.lengthFrame("𝔸", ""), "1_𝔸");
    assert.notStrictEqual(C.lengthFrame("ab", "c"), C.lengthFrame("a", "bc"));
    assert.notStrictEqual(C.lengthFrame("1_", "x"), C.lengthFrame("", "1_x"));
  });

  it("encodeTranscript_injective and transcript_tamper_evidence", () => {
    const transcripts: ReadonlyArray<ReadonlyArray<E>> = [
      [],
      [kernelProven],
      [variants[1] ?? kernelProven],
      [kernelProven, kernelProven],
      events,
      [...events].reverse(),
    ];
    const keys = Arr.map(transcripts, (t) =>
      JSON.stringify(C.encodeTranscript(t))
    );
    assert.strictEqual(new Set(keys).size, transcripts.length);
    for (let i = 0; i < events.length; i += 1) {
      for (const v of variants) {
        if (JSON.stringify(v) === JSON.stringify(events[i])) continue;
        const tampered = Arr.map(events, (e, j) => (j === i ? v : e));
        assert.notDeepEqual(
          C.encodeTranscript(tampered),
          C.encodeTranscript(events)
        );
      }
    }
  });

  it("chainHashes_tamper_propagates: a change at i diverges every j >= i", () => {
    const links: ReadonlyArray<readonly [C.TranscriptChainHash, string]> = [
      [C.lengthFrame, ""],
      [C.transcriptLinkHash, C.TRANSCRIPT_GENESIS],
    ];
    for (const [link, init] of links) {
      const honest = C.chainHashes(events, link, init);
      for (let i = 0; i < events.length; i += 1) {
        const tampered = Arr.map(events, (e, j) =>
          j === i ? ai("unverified", "z") : e
        );
        const forgedChain = C.chainHashes(tampered, link, init);
        for (let j = 0; j < events.length; j += 1) {
          if (j < i) assert.strictEqual(forgedChain[j], honest[j]);
          else assert.notStrictEqual(forgedChain[j], honest[j]);
        }
      }
    }
  });

  it("validPrefix stops at the first broken entry and invalidates the suffix", () => {
    for (let i = 0; i < events.length; i += 1) {
      const t = setEntry(baseline, i, {
        ...at(baseline, i),
        event: ai("unverified", "z"),
      });
      const verdict = C.verifyWitnessTranscript(t);
      assert.strictEqual(verdict.validPrefix, i);
      assert.isFalse(verdict.accepted);
      assert.strictEqual(verdict.status, "unverified");
      const resealedPrefix = seal(events.slice(0, i));
      assert.deepStrictEqual(t.entries.slice(0, i), resealedPrefix.entries);
    }
    const truncated: T = {
      ...baseline,
      entries: baseline.entries.slice(0, last),
    };
    assert.deepStrictEqual(failed(truncated), ["head-anchor", "kernel-proven"]);
    const spliced: T = seal(events.slice(0, last));
    assert.deepStrictEqual(failed(spliced), ["kernel-proven"]);
  });

  it("decodes strictly and rejects excess or malformed fields", () => {
    assert.isTrue(Result.isSuccess(C.decodeWitnessTranscript(baseline)));
    const e0 = at(baseline, 0);
    const entry0 = (patch: Readonly<Record<string, unknown>>): unknown => ({
      ...baseline,
      entries: [{ ...e0, ...patch }, ...baseline.entries.slice(1)],
    });
    const bad: ReadonlyArray<unknown> = [
      { ...baseline, extra: true },
      entry0({ extra: 1 }),
      entry0({ event: { ...e0.event, source: "oracle" } }),
      entry0({ event: { ...e0.event, status: "assumed" } }),
      entry0({ event: { ...e0.event, claimHash: "" } }),
      entry0({ event: { ...e0.event, extra: 0 } }),
      entry0({ prevHash: "sha256:zz" }),
      { ...baseline, headHash: "abc" },
      { ...baseline, claimHash: "\uD800" },
    ];
    for (const raw of bad)
      assert.isTrue(Result.isFailure(C.decodeWitnessTranscript(raw)));
  });

  it("rejects verdicts whose acceptance disagrees with refusals or status", () => {
    const is = S.is(C.TranscriptVerdict);
    assert.isFalse(
      is({
        accepted: true,
        status: "proven",
        validPrefix: 1,
        refusals: [{ check: "head-anchor", reason: "x" }],
      })
    );
    assert.isFalse(
      is({ accepted: false, status: "proven", validPrefix: 1, refusals: [] })
    );
    assert.isFalse(
      is({ accepted: true, status: "refuted", validPrefix: 1, refusals: [] })
    );
  });
});
