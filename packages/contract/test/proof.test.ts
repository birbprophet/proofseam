import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as H from "./helpers.ts";

const { allFail, emptyProof, fails, h, mkManifest, must } = H;
const { ie, tamperRaw } = H.F;
const att = (t: string, o: C.RerunOutcome, s = h("subject")) =>
  ({
    targetId: t,
    subjectDigest: s,
    outcome: o,
    evidenceDigest: h(`${t}:${o}`),
  }) as const;
const rr = (l: C.RerunLedger, t: string, o: C.RerunOutcome, s?: string) =>
  C.recordRerun({ ledger: l, attempt: att(t, o, s) });
const step = (l: C.RerunLedger, t: string, o: C.RerunOutcome) =>
  must(rr(l, t, o));
const obs = (path: string, line: number, content: string) =>
  ({ path, startLine: line, endLine: line, content }) as const;
const emptyRerun = must(C.makeRerunLedger({ maxAttempts: 2 }));
const failedRerun = step(emptyRerun, "t", "fail");
const passedRerun = step(failedRerun, "t", "pass");
const obsB = obs("Proof.lean", 8, "theorem b");
const observations = [obsB, obs("Spec.lean", 3, "theorem a")] as const;
const watched = must(
  C.makeWatchedSpanSet(Arr.map(observations, (o) => must(C.pinWatchedSpan(o))))
);
const intent = must(C.makeIntentLedger([ie("A.a", "s:a")]));
const manifest = must(mkManifest({ receipt: H.baseReceipt, intent }));
const emptyManifest = must(mkManifest({ ...emptyProof, intent }));
const req = (targetId: string, s = "subject") => ({
  targetId,
  subjectDigest: h(s),
});
const mkPlan = (ts: ReadonlyArray<readonly [string, string?]>) =>
  must(C.makeRerunTargetPlan(Arr.map(ts, ([t, s]) => req(t, s))));
const targetPlan = mkPlan([["t"]]);
const baseIn = { manifest, targetPlan, watchedSpans: watched, observations };
const prove = (
  rerunLedger: C.RerunLedger,
  extra?: Partial<Parameters<typeof C.proofBlockFor>[0]>
) => C.proofBlockFor({ ...baseIn, rerunLedger, ...extra });
const block = must(prove(passedRerun));

describe("anti-p-hacking rerun ledger", () => {
  it("records retries contiguously and seals pass, budget, and subject transitions", () => {
    const ords = Arr.map(passedRerun.entries, (e) => e.ordinal);
    assert.deepStrictEqual(ords, [1, 2]);
    assert.notStrictEqual(failedRerun.ledgerDigest, passedRerun.ledgerDigest);
    const l1 = must(C.makeRerunLedger({ maxAttempts: 1 }));
    const first = step(l1, "b", "fail");
    const badOrd = {
      maxAttempts: 3,
      entries: [{ ...att("g", "fail"), ordinal: 2 }],
    };
    const trunc = { ...passedRerun, entries: [passedRerun.entries[0]] };
    allFail([
      rr(passedRerun, "t", "fail"),
      rr(first, "b", "fail"),
      rr(failedRerun, "t", "inconclusive", h("other")),
      C.makeRerunLedger(badOrd),
      S.decodeUnknownResult(C.RerunLedger)(trunc),
    ]);
  });
  it("property: bounded failure-only retries have contiguous deterministic accounting", () => {
    for (const seed of Arr.range(1, 96)) {
      const maxAttempts = (seed % 4) + 1;
      const expected = Math.min(maxAttempts, seed % 5);
      let ledger = must(C.makeRerunLedger({ maxAttempts }));
      for (const ord of Arr.range(1, expected)) {
        const out = (seed + ord) % 3 === 0 ? "inconclusive" : "fail";
        ledger = step(ledger, "target", out);
      }
      const got = Arr.map(ledger.entries, (e) => e.ordinal);
      assert.deepStrictEqual(got, Arr.range(1, expected));
      assert.isTrue(S.is(C.RerunLedger)(ledger));
    }
  });
});

describe("no-rot watched spans", () => {
  const check = (os: ReadonlyArray<C.WatchedSpanObservation>) =>
    C.checkWatchedSpans({ expected: watched, observations: os });
  it("accepts canonical pins regardless of observation order", () => {
    assert.deepStrictEqual(check(observations), Result.succeed(watched));
    assert.strictEqual(watched.spans[0].path, "Proof.lean");
    const numeric = must(
      C.makeWatchedSpanSet([
        must(C.pinWatchedSpan(obs("Spec.lean", 10, "line ten"))),
        must(C.pinWatchedSpan(obs("Spec.lean", 2, "line two"))),
      ])
    );
    assert.deepStrictEqual(
      Arr.map(numeric.spans, (s) => s.startLine),
      [2, 10]
    );
  });
  it("fails closed on content rot, movement, missing, extra, duplicate, and forged spans", () => {
    const rev = Arr.reverse(watched.spans);
    const dW = S.decodeResult(C.WatchedSpanSet);
    allFail([
      check([obs("Spec.lean", 3, "theorem c"), obsB]),
      check([obs("Spec.lean", 4, "theorem a"), obsB]),
      check([obsB]),
      check([...observations, obs("Extra.lean", 1, "x")]),
      check([obsB, ...observations]),
      C.pinWatchedSpan({ ...obs("Spec.lean", 4, "x"), endLine: 3 }),
      C.pinWatchedSpan({ ...obs("Spec.lean", 4, "x\ny"), endLine: 4 }),
      C.makeWatchedSpanSet([]),
      dW({ ...watched, spansDigest: h("forged") }),
      dW({ ...watched, spans: rev }),
    ]);
  });
});

describe("SHA-256 PR proof blocks", () => {
  const denied = Result.fail("unmet-rerun-plan" as const);
  it("never verifies an empty proof inventory with a hash-only receipt", () => {
    assert.strictEqual(manifest.status, "verified");
    assert.strictEqual(emptyManifest.status, "inconclusive");
    fails(mkManifest({ ...emptyProof, intent, status: "verified" }));
    const res = prove(passedRerun, { manifest: emptyManifest });
    assert.deepStrictEqual(res, Result.fail("manifest-not-verified" as const));
  });
  it("issues proof blocks only after every required target passes", () => {
    const inc = step(emptyRerun, "t", "inconclusive");
    for (const l of [emptyRerun, failedRerun, inc])
      assert.deepStrictEqual(prove(l), denied);
    assert.deepStrictEqual(prove(passedRerun), Result.succeed(block));
  });
  it("rejects mixed, unrelated, missing, stale, and capped rerun results", () => {
    const mixed = step(step(emptyRerun, "Arith", "fail"), "Formatting", "pass");
    const mixedPlan = mkPlan([["Arith"], ["Formatting"]]);
    const stalePlan = mkPlan([["t", "stale"]]);
    const capped = step(step(emptyRerun, "t", "fail"), "t", "inconclusive");
    for (const res of [
      prove(mixed, { targetPlan: mixedPlan }),
      prove(mixed),
      prove(step(emptyRerun, "other", "pass")),
      prove(passedRerun, { targetPlan: mixedPlan }),
      prove(passedRerun, { targetPlan: stalePlan }),
      prove(capped),
    ])
      assert.deepStrictEqual(res, denied);
    const forgedPlan = { ...targetPlan, planDigest: h("forged") };
    allFail([
      C.makeRerunTargetPlan([]),
      C.makeRerunTargetPlan([req("t"), req("t")]),
      prove(passedRerun, { targetPlan: forgedPlan }),
    ]);
  });
  it("fails closed on changed or missing watched span observations", () => {
    const rot = Result.fail("no-rot-violation" as const);
    for (const os of [[obs("Spec.lean", 3, "theorem c"), obsB], []])
      assert.deepStrictEqual(prove(passedRerun, { observations: os }), rot);
  });
  it("binds manifest, receipt, intent, rerun, and watched digests", () => {
    assert.strictEqual(block.moduleName, manifest.moduleName);
    assert.strictEqual(block.manifestDigest, manifest.manifestDigest);
    assert.strictEqual(block.receiptDigest, manifest.receiptDigest);
    assert.strictEqual(block.intentDigest, intent.ledgerDigest);
    assert.strictEqual(block.rerunDigest, passedRerun.ledgerDigest);
    assert.strictEqual(block.watchedDigest, watched.spansDigest);
  });
  it("round-trips the canonical PR block and rejects every one-byte mutation", () => {
    const text = C.formatProofBlock(block);
    assert.deepStrictEqual(must(C.verifyProofBlock(text)), block);
    assert.deepStrictEqual(must(C.verifyProofBlock(`${text}\n`)), block);
    const hits = tamperRaw(text, (s) =>
      Result.isSuccess(C.verifyProofBlock(s))
    );
    assert.deepStrictEqual(hits, []);
    fails(C.verifyProofBlock(Str.slice(1)(text)));
  });
});
