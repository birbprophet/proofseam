import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as H from "./helpers.ts";

const { allFail, emptyProof, h, mkManifest: m, must } = H;
const { aiCand, aiVac, ax, claim, flip, ie, J, mkL, rt, tamperHits, vecPin } =
  H.F;
const build = (p: H.Patch = {}) => must(m(p));
const base = build();
const dw = (p: H.Patch) => build(p).manifestDigest;
const rd = (p: Partial<C.VerificationReceipt>) =>
  C.receiptDigest({ ...H.baseReceipt, ...p });
const assumedLedger = must(mkL("assumed", true, [ax("asmp:f", "assumption")]));

describe("AssuranceManifest", () => {
  it("hashes canonically regardless of input order and round-trips", () => {
    const [inp, rev] = [H.manifestInput, Arr.reverse];
    const reordered = build({
      specSources: rev(inp.specSources),
      theorems: rev(inp.theorems),
      artifacts: rev(inp.artifacts),
      differentialVectors: rev(inp.differentialVectors),
      allowedExternalDeps: [],
    });
    assert.deepStrictEqual(reordered, base);
    assert.strictEqual(base.schemaVersion, "assurance/2");
    assert.isTrue(base.status === "verified" && base.vectorCount === 2);
    rt(C.AssuranceManifest, base);
    const sig = C.theoremSignatureDigest({
      ...H.THM,
      allowedAxioms: ["Quot.sound", "propext", "propext"],
    });
    const sameClaims =
      rd({ claims: rev(H.baseReceipt.claims) }) === inp.receiptDigest;
    assert.isTrue(sig === C.theoremSignatureDigest(H.THM) && sameClaims);
  });
  it("never certifies empty proof inventories or unproved receipts", () => {
    const explicitEmpty = must(mkL("inconclusive", true, []));
    const neverAudited = must(mkL("inconclusive", false, []));
    assert.notStrictEqual(
      explicitEmpty.ledgerDigest,
      neverAudited.ledgerDigest
    );
    const unproved = {
      ...H.baseReceipt,
      claims: [claim("Arith.comm", "assumed")],
    };
    const suffixOnly = {
      ...H.baseReceipt,
      claims: [claim("comm"), claim("assoc")],
    };
    const unp: H.Patch = {
      receipt: unproved,
      receiptDigest: C.receiptDigest(unproved),
    };
    const suf: H.Patch = {
      receipt: suffixOnly,
      receiptDigest: C.receiptDigest(suffixOnly),
    };
    const checks: ReadonlyArray<readonly [H.Patch, C.AssuranceStatus]> = [
      [emptyProof, "inconclusive"],
      [{ assumptions: explicitEmpty }, "inconclusive"],
      [unp, "inconclusive"],
      [suf, "inconclusive"],
      [{ receipt: H.baseReceipt }, "verified"],
      [{ receipt: H.baseReceipt, receiptDigest: h("other") }, "inconclusive"],
    ];
    for (const [p, want] of checks) assert.strictEqual(build(p).status, want);
    allFail([
      mkL("verified", false, []),
      mkL("verified", false, [ax("ax:p")]),
      m({ ...emptyProof, status: "verified" }),
      m({ ...unp, status: "verified" }),
      m({ ...suf, status: "verified" }),
    ]);
  });
  it("rejects every single-byte mutation of the encoded manifest", () => {
    for (const allowedExternalDeps of [[], ["@effect/vitest", "effect"]]) {
      const hits = tamperHits(
        C.AssuranceManifest,
        build({ allowedExternalDeps })
      );
      assert.deepStrictEqual(hits, []);
    }
  });
  it("moves digest on any spec, theorem, receipt, assumption, intent, or vector mutation", () => {
    const altL = must(
      mkL("verified", true, [ax("ax:p", "axiom", "ay"), ax("ax:q")])
    );
    const specD = (i: number) =>
      dw({
        specSources: [
          { path: "Spec.lean", digest: h(flip(H.SPEC, i)) },
          H.basic,
        ],
      });
    const digests = [
      ...Arr.map(Arr.range(0, H.SPEC.length - 1), specD),
      dw({ theorems: [H.thmPin({ ...H.THM, statement: "∀ a b : Nat, a" })] }),
      dw({ receiptDigest: rd({ claims: [claim("comm")] }) }),
      dw({ receiptDigest: rd({ tcbLoc: 951 }) }),
      dw({ assumptions: altL }),
      dw({ intent: must(C.makeIntentLedger([ie("A.z", "s:z", h("z"))])) }),
      dw({ differentialVectors: [vecPin("v1", '{"a":9}'), H.vecB] }),
    ];
    assert.strictEqual(
      new Set([...digests, base.manifestDigest]).size,
      digests.length + 1
    );
  });
  it("enforces ledger, intent, and manifest seal invariants with 1-byte tamper detection", () => {
    const ig = ax("asmp:d", "ignored-domain", "zero");
    const a = must(mkL("assumed", true, [ig, ax("ax:p")]));
    const inc = must(mkL("inconclusive", false, []));
    const sInc = build({ differentialVectors: [] }).status === "inconclusive";
    const sAsm =
      build({ assumptions: assumedLedger, differentialVectors: [] }).status ===
      "assumed";
    assert.isTrue(
      a.entries[0]?.id === "asmp:d" && inc.entries.length === 0 && sInc && sAsm
    );
    assert.deepStrictEqual(
      tamperHits(C.AssumptionsLedger, H.verifiedLedger),
      []
    );
    const [h1, h2] = [h("1"), h("2")];
    const e1 = ie("A.add", "s:a", h1);
    const e2 = { ...e1, symbolId: "A.sub", evidenceDigest: h2 };
    const il = must(C.makeIntentLedger([e2, e1]));
    assert.deepStrictEqual(il, must(C.makeIntentLedger([e1, e2])));
    assert.deepStrictEqual(
      Option.getOrUndefined(C.findIntentEntry(il, "s:a", "A.add")),
      e1
    );
    assert.isTrue(Option.isNone(C.findIntentEntry(il, "s:a", "A.mul")));
    assert.deepStrictEqual(tamperHits(C.IntentLedger, il), []);
    const dM = S.decodeResult(C.AssuranceManifest);
    const jM = S.fromJsonString(C.AssuranceManifest);
    const oldVer = Str.replace(
      `"assurance/2"`,
      `"assurance/1"`
    )(S.encodeSync(jM)(base));
    allFail([
      mkL("assumed", false, []),
      mkL("verified", true, []),
      mkL("verified", true, [ig]),
      mkL("assumed", true, [ax("a"), ax("a")]),
      mkL("verified", true, [ax("a", "axiom", "x\uD800")]),
      C.makeIntentLedger([e1, e1]),
      C.makeIntentLedger([{ ...e1, approvedBy: "x\uDC00" }]),
      S.decodeResult(C.IntentLedgerEntry)({ ...e1, evidenceDigest: "bad" }),
      m({ status: "verified", differentialVectors: [] }),
      m({ status: "verified", assumptions: assumedLedger }),
      m({ status: "assumed" }),
      m({ allowedExternalDeps: ["a", "a"] }),
      m({ artifacts: [H.art, H.art] }),
      m({ differentialVectors: [H.vecA, H.vecA] }),
      m({ moduleName: "Arith\uD800" }),
      S.decodeResult(jM)(oldVer),
      dM({ ...base, vectorCount: 1 }),
      dM({ ...base, receiptDigest: h1 }),
    ]);
  });
  it.effect("swaps untrusted AI-scaffold slots via Layer.succeed", () => {
    const [p, L] = [H.ua, Layer.succeed];
    const ok = <A, E>(s: S.Codec<A, E>, r: string) => Effect.succeed(J(s, r));
    const pr = (i: string) => {
      const r = `{"provenance":"${p}","candidates":[${aiCand(i)}]}`;
      return L(C.CandidateProposer, {
        provenance: p,
        propose: () => ok(C.ProposeCandidatesResponse, r),
      });
    };
    const vf = L(C.VacuityFilter, {
      provenance: p,
      evaluate: (r) => {
        const j = `{"provenance":"${p}","reports":[${aiVac(r.candidates[0].candidateId)}]}`;
        return ok(C.VacuityFilterResponse, j);
      },
    });
    const pb = L(C.ProbeSynthesizer, {
      provenance: p,
      synthesize: (r) => {
        const i = r.candidates[0].candidateId;
        const j = `{"provenance":"${p}","partitions":[{"probe":{"probeId":"p1","inputJson":"{}","question":"q","candidateIds":["${i}"]},"buckets":[{"outcomeJson":"1","candidateIds":["${i}"]}]}]}`;
        return ok(C.SynthesizeProbesResponse, j);
      },
    });
    const rJ = `{"moduleName":"A","promptHash":"${h("p")}","specificationContext":"c","maxCandidates":2}`;
    const req = J(C.ProposeCandidatesRequest, rJ);
    const run = Effect.gen(function* () {
      const a = yield* (yield* C.CandidateProposer).propose(req);
      const b = yield* (yield* C.VacuityFilter).evaluate({
        moduleName: "A",
        candidates: a.candidates,
      });
      const cs = [
        { ...a.candidates[0], vacuity: b.reports[0], eliminated: false },
      ] as const;
      const c = yield* (yield* C.ProbeSynthesizer).synthesize({
        moduleName: "A",
        candidates: cs,
        maxProbes: 1,
      });
      return [String(a.candidates[0].candidateId), c.provenance] as const;
    });
    const err = C.AiScaffoldSlotError.make({
      slot: "candidate-proposer",
      message: "off",
    });
    const fail = L(C.CandidateProposer, {
      provenance: p,
      propose: () => Effect.fail(err),
    });
    const ex = (l: Layer.Layer<C.CandidateProposer>) =>
      run.pipe(Effect.provide([l, vf, pb]));
    return Effect.gen(function* () {
      assert.deepStrictEqual(yield* ex(pr("c1")), ["c1", p]);
      assert.deepStrictEqual(yield* ex(pr("c2")), ["c2", p]);
      assert.isTrue(Exit.isFailure(yield* ex(fail).pipe(Effect.exit)));
    });
  });
  it("enforces HumanLean audit metrics and Diffo qualification gates", () => {
    const decR = S.decodeUnknownResult(C.HarnessQualificationReport);
    const decC = S.decodeUnknownResult(C.CopyEnumStatus);
    must(decR(H.qualReport));
    for (const patch of [
      { plantedMutantsTotal: 0, plantedMutantsKilled: 0 },
      { buildPassed: false },
      { codecRoundTripPassed: false },
      { determinismPasses: 2 },
      { upstreamFixturesPassed: false },
      { realTargetCalled: false },
      { totalComparisons: 0, realComparisons: 0 },
      { realComparisons: 4 },
      { realComparisons: 11 },
      { plantedMutantsKilled: 18 },
      { plantedMutantsTotal: 19, plantedMutantsKilled: 18 },
      { plantedMutantsTotal: 100, plantedMutantsKilled: 94 },
      { plantedMutantsKilled: 21 },
    ])
      assert.isTrue(Result.isFailure(decR({ ...H.qualReport, ...patch })));
    must(decC({ status: "left-out", reason: "dup" }));
    const ex = { onExcessProperty: "error" } as const;
    allFail([
      decC({ status: "left-out" }),
      decC({ status: "left-out", reason: "" }),
      decC({ status: "compared", reason: "unexpected" }, ex),
    ]);
  });
  it("round-trips strict and diagnostic receipts and blocks audit-only or vacuous acceptance", () => {
    const codec = S.fromJsonString(C.VerificationReceipt);
    const strictReceipt: C.VerificationReceipt = {
      ...H.baseReceipt,
      mode: "strict",
      vacuity: [
        { name: "Arith.comm", hypothesisCount: 0, status: "unconditioned" },
        {
          name: "Arith.assoc",
          hypothesisCount: 1,
          status: "witnessed",
          witnessTheorem: "Arith.assoc_nonvacuous",
        },
      ],
    };
    const diagnosticReceipt: C.VerificationReceipt = {
      ...H.baseReceipt,
      mode: "diagnostic",
      vacuity: [
        { name: "Arith.comm", hypothesisCount: 0, status: "unconditioned" },
        {
          name: "Arith.assoc",
          hypothesisCount: 1,
          status: "witnessed",
          witnessTheorem: "Arith.assoc_nonvacuous",
        },
      ],
    };
    const rtStrict = S.decodeSync(codec)(S.encodeSync(codec)(strictReceipt));
    const rtDiag = S.decodeSync(codec)(S.encodeSync(codec)(diagnosticReceipt));
    assert.deepStrictEqual(rtStrict, strictReceipt);
    assert.deepStrictEqual(rtDiag, diagnosticReceipt);
    assert.isTrue(C.receiptDischargesAll(rtStrict));
    assert.isFalse(C.receiptDischargesAll(rtDiag));
    assert.notStrictEqual(C.receiptDigest(rtStrict), C.receiptDigest(rtDiag));
    assert.strictEqual(
      build({
        receipt: rtStrict,
        receiptDigest: C.receiptDigest(rtStrict),
      }).status,
      "verified"
    );
    assert.strictEqual(
      build({
        receipt: rtDiag,
        receiptDigest: C.receiptDigest(rtDiag),
      }).status,
      "inconclusive"
    );
    allFail([
      m({
        status: "verified",
        receipt: rtDiag,
        receiptDigest: C.receiptDigest(rtDiag),
      }),
      S.decodeResult(C.VerificationReceipt)({
        ...rtDiag,
        rung: "Kernel-Proven",
      }),
      S.decodeResult(C.VerificationReceipt)({
        ...strictReceipt,
        vacuity: [
          { name: "Arith.comm", hypothesisCount: 0, status: "unconditioned" },
          { name: "Arith.comm", hypothesisCount: 0, status: "unconditioned" },
        ],
      }),
    ]);
    const internalAxiomReceipt: C.VerificationReceipt = {
      ...H.baseReceipt,
      claims: [
        ...H.baseReceipt.claims,
        claim("Core.leak", "assumed", "expected axiom"),
      ],
    };
    assert.isFalse(C.receiptDischargesAll(internalAxiomReceipt));
    assert.strictEqual(
      build({
        receipt: internalAxiomReceipt,
        receiptDigest: C.receiptDigest(internalAxiomReceipt),
      }).status,
      "inconclusive"
    );
    const vacuousReceipt: C.VerificationReceipt = {
      ...strictReceipt,
      vacuity: [
        { name: "Arith.comm", hypothesisCount: 1, status: "vacuous" },
        {
          name: "Arith.assoc",
          hypothesisCount: 0,
          status: "unconditioned",
        },
      ],
    };
    assert.isFalse(C.receiptDischargesAll(vacuousReceipt));
    assert.strictEqual(
      build({
        receipt: vacuousReceipt,
        receiptDigest: C.receiptDigest(vacuousReceipt),
      }).status,
      "inconclusive"
    );
    assert.strictEqual(
      C.nonVacuityFailure(
        { name: "t", hypothesisCount: 0, status: "unconditioned" },
        "require-witness"
      ),
      undefined
    );
    assert.isDefined(
      C.nonVacuityFailure(
        { name: "t", hypothesisCount: 1, status: "vacuous" },
        "refute-vacuous"
      )
    );
    assert.isUndefined(
      C.nonVacuityFailure(
        { name: "t", hypothesisCount: 1, status: "unwitnessed" },
        "refute-vacuous"
      )
    );
    assert.isDefined(
      C.nonVacuityFailure(
        { name: "t", hypothesisCount: 1, status: "unwitnessed" },
        "require-witness"
      )
    );
    assert.isDefined(
      C.nonVacuityFailure(
        { name: "t", hypothesisCount: 1, status: "witnessed" },
        "require-witness"
      )
    );
    assert.isDefined(
      C.nonVacuityFailure(
        { name: "t", hypothesisCount: 1, status: "unconditioned" },
        "refute-vacuous"
      )
    );
    assert.isDefined(
      C.nonVacuityFailure(
        { name: "t", hypothesisCount: 0, status: "vacuous" },
        "refute-vacuous"
      )
    );
    assert.deepStrictEqual(
      C.checkReceiptEvidenceStructure({
        moduleName: "Arith",
        specHash: h("s"),
        backend: "lean4",
        toolchain: H.PIN.toolchain,
        artifactDigest: h("a"),
        extractionDigest: h("e"),
        vectorsDigest: h("v"),
        theorems: [H.thmPin()],
        receipt: rtDiag,
        expectedReceiptDigest: C.receiptDigest(rtDiag),
      }),
      Result.fail("diagnostic-receipt-rejected")
    );
    assert.deepStrictEqual(
      C.checkReceiptEvidenceStructure({
        moduleName: "Arith",
        specHash: h("s"),
        backend: "lean4",
        toolchain: H.PIN.toolchain,
        artifactDigest: h("a"),
        extractionDigest: h("e"),
        vectorsDigest: h("v"),
        theorems: [H.thmPin()],
        receipt: vacuousReceipt,
        expectedReceiptDigest: C.receiptDigest(vacuousReceipt),
      }),
      Result.fail("vacuous-theorem")
    );
  });
});
