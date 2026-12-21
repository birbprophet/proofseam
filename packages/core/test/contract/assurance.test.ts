import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as H from "./helpers.ts";

const { allFail, h, mkManifest: m, must } = H;
const { ax, claim, mkL, rt } = H.F;

describe("AssuranceManifest", () => {
  it("hashes canonically regardless of input order and round-trips", () => {
    const base = must(m());
    const reordered = must(
      m({
        specSources: Arr.reverse(H.manifestInput.specSources),
        theorems: Arr.reverse(H.manifestInput.theorems),
        artifacts: Arr.reverse(H.manifestInput.artifacts),
        differentialVectors: Arr.reverse(H.manifestInput.differentialVectors),
        allowedExternalDeps: [],
      })
    );
    assert.isTrue(
      JSON.stringify(reordered) === JSON.stringify(base) &&
        base.status === "verified" &&
        base.vectorCount === 1 &&
        C.receiptDigest({
          ...H.baseReceipt,
          claims: Arr.reverse(H.baseReceipt.claims),
        }) === C.receiptDigest(H.baseReceipt)
    );
    rt(C.AssuranceManifest, base);
    const sig = {
      name: "Arith.comm",
      statementHash: h("s"),
      statement: "T",
      allowedAxioms: ["propext", "Quot.sound", "propext"],
    };
    assert.isTrue(
      C.theoremSignatureDigest(sig) ===
        C.theoremSignatureDigest({
          ...sig,
          allowedAxioms: ["Quot.sound", "propext"],
        }) &&
        S.is(C.AssuranceSource)({ path: "a", digest: h("a") }) &&
        S.is(C.AssuranceArtifact)({
          path: "a",
          role: "verified",
          digest: h("a"),
        }) &&
        S.is(C.AssuranceTheorem)({ name: "t", digest: h("t") }) &&
        S.is(C.TheoremSignature)(sig)
    );
  });

  it("seals verified manifests only with matching evidence and rejects tampering", () => {
    assert.isTrue(
      must(m()).status === "verified" &&
        must(m(H.emptyProof)).status === "inconclusive"
    );
    const unproved = {
      ...H.baseReceipt,
      claims: [claim("Arith.comm", "assumed"), claim("Arith.assoc")],
    };
    assert.isTrue(
      must(m({ receipt: unproved, receiptDigest: C.receiptDigest(unproved) }))
        .status === "inconclusive" &&
        must(m({ receipt: H.baseReceipt, receiptDigest: h("other") }))
          .status === "inconclusive"
    );
    allFail([
      mkL("verified", false, [ax("ax:p")]),
      mkL("verified", true, []),
      mkL("verified", true, [ax("asmp:a", "assumption")]),
      mkL("verified", true, [{ ...ax("ax:p"), trustStatus: "unreviewed" }]),
      mkL("verified", true, [ax("a"), ax("a")]),
      m({ ...H.emptyProof, status: "verified" }),
    ]);
    const base = must(m());
    assert.isTrue(
      !S.is(C.AssuranceManifest)({ ...base, manifestDigest: h("bad") }) &&
        !S.is(C.AssuranceManifest)({ ...base, vectorCount: 0 }) &&
        Result.isFailure(
          S.decodeUnknownResult(C.AssuranceManifest)(
            { ...base, extra: true },
            { onExcessProperty: "error" }
          )
        )
    );
  });

  it("enforces assumption and intent ledger digests", () => {
    const ledger = must(mkL("assumed", true, [ax("b"), ax("a")]));
    const entry = (seamId: string) => ({
      symbolId: "fn",
      seamId,
      justification: "j",
      approvedBy: "o",
      evidenceDigest: h("e"),
    });
    const intent = must(C.makeIntentLedger([entry("b"), entry("a")]));
    assert.isTrue(
      ledger.entries[0]?.id === "a" &&
        S.is(C.AssumptionsLedger)(ledger) &&
        !S.is(C.AssumptionsLedger)({ ...ledger, ledgerDigest: h("bad") }) &&
        !S.is(C.AssumptionsLedger)({
          ...ledger,
          entries: [ax("a"), ax("a")],
        }) &&
        Result.isFailure(
          C.makeAssumptionsLedger({
            status: "assumed",
            sealed: true,
            entries: [{ ...ax("a"), scope: "" }],
          })
        ) &&
        intent.entries[0]?.seamId === "a" &&
        !S.is(C.IntentLedger)({ ...intent, ledgerDigest: h("bad") }) &&
        S.is(C.DifferentialVectorDigest)({
          caseId: S.decodeSync(C.CaseId)("v"),
          digest: h("d"),
        })
    );
  });
});
