import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as H from "./helpers.ts";

const { h, must } = H;
const { rt, tamperHits } = H.F;

const PINNED_STATEMENT = "∀ a b : Nat, a + b = b + a";
const guaranteeHash = C.guaranteeStatementHash(PINNED_STATEMENT);

const baseAnchorInput: C.ContractAnchorInput = {
  anchorModule: "proofseam.anchor",
  guaranteeSymbol: "Proofseam.Anchor.samplePinnedSpec",
  targetSymbol: "Proofseam.Anchor.sample_anchored_v2",
  guaranteeHash,
  proofMode: "rfl",
};

const baseAnchor = must(C.makeContractAnchor(baseAnchorInput));

const baseCandidate: C.AnchorCandidate = {
  anchorModule: baseAnchor.anchorModule,
  guaranteeSymbol: baseAnchor.guaranteeSymbol,
  targetSymbol: baseAnchor.targetSymbol,
  observedGuaranteeHash: baseAnchor.guaranteeHash,
  proofMode: "rfl",
  anchorVerified: true,
};

describe("ContractAnchor and rfl verification", () => {
  it("accepts a behavior-preserving refactor bound to the pinned guarantee", () => {
    assert.strictEqual(baseAnchor.schemaVersion, "contract-anchor/1");
    rt(C.ContractAnchor, baseAnchor);
    assert.deepStrictEqual(tamperHits(C.ContractAnchor, baseAnchor), []);

    const result = C.verifyContractAnchor(baseAnchor, baseCandidate);
    assert.strictEqual(
      C.verifyContractAnchor(baseCandidate)(baseAnchor).resultDigest,
      result.resultDigest
    );
    assert.strictEqual(result.schemaVersion, "contract-anchor-result/1");
    assert.strictEqual(result.status, "verified");
    assert.isTrue(result.verified);
    assert.strictEqual(result.anchorDigest, baseAnchor.anchorDigest);
    assert.strictEqual(result.guaranteeHash, guaranteeHash);
    assert.strictEqual(result.proofMode, "rfl");
    assert.deepStrictEqual(result.refusals, []);
    rt(C.AnchorVerificationResult, result);
    assert.deepStrictEqual(tamperHits(C.AnchorVerificationResult, result), []);
  });

  it("computes deterministic domain-separated guarantee statement hashes", () => {
    assert.strictEqual(
      C.guaranteeStatementHash(PINNED_STATEMENT),
      guaranteeHash
    );
    assert.notStrictEqual(
      C.guaranteeStatementHash("∀ a b : Nat, 0 < a → a + b = b + a"),
      guaranteeHash
    );
    assert.notStrictEqual(guaranteeHash, h(PINNED_STATEMENT));
  });

  it("fails closed on digest comparison for mismatches and malformed inputs", () => {
    assert.isTrue(C.guaranteeHashesMatch(guaranteeHash, guaranteeHash));
    assert.isTrue(C.guaranteeHashesMatch(guaranteeHash)(guaranteeHash));
    assert.isFalse(
      C.guaranteeHashesMatch(
        guaranteeHash,
        C.guaranteeStatementHash("∀ a b : Nat, a + b + 1 = b + a + 1")
      )
    );
    assert.isFalse(
      C.guaranteeHashesMatch(guaranteeHash, Str.toUpperCase(guaranteeHash))
    );
    assert.isFalse(C.guaranteeHashesMatch(guaranteeHash, "sha256:abcd"));
    assert.isFalse(C.guaranteeHashesMatch(guaranteeHash, null));
    assert.isFalse(C.guaranteeHashesMatch(undefined, guaranteeHash));
  });

  it("rejects non-rfl proof modes, excess properties, bad UTF-16, and tampered digests", () => {
    const rejections: ReadonlyArray<Result.Result<unknown, unknown>> = [
      C.decodeContractAnchor({ ...baseAnchor, proofMode: "simp" }),
      C.decodeContractAnchor({ ...baseAnchor, proofMode: "propext" }),
      C.decodeContractAnchor({ ...baseAnchor, proofMode: "sorry" }),
      C.decodeContractAnchor({ ...baseAnchor, extra: true }),
      C.decodeContractAnchor({ ...baseAnchor, anchorDigest: h("wrong") }),
      C.decodeContractAnchor({ ...baseAnchor, guaranteeHash: "not-a-digest" }),
      C.decodeContractAnchor({
        ...baseAnchor,
        anchorModule: "",
      }),
      C.decodeContractAnchor({
        ...baseAnchor,
        guaranteeSymbol: "bad\uD800",
      }),
      C.decodeAnchorCandidate({ ...baseCandidate, extra: 1 }),
      C.decodeAnchorCandidate({
        ...baseCandidate,
        observedGuaranteeHash: "sha256:1234",
      }),
      C.decodeAnchorVerificationResult({
        ...C.verifyContractAnchor(baseAnchor, baseCandidate),
        verified: false,
      }),
    ];
    assert.isTrue(Arr.every(rejections, (r) => Result.isFailure(r)));
    assert.isTrue(
      Result.isFailure(
        C.makeContractAnchor({
          ...baseAnchorInput,
          targetSymbol: "",
        })
      )
    );
  });

  it("fails closed on signature drift, weakened guarantee, symbol drift, and unverified rfl", () => {
    const cases: ReadonlyArray<
      readonly [string, C.AnchorCandidate, ReadonlyArray<C.AnchorRefusalReason>]
    > = [
      [
        "weakened guarantee hash",
        {
          ...baseCandidate,
          observedGuaranteeHash: C.guaranteeStatementHash(
            "∀ a b : Nat, 0 < a → a + b = b + a"
          ),
        },
        ["guarantee-hash-mismatch"],
      ],
      [
        "anchor module drift",
        { ...baseCandidate, anchorModule: "other.anchor" },
        ["anchor-module-mismatch"],
      ],
      [
        "guarantee symbol drift",
        { ...baseCandidate, guaranteeSymbol: "Other.weakened" },
        ["guarantee-symbol-mismatch"],
      ],
      [
        "target symbol drift",
        { ...baseCandidate, targetSymbol: "Proofseam.Anchor.other" },
        ["target-symbol-mismatch"],
      ],
      [
        "unsupported proof mode",
        { ...baseCandidate, proofMode: "propext" },
        ["proof-mode-mismatch"],
      ],
      [
        "unverified anchor flag",
        { ...baseCandidate, anchorVerified: false },
        ["anchor-not-verified"],
      ],
      [
        "multiple simultaneous drifts sorted canonically",
        {
          ...baseCandidate,
          targetSymbol: "Drifted.target",
          proofMode: "simp",
          anchorVerified: false,
        },
        [
          "anchor-not-verified",
          "proof-mode-mismatch",
          "target-symbol-mismatch",
        ],
      ],
    ];

    for (const [label, candidate, expectedRefusals] of cases) {
      const result = C.verifyContractAnchor(baseAnchor, candidate);
      assert.strictEqual(result.status, "rejected", label);
      assert.isFalse(result.verified, label);
      assert.strictEqual(result.anchorDigest, baseAnchor.anchorDigest, label);
      assert.strictEqual(result.guaranteeHash, guaranteeHash, label);
      assert.strictEqual(result.proofMode, "rfl", label);
      assert.deepStrictEqual(
        [...result.refusals],
        [...expectedRefusals],
        label
      );
      rt(C.AnchorVerificationResult, result);
      assert.deepStrictEqual(
        tamperHits(C.AnchorVerificationResult, result),
        [],
        label
      );
    }
  });

  it("fails closed when anchor or candidate envelopes are malformed", () => {
    const badAnchor = C.verifyContractAnchor(
      { ...baseAnchor, anchorDigest: h("forged") },
      baseCandidate
    );
    assert.strictEqual(badAnchor.status, "rejected");
    assert.isFalse(badAnchor.verified);
    assert.strictEqual(badAnchor.anchorDigest, undefined);
    assert.strictEqual(badAnchor.guaranteeHash, undefined);
    assert.strictEqual(badAnchor.proofMode, undefined);
    assert.deepStrictEqual([...badAnchor.refusals], ["invalid-anchor"]);
    rt(C.AnchorVerificationResult, badAnchor);

    const badCandidate = C.verifyContractAnchor(baseAnchor, {
      ...baseCandidate,
      extra: "smuggled",
    });
    assert.strictEqual(badCandidate.status, "rejected");
    assert.isFalse(badCandidate.verified);
    assert.strictEqual(badCandidate.anchorDigest, baseAnchor.anchorDigest);
    assert.deepStrictEqual([...badCandidate.refusals], ["invalid-candidate"]);
    rt(C.AnchorVerificationResult, badCandidate);

    const bothBad = C.verifyContractAnchor(null, null);
    assert.strictEqual(bothBad.status, "rejected");
    assert.isFalse(bothBad.verified);
    assert.deepStrictEqual(
      [...bothBad.refusals],
      ["invalid-anchor", "invalid-candidate"]
    );
    rt(C.AnchorVerificationResult, bothBad);

    const rejected = C.verifyContractAnchor(baseAnchor, {
      ...baseCandidate,
      anchorVerified: false,
      targetSymbol: "Drifted.target",
    });
    assert.isTrue(
      Result.isFailure(
        C.decodeAnchorVerificationResult({
          ...rejected,
          refusals: Arr.reverse([...rejected.refusals]),
        })
      )
    );
  });
});
