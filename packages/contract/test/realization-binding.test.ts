import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as H from "./helpers.ts";

const { must } = H;
const tc = H.PIN.toolchain;
const h = H.h;
const caseId = S.decodeSync(C.CaseId);
const vectors = [
  { caseId: caseId("v2"), inputJson: '{"a":2}', expectedJson: "2" },
  { caseId: caseId("v1"), inputJson: '{"a":1}', expectedJson: "1" },
] as const;
const thmSig = {
  name: "ArithEquiv.checked_add_u64_equiv",
  statementHash: h("forall a b, extracted a b = ok (spec a b)"),
  statement: "∀ (a b : U64), extracted a b = Result.ok (spec a b)",
  allowedAxioms: ["Quot.sound", "propext"],
};
const thmPin = { name: thmSig.name, digest: C.theoremSignatureDigest(thmSig) };

const mkEvidence = (overrides: {
  readonly moduleName?: string;
  readonly kind?: C.RealizationKind;
  readonly wasmChecked?: boolean;
}) => {
  const body = {
    schemaVersion: "rust-equiv-evidence/1" as const,
    moduleName: overrides.moduleName ?? "Proofseam.Arith",
    kind: overrides.kind ?? ("no-std-rust" as const),
    artifactDigest: h("rust-bytes"),
    extractionDigest: h("aeneas-lean-bytes"),
    theoremDigest: thmPin.digest,
    vectorsDigest: C.differentialVectorsDigest(vectors),
    specHash: h("canonical-spec"),
    toolchain: tc,
    wasmChecked: overrides.wasmChecked ?? true,
    axioms: ["Quot.sound", "propext"] as const,
  };
  const digest = h(
    JSON.stringify([
      "proofseam:rust-equiv-evidence/1",
      body.schemaVersion,
      body.moduleName,
      body.kind,
      body.artifactDigest,
      body.extractionDigest,
      body.theoremDigest,
      body.vectorsDigest,
      body.specHash,
      body.toolchain,
      body.wasmChecked,
      body.axioms,
    ])
  );
  const obj = { ...body, evidenceDigest: digest };
  return {
    body,
    digest,
    obj,
    raw: `proofseam:rust-equiv/1:${JSON.stringify(obj)}`,
  };
};

const ev = mkEvidence({});
const baseBinding = must(C.parseRealizationEvidence(ev.raw));
const validReceipt: C.VerificationReceipt = {
  moduleName: "Proofseam.Arith",
  specHash: baseBinding.specHash,
  backend: "lean4",
  toolchain: tc,
  tcbLoc: 120,
  deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
  theoremCount: 1,
  claims: [{ name: thmPin.name, status: "proven", evidence: ev.raw }],
};
const checkInput = {
  moduleName: "Proofseam.Arith",
  kind: "no-std-rust" as const,
  specHash: baseBinding.specHash,
  backend: "lean4" as const,
  toolchain: tc,
  artifactDigest: baseBinding.artifactDigest,
  extractionDigest: baseBinding.extractionDigest,
  vectorsDigest: baseBinding.vectorsDigest,
  theorems: [thmPin],
  receipt: validReceipt,
  expectedReceiptDigest: C.receiptDigest(validReceipt),
};

describe("RealizationEvidenceBinding and structural receipt checks", () => {
  it("rejects extra keys, non-canonical JSON, and 1-byte tampering", () => {
    assert.isFalse(S.is(C.RealizationKind)("custom-abi"));
    assert.strictEqual(
      C.differentialVectorsDigest(vectors),
      C.differentialVectorsDigest(Arr.reverse(vectors))
    );
    assert.deepStrictEqual(
      C.checkedDifferentialVectorsDigest([]),
      Result.fail("empty-vectors")
    );
    assert.deepStrictEqual(
      C.checkedDifferentialVectorsDigest([vectors[0], vectors[0]]),
      Result.fail("duplicate-case-id")
    );
    assert.deepStrictEqual(
      C.checkedDifferentialVectorsDigest(vectors),
      Result.succeed(C.differentialVectorsDigest(vectors))
    );
    const hits = H.F.tamperRaw(ev.raw, (r) =>
      Result.isSuccess(C.parseRealizationEvidence(r))
    );
    assert.deepStrictEqual(hits, []);
    assert.deepStrictEqual(
      C.parseRealizationEvidence("wrong-prefix:{}"),
      Result.fail("malformed-evidence")
    );
    const extraRes = C.parseRealizationEvidence(
      `proofseam:rust-equiv/1:${JSON.stringify({ ...ev.obj, proven: true })}`
    );
    assert.isTrue(
      Result.isFailure(extraRes) && S.isSchemaError(extraRes.failure)
    );
    assert.deepStrictEqual(
      C.parseRealizationEvidence(
        `proofseam:rust-equiv/1:${JSON.stringify({ evidenceDigest: ev.digest, ...ev.body })}`
      ),
      Result.fail("non-canonical-evidence")
    );
    assert.deepStrictEqual(
      C.parseRealizationEvidence(
        `proofseam:rust-equiv/1: ${JSON.stringify(ev.obj)}`
      ),
      Result.fail("non-canonical-evidence")
    );
    const badAxiomRes = S.decodeUnknownResult(C.RealizationEvidenceBinding)({
      ...baseBinding,
      axioms: ["sorryAx"],
    });
    assert.isTrue(
      Result.isFailure(badAxiomRes) && S.isSchemaError(badAxiomRes.failure)
    );
  });

  it("enforces moduleName, kind, wasmChecked, digests, axiom policy, unique claims, exact theorem count, and TCB budget with exact failure reasons", () => {
    assert.deepStrictEqual(must(C.checkReceiptEvidenceStructure(checkInput)), [
      baseBinding,
    ]);
    type CheckIn = Parameters<typeof C.checkReceiptEvidenceStructure>[0];
    const ci = (p: Partial<CheckIn>): CheckIn => ({ ...checkInput, ...p });
    const wr = (p: Partial<C.VerificationReceipt>): CheckIn => {
      const r: C.VerificationReceipt = { ...validReceipt, ...p };
      return {
        ...checkInput,
        receipt: r,
        expectedReceiptDigest: C.receiptDigest(r),
      };
    };
    const we = (raw: string) =>
      wr({ claims: [{ name: thmPin.name, status: "proven", evidence: raw }] });
    const cases: ReadonlyArray<readonly [CheckIn, C.ReceiptStructureFailure]> =
      [
        [ci({ expectedReceiptDigest: "" }), "receipt-digest-mismatch"],
        [ci({ expectedReceiptDigest: h("wrong") }), "receipt-digest-mismatch"],
        [ci({ maxTcbLoc: 0 }), "invalid-policy"],
        [ci({ allowedAxioms: ["propext"] }), "disallowed-axiom-policy"],
        [ci({ allowedAxioms: [] }), "disallowed-axiom-policy"],
        [ci({ maxTcbLoc: 100 }), "audit-budget-exceeded"],
        [ci({ moduleName: "OtherModule" }), "receipt-module-mismatch"],
        [ci({ kind: "schema-vectors" }), "evidence-binding-mismatch"],
        [ci({ specHash: h("other-spec") }), "receipt-spec-mismatch"],
        [
          ci({ toolchain: "leanprover/lean4:v4.35.0" }),
          "receipt-toolchain-mismatch",
        ],
        [ci({ artifactDigest: h("mutated") }), "evidence-binding-mismatch"],
        [ci({ extractionDigest: h("stale") }), "evidence-binding-mismatch"],
        [ci({ vectorsDigest: h("other") }), "evidence-binding-mismatch"],
        [
          ci({ theorems: [{ name: thmPin.name, digest: h("drifted") }] }),
          "evidence-binding-mismatch",
        ],
        [ci({ theorems: [] }), "missing-theorems"],
        [
          wr({
            claims: [
              { name: thmPin.name, status: "proven", evidence: ev.raw },
              { name: thmPin.name, status: "assumed", evidence: "conflict" },
            ],
          }),
          "duplicate-claim",
        ],
        [
          wr({
            tcbLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC + 50,
            deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC + 500,
          }),
          "audit-budget-exceeded",
        ],
        [wr({ backend: "independent-kernel" }), "receipt-backend-mismatch"],
        [wr({ theoremCount: 2 }), "theorem-count-mismatch"],
        [
          wr({
            claims: [
              { name: thmPin.name, status: "assumed", evidence: ev.raw },
            ],
          }),
          "missing-proven-claim",
        ],
        [
          we(mkEvidence({ moduleName: "Other.Module" }).raw),
          "evidence-binding-mismatch",
        ],
        [
          we(mkEvidence({ kind: "schema-vectors" }).raw),
          "evidence-binding-mismatch",
        ],
        [we(mkEvidence({ wasmChecked: false }).raw), "wasm-check-required"],
      ];
    for (const [bad, expected] of cases) {
      assert.deepStrictEqual(
        C.checkReceiptEvidenceStructure(bad),
        Result.fail(expected)
      );
    }
  });
});
