import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as H from "./helpers.ts";

const { errOf, h, must } = H;
const tc = H.PIN.toolchain;
const caseId = S.decodeSync(C.CaseId);
const vectors = [
  { caseId: caseId("v2"), inputJson: '{"a":2}', expectedJson: "2" },
  { caseId: caseId("v1"), inputJson: '{"a":1}', expectedJson: "1" },
] as const;
const thm = {
  name: "ArithEquiv.checked_add_u64_equiv",
  statementHash: h("forall a b, extracted a b = ok (spec a b)"),
  statement: "∀ (a b : U64), extracted a b = Result.ok (spec a b)",
  allowedAxioms: ["Quot.sound", "propext"],
};
const thmPin = { name: thm.name, digest: C.theoremSignatureDigest(thm) };
const mkEvidence = (wasmChecked = true) => {
  const body = {
    schemaVersion: "rust-equiv-evidence/1" as const,
    moduleName: "Proofseam.Arith",
    kind: "no-std-rust" as const,
    artifactDigest: h("rust-bytes"),
    extractionDigest: h("aeneas-lean-bytes"),
    theoremDigest: thmPin.digest,
    vectorsDigest: C.differentialVectorsDigest(vectors),
    specHash: h("canonical-spec"),
    toolchain: tc,
    wasmChecked,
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
const ev = mkEvidence();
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
type CheckIn = Parameters<typeof C.checkReceiptEvidenceStructure>[0];
const ci = (p: Partial<CheckIn>): CheckIn => ({ ...checkInput, ...p });
const wr = (p: Partial<C.VerificationReceipt>): CheckIn => {
  const r = { ...validReceipt, ...p };
  return {
    ...checkInput,
    receipt: r,
    expectedReceiptDigest: C.receiptDigest(r),
  };
};
const noWasmReceipt: C.VerificationReceipt = {
  ...validReceipt,
  claims: [
    { name: thmPin.name, status: "proven", evidence: mkEvidence(false).raw },
  ],
};

describe("RealizationEvidenceBinding and structural receipt checks", () => {
  it("rejects extra keys, non-canonical JSON, and tampering", () => {
    assert.isTrue(
      !S.is(C.RealizationKind)("custom-abi") &&
        C.differentialVectorsDigest(vectors) ===
          C.differentialVectorsDigest(Arr.reverse(vectors)) &&
        JSON.stringify(C.checkedDifferentialVectorsDigest([])) ===
          JSON.stringify(Result.fail("empty-vectors")) &&
        JSON.stringify(
          C.checkedDifferentialVectorsDigest([vectors[0], vectors[0]])
        ) === JSON.stringify(Result.fail("duplicate-case-id")) &&
        C.checkedDifferentialVectorsDigest(vectors)._tag === "Success" &&
        C.parseRealizationEvidence("wrong-prefix:{}")._tag === "Failure" &&
        Result.isFailure(
          C.parseRealizationEvidence(
            `proofseam:rust-equiv/1:${JSON.stringify({ ...ev.obj, proven: true })}`
          )
        ) &&
        C.parseRealizationEvidence(
          `proofseam:rust-equiv/1:${JSON.stringify({ evidenceDigest: ev.digest, ...ev.body })}`
        )._tag === "Failure" &&
        Result.isFailure(
          S.decodeUnknownResult(C.RealizationEvidenceBinding)({
            ...baseBinding,
            axioms: ["sorryAx"],
          })
        ) &&
        S.is(C.KernelAxiom)("propext") &&
        Arr.every(C.STANDARD_KERNEL_AXIOMS, S.is(C.KernelAxiom)) &&
        !S.is(C.CaseId)("")
    );
  });

  it("enforces receipt binding, policy, and exact failure reasons", () => {
    assert.deepStrictEqual(must(C.checkReceiptEvidenceStructure(checkInput)), [
      baseBinding,
    ]);
    const claim = {
      name: thmPin.name,
      status: "proven" as const,
      evidence: ev.raw,
    };
    const cases: ReadonlyArray<readonly [CheckIn, string]> = [
      [ci({ expectedReceiptDigest: h("bad") }), "receipt-digest-mismatch"],
      [ci({ maxTcbLoc: 0 }), "invalid-policy"],
      [wr({ mode: "diagnostic" }), "diagnostic-receipt-rejected"],
      [wr({ backend: "independent-kernel" }), "receipt-backend-mismatch"],
      [wr({ moduleName: "Other" }), "receipt-module-mismatch"],
      [wr({ specHash: h("other") }), "receipt-spec-mismatch"],
      [wr({ toolchain: "other" }), "receipt-toolchain-mismatch"],
      [wr({ claims: [claim, claim] }), "duplicate-claim"],
      [ci({ theorems: [] }), "missing-theorems"],
      [wr({ claims: [claim], theoremCount: 2 }), "theorem-count-mismatch"],
      [ci({ allowedAxioms: ["propext"] }), "disallowed-axiom-policy"],
      [
        wr({ tcbLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC + 1 }),
        "audit-budget-exceeded",
      ],
      [
        wr({ vacuity: [{ name: "t", hypothesisCount: 1, status: "vacuous" }] }),
        "vacuous-theorem",
      ],
      [
        {
          ...checkInput,
          receipt: noWasmReceipt,
          expectedReceiptDigest: C.receiptDigest(noWasmReceipt),
        },
        "wasm-check-required",
      ],
    ];
    assert.deepStrictEqual(
      Arr.map(cases, ([i]) => errOf(C.checkReceiptEvidenceStructure(i))),
      Arr.map(cases, ([, e]) => e)
    );
  });
});
