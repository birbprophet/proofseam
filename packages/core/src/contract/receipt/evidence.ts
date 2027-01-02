import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  Sha256Digest as H,
  VerifierBackendKind,
  kit,
  strict,
} from "../text.ts";
import { receiptDigest } from "./digest.ts";
import { AssuranceTheorem } from "./manifest.ts";
import {
  RealizationKind,
  KernelAxiom,
  RealizationEvidenceBinding,
  STANDARD_KERNEL_AXIOMS,
  parseRealizationEvidence,
} from "./realization.ts";
import {
  VerificationReceipt,
  DEFAULT_DE_BRUIJN_BUDGET_LOC,
  vacuityOk,
  withinAuditBudget,
} from "./verification.ts";

const { uniqueBy } = kit;
export const checkReceiptEvidenceStructure = (input: {
  readonly moduleName: string;
  readonly kind?: RealizationKind;
  readonly specHash: H;
  readonly backend: VerifierBackendKind;
  readonly toolchain: string;
  readonly artifactDigest: H;
  readonly extractionDigest: H;
  readonly vectorsDigest: H;
  readonly theorems: ReadonlyArray<typeof AssuranceTheorem.Type>;
  readonly receipt: VerificationReceipt;
  readonly expectedReceiptDigest: H;
  readonly allowedAxioms?: ReadonlyArray<KernelAxiom>;
  readonly maxTcbLoc?: number;
}): Result.Result<ReadonlyArray<RealizationEvidenceBinding>, string> => {
  if (!S.is(H)(input.expectedReceiptDigest))
    return Result.fail("receipt-digest-mismatch");
  const maxTcb = input.maxTcbLoc ?? DEFAULT_DE_BRUIJN_BUDGET_LOC;
  if (!Number.isInteger(maxTcb) || maxTcb <= 0)
    return Result.fail("invalid-policy");
  const decoded = S.decodeResult(VerificationReceipt)(input.receipt, strict);
  if (Result.isFailure(decoded)) return Result.fail("invalid-receipt");
  const r = decoded.success;
  if (r.mode === "diagnostic")
    return Result.fail("diagnostic-receipt-rejected");
  if (!vacuityOk(r.vacuity)) return Result.fail("vacuous-theorem");
  if (
    !withinAuditBudget(r) ||
    r.tcbLoc > maxTcb ||
    r.deBruijnBudgetLoc > maxTcb
  )
    return Result.fail("audit-budget-exceeded");
  if (receiptDigest(r) !== input.expectedReceiptDigest)
    return Result.fail("receipt-digest-mismatch");
  if (r.backend !== input.backend)
    return Result.fail("receipt-backend-mismatch");
  if (r.moduleName !== input.moduleName)
    return Result.fail("receipt-module-mismatch");
  if (r.specHash !== input.specHash)
    return Result.fail("receipt-spec-mismatch");
  if (r.toolchain !== input.toolchain)
    return Result.fail("receipt-toolchain-mismatch");
  if (!uniqueBy(r.claims, (c) => c.name)) return Result.fail("duplicate-claim");
  if (input.theorems.length === 0 || !uniqueBy(input.theorems, (t) => t.name))
    return Result.fail("missing-theorems");
  if (
    r.theoremCount !== input.theorems.length ||
    r.claims.length !== input.theorems.length
  )
    return Result.fail("theorem-count-mismatch");
  const [expectedKind, policy] = [
    input.kind ?? "no-std-rust",
    new Set(input.allowedAxioms ?? STANDARD_KERNEL_AXIOMS),
  ];
  const bindings: Array<RealizationEvidenceBinding> = [];
  for (const thm of input.theorems) {
    const claim = Arr.findFirst(
      r.claims,
      (c) => c.name === thm.name && c.status === "proven"
    );
    if (claim._tag === "None") return Result.fail("missing-proven-claim");
    const parsed = parseRealizationEvidence(claim.value.evidence);
    if (Result.isFailure(parsed))
      return Result.fail("evidence-binding-mismatch");
    const b = parsed.success;
    if (!Arr.every(b.axioms, (ax) => policy.has(ax)))
      return Result.fail("disallowed-axiom-policy");
    if (!b.wasmChecked) return Result.fail("wasm-check-required");
    const ok =
      b.moduleName === input.moduleName &&
      b.kind === expectedKind &&
      b.artifactDigest === input.artifactDigest &&
      b.extractionDigest === input.extractionDigest &&
      b.theoremDigest === thm.digest &&
      b.vectorsDigest === input.vectorsDigest &&
      b.specHash === input.specHash &&
      b.toolchain === input.toolchain;
    if (!ok) return Result.fail("evidence-binding-mismatch");
    bindings.push(b);
  }
  return Result.succeed(bindings);
};
