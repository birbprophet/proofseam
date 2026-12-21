import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

export const h = C.sha256Digest;
export const PIN = {
  toolchain: "leanprover/lean4:v4.36.0",
  backend: "lean4",
  kernelVersion: "leanprover/lean4:v4.36.0",
} as const;
export const must = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail("expected success");
export const errOf = <A, E>(r: Result.Result<A, E>): E =>
  Result.isFailure(r) ? r.failure : assert.fail("expected failure");
export const allFail = (rs: ReadonlyArray<Result.Result<unknown, unknown>>) =>
  assert.isTrue(Arr.every(rs, Result.isFailure));
export const F = {
  J: <A, E>(s: S.Codec<A, E>, raw: string) =>
    S.decodeSync(S.fromJsonString(s))(raw),
  rt: <A, E>(s: S.Codec<A, E>, v: A) => {
    const c = S.fromJsonString(s);
    assert.deepStrictEqual(S.decodeSync(c)(S.encodeSync(c)(v)), v);
  },
  claim: (name: string, status: C.SurfaceStatus = "proven") => ({
    name,
    status,
    evidence: name,
  }),
  ax: (id: string, kind: C.AssumptionKind = "axiom") => ({
    id,
    kind,
    scope: "A.c",
    statement: "ax",
    evidence: "l",
  }),
  mkL: (
    status: C.AssuranceStatus,
    sealed: boolean,
    entries: ReadonlyArray<C.AssumptionEntry>
  ) => C.makeAssumptionsLedger({ status, sealed, entries }),
};
export const baseReceipt: C.VerificationReceipt = F.J(
  C.VerificationReceipt,
  `{"moduleName":"Arith","specHash":"${h("spec")}","backend":"lean4","toolchain":"${PIN.toolchain}","tcbLoc":950,"deBruijnBudgetLoc":${String(C.DEFAULT_DE_BRUIJN_BUDGET_LOC)},"theoremCount":2,"claims":[{"name":"Arith.comm","status":"proven","evidence":"Arith.comm"},{"name":"Arith.assoc","status":"proven","evidence":"Arith.assoc"}]}`
);
export const manifestInput = {
  moduleName: "Arith",
  specSources: [{ path: "Spec.lean", digest: h("spec") }],
  theorems: [
    { name: "Arith.comm", digest: h("t1") },
    { name: "Arith.assoc", digest: h("t2") },
  ],
  receiptDigest: C.receiptDigest(baseReceipt),
  artifacts: [{ path: "a.ts", role: "realized" as const, digest: h("art") }],
  toolchain: PIN,
  assumptions: must(F.mkL("verified", true, [F.ax("ax:p"), F.ax("ax:q")])),
  intent: must(C.makeIntentLedger([])),
  differentialVectors: [
    { caseId: S.decodeSync(C.CaseId)("v1"), digest: h("v") },
  ],
};
export type Patch = Partial<Parameters<typeof C.makeAssuranceManifest>[0]>;
export const mkManifest = (p: Patch = {}) =>
  C.makeAssuranceManifest({ ...manifestInput, ...p });
export const emptyProof: Patch = {
  theorems: [],
  artifacts: [],
  assumptions: must(F.mkL("verified", true, [F.ax("pre:n", "precondition")])),
  receiptDigest: h("receipt"),
};
