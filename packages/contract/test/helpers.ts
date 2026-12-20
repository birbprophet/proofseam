import { assert } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const h = C.sha256Digest;
const tc = "leanprover/lean4:v4.36.0";
const pin = { toolchain: tc, backend: "lean4", kernelVersion: tc } as const;
export { pin as PIN };
export const SPEC =
  "theorem t (a b : Nat) : a + b = b + a := Nat.add_comm a b\n";
export const ua = "untrusted-ai" as const;
export const must = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail("ok");
export const fails = (r: Result.Result<unknown, unknown>) =>
  assert.isTrue(Result.isFailure(r));
export const allFail = (rs: ReadonlyArray<Result.Result<unknown, unknown>>) =>
  assert.isTrue(Arr.every(rs, Result.isFailure));

export const F = {
  J: <A, E>(s: S.Codec<A, E>, raw: string) =>
    S.decodeSync(S.fromJsonString(s))(raw),
  okJson: <A, E>(s: S.Codec<A, E>, raw: string) =>
    Result.isSuccess(S.decodeResult(S.fromJsonString(s))(raw)),
  flip: (raw: string, i: number) =>
    `${Str.slice(0, i)(raw)}${raw[i] === "0" ? "1" : "0"}${Str.slice(i + 1)(raw)}`,
  tamperRaw: (raw: string, ok: (s: string) => boolean) =>
    Arr.filter(Arr.range(0, raw.length - 1), (i) => ok(F.flip(raw, i))),
  tamperHits: <A, E>(s: S.Codec<A, E>, v: A) => {
    const c = S.fromJsonString(s);
    return F.tamperRaw(S.encodeSync(c)(v), (r) =>
      Result.isSuccess(S.decodeResult(c)(r))
    );
  },
  rt: <A, E>(s: S.Codec<A, E>, v: A) => {
    const c = S.fromJsonString(s);
    assert.deepStrictEqual(S.decodeSync(c)(S.encodeSync(c)(v)), v);
  },
  claim: (name: string, status: C.SurfaceStatus = "proven", evidence = name) =>
    ({ name, status, evidence }) as const,
  ax: (id: string, kind: C.AssumptionKind = "axiom", statement = "ax") =>
    ({ id, kind, scope: "A.c", statement, evidence: "l" }) as const,
  mkL: (
    status: C.AssuranceStatus,
    sealed: boolean,
    entries: ReadonlyArray<C.AssumptionEntry>
  ) => C.makeAssumptionsLedger({ status, sealed, entries }),
  ie: (sym: string, seam: string, dig = h("intent")) =>
    F.J(
      C.IntentLedgerEntry,
      `{"seamId":"${seam}","symbolId":"${sym}","justification":"ok","approvedBy":"o","evidenceDigest":"${dig}"}`
    ),
  vecPin: (k: string, j: string) => {
    const id = S.decodeSync(C.CaseId)(k);
    const v = { caseId: id, inputJson: j, expectedJson: j };
    return { caseId: id, digest: C.conformanceVectorDigest(v) };
  },
  aiCand: (id: string, sh = h(id)) =>
    `{"provenance":"${ua}","candidateId":"${id}","specHash":"${sh}","leanSource":"s"}`,
  aiVac: (id: string) =>
    `{"candidateId":"${id}","preAndPostSat":true,"preAndNotPostSat":true,"mutantsTotal":10,"mutantsKilled":10}`,
} as const;

const thmRaw = `{"name":"Arith.comm","statementHash":"${h("a + b = b + a")}","statement":"∀ a b : Nat, a + b = b + a","allowedAxioms":["propext","Quot.sound"]}`;
export const THM = F.J(C.TheoremSignature, thmRaw);
export const thmPin = (t = THM) => ({
  name: t.name,
  digest: C.theoremSignatureDigest(t),
});
const recRaw = `{"moduleName":"Arith","specHash":"${h(SPEC)}","backend":"lean4","toolchain":"${tc}","tcbLoc":950,"deBruijnBudgetLoc":${String(C.DEFAULT_DE_BRUIJN_BUDGET_LOC)},"theoremCount":2,"claims":[{"name":"Arith.comm","status":"proven","evidence":"comm"},{"name":"Arith.assoc","status":"proven","evidence":"assoc"}]}`;
export const baseReceipt: C.VerificationReceipt = F.J(
  C.VerificationReceipt,
  recRaw
);
const { ax, mkL, vecPin } = F;
export const verifiedLedger = must(
  mkL("verified", true, [ax("ax:p"), ax("ax:q")])
);
export const art = {
  path: "a.wasm",
  role: "verified" as const,
  digest: h(Uint8Array.from([0, 97, 115, 109, 1, 0, 0, 0])),
};
export const basic = { path: "Basic.lean", digest: h("x") };
export const [vecA, vecB] = [vecPin("v1", '{"a":1}'), vecPin("v2", '{"a":2}')];
export const manifestInput = {
  moduleName: "Arith",
  specSources: [{ path: "Spec.lean", digest: h(SPEC) }, basic],
  theorems: [thmPin(), thmPin({ ...THM, name: "Arith.assoc" })],
  receiptDigest: C.receiptDigest(baseReceipt),
  artifacts: [art, { ...art, path: "a.ts", role: "realized" as const }],
  toolchain: pin,
  assumptions: verifiedLedger,
  intent: must(C.makeIntentLedger([])),
  differentialVectors: [vecA, vecB],
};
export type Patch = Partial<Parameters<typeof C.makeAssuranceManifest>[0]>;
export const mkManifest = (p: Patch = {}) =>
  C.makeAssuranceManifest({ ...manifestInput, ...p });
export const emptyProof: Patch = {
  theorems: [],
  artifacts: [],
  assumptions: must(mkL("verified", true, [ax("pre:n", "precondition")])),
  receiptDigest: h("receipt"),
};
const amRaw =
  '{"customDefCount":1,"atomicAssumptionCount":4,"internalAxiomViolations":["Core.x"],"specAndAssumptionsLoc":10,"proofMachineryLoc":5}';
export const auditMetrics = F.J(C.AuditSurfaceMetrics, amRaw);
const qrRaw =
  '{"harnessId":"h1","buildPassed":true,"codecRoundTripPassed":true,"determinismPasses":3,"upstreamFixturesPassed":true,"realTargetCalled":true,"totalComparisons":10,"realComparisons":5,"plantedMutantsTotal":20,"plantedMutantsKilled":19}';
export const qualReport = F.J(C.HarnessQualificationReport, qrRaw);
