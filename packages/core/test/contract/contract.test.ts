import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as H from "./helpers.ts";

const { allFail, h, must } = H;
const { claim, rt } = H.F;

describe("@proofseam/core/contract", () => {
  it("enforces receipt budgets, vacuity outcomes, and surface counts", () => {
    const r = H.baseReceipt;
    assert.isTrue(
      C.withinAuditBudget(r) &&
        !C.withinAuditBudget({
          ...r,
          tcbLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC + 1,
        }) &&
        C.receiptDischargesAll(r) &&
        !C.receiptDischargesAll({
          ...r,
          claims: [claim("Arith.comm"), claim("Arith.assoc", "assumed")],
        })
    );
    assert.isTrue(
      C.countByStatus(r, "proven") === 2 && C.countByStatus(r, "assumed") === 0
    );
    const outcome = {
      name: "t",
      hypothesisCount: 1,
      status: "witnessed" as const,
      witnessTheorem: "w",
    };
    assert.isTrue(
      C.nonVacuityFailure(outcome, "require-witness") === undefined &&
        C.nonVacuityFailure(
          { name: "t", hypothesisCount: 1, status: "witnessed" },
          "require-witness"
        ) !== undefined &&
        C.nonVacuityFailure(
          { ...outcome, status: "vacuous" },
          "refute-vacuous"
        ) !== undefined &&
        S.is(C.VerificationReceipt)({ ...r, rung: "Kernel-Proven" }) &&
        !S.is(C.VerificationReceipt)({
          ...r,
          rung: "Kernel-Proven",
          theoremCount: 0,
        }) &&
        S.is(C.WellFormedString)("ok") &&
        !S.is(C.WellFormedString)("") &&
        !S.is(C.WellFormedString)("\uD800") &&
        S.is(C.WellFormedText)("")
    );
  });

  it("enforces SeamIrModule, decimals, --compare, CEGIS, and trajectory/1", () => {
    const vac = {
      candidateId: S.decodeSync(C.CandidateId)("c1"),
      preAndPostSat: true,
      preAndNotPostSat: true,
      mutantsTotal: 10,
      mutantsKilled: 9,
    };
    assert.isTrue(
      S.is(C.VacuityReport)(vac) &&
        !S.is(C.VacuityReport)({ ...vac, mutantsKilled: 11 })
    );
    const tr = `{"schemaVersion":"trajectory/1","trajectoryId":"t1","runId":"r1","moduleName":"A","promptHash":"h","initialCandidates":5,"rounds":[{"round":1,"probeId":"p3","chosenOutcomeJson":"0","candidatesBefore":5,"candidatesAfter":1,"compilerDiagnostics":[]}],"outcome":"sealed","sealedSpecHash":"s1","vacuousFiltered":1,"tcbLoc":640,"recordedAtIso":"2026-12-10T05:00:00Z"}`;
    const decodeTr = (raw: string) =>
      Result.isSuccess(
        S.decodeResult(S.fromJsonString(C.CegisTrajectoryRecord))(raw)
      );
    assert.isTrue(
      decodeTr(tr) &&
        !decodeTr(
          Str.replace("2026-12-10T05:00:00Z", "2026-02-30T00:00:00Z")(tr)
        ) &&
        !decodeTr(Str.replace('"s1"', "null")(tr))
    );
  });

  it("computes deterministic toolchain-pinned Merkle cache keys and rejects invalid DAGs", () => {
    const id = (raw: string) => S.decodeSync(C.DepNodeId)(raw);
    const errOf = <A, E>(r: Result.Result<A, E>): E =>
      Result.isFailure(r) ? r.failure : assert.fail("err");
    const m = (r: string, b: string, ds: ReadonlyArray<string> = []) => ({
      id: id(r),
      kind: "module" as const,
      contentHash: h(b),
      deps: Arr.map(ds, id),
    });
    const pin = { ...H.PIN, kernelVersion: "leanchecker:v4.36.0" } as const;
    const k = (
      nodes: ReadonlyArray<C.DepNode>,
      t: string,
      p: C.ToolchainPin = pin
    ) => C.computeMerkleCacheKey({ nodes, targetId: id(t), pin: p });
    const base = [m("s", "s1"), m("a", "a1"), m("m", "m1", ["s", "a"])];
    const k1 = must(k(base, "m"));
    assert.deepStrictEqual(
      k1,
      must(k([m("m", "m1", ["a", "s"]), m("a", "a1"), m("s", "s1")], "m"))
    );
    rt(C.MerkleCacheKey, k1);
    const alt = must(
      k(base, "m", { ...pin, toolchain: "leanprover/lean4:v4.37.0" })
    );
    assert.isTrue(
      alt.closureHash === k1.closureHash && alt.cacheKey !== k1.cacheKey
    );
    for (const [res, tag] of [
      [k([m("a", "1"), m("a", "2")], "a"), "DuplicateNode"],
      [k([], "missing"), "MissingNode"],
      [k([m("a", "1", ["a"])], "a"), "CycleDetected"],
      [k(base, "m", { ...pin, kernelVersion: "v\uDC00" }), "IllFormedString"],
    ] as const) {
      const err = errOf(res);
      assert.isTrue(
        err._tag === tag &&
          Result.isSuccess(S.decodeResult(C.MerkleDagError)(err))
      );
    }
    allFail([
      S.decodeResult(C.Sha256Digest)("sha256:bad"),
      S.decodeResult(C.DepNode)(m("a", "1", ["a"])),
      S.decodeResult(C.ToolchainPin)({ ...pin, kernelVersion: "v\uDC00" }),
    ]);
    assert.strictEqual(h("abc").length, 71);
  });

  it("explains PROOFSEAM_* codes and enforces monotonic baseline ratchet", () => {
    assert.isTrue(
      Arr.every(C.ProofseamDiagnosticCode.literals, (k) =>
        Option.isSome(C.explainDiagnostic(k))
      ) && Option.isNone(C.explainDiagnostic("NONE"))
    );
    const baseline = must(
      C.makeBaselineManifest([
        { file: "b.ts", codes: ["PROOFSEAM_NONDETERMINISM"] },
        { file: "a.lean", codes: ["PROOFSEAM_FORBIDDEN_SYNTAX"] },
      ])
    );
    const finding = (
      file: string,
      code: C.ProofseamDiagnosticCode
    ): C.DiagnosticFinding => ({
      code,
      severity: "error",
      file,
      message: "m",
    });
    const r1 = C.ratchetBaseline({
      baseline,
      findings: [finding("a.lean", "PROOFSEAM_FORBIDDEN_SYNTAX")],
    });
    const r2 = C.ratchetBaseline({
      baseline,
      findings: [
        finding("b.ts", "PROOFSEAM_UNSAFE_CODE"),
        finding("n.ts", "PROOFSEAM_NONDETERMINISM"),
      ],
    });
    assert.isTrue(
      S.is(C.BaselineManifest)(baseline) &&
        r1.ok &&
        r1.resolved[0] === "b.ts" &&
        !r2.ok &&
        r2.addedUnsealed[0] === "n.ts" &&
        !S.is(C.BaselineManifest)({ ...baseline, digest: h("bad") })
    );
  });

  it("round-trips audit and wire schemas", () => {
    const audit = H.F.J(
      C.AuditSurfaceMetrics,
      `{"customDefCount":1,"atomicAssumptionCount":4,"internalAxiomViolations":["Core.x"],"specAndAssumptionsLoc":10,"proofMachineryLoc":5}`
    );
    rt(C.AuditSurfaceMetrics, audit);
    const none = { _tag: "none" } as const;
    const rep = { _tag: "ok", value: none } as const;
    assert.isTrue(
      S.is(C.CompiledDefAuditEntry)({
        name: "f",
        moduleName: "m",
        kind: "def",
        bodyDigest: h("b"),
        referencedByTheorems: ["t"],
        copyStatus: { status: "left-out", reason: "dead" },
        duplicateCopies: [],
      }) &&
        S.is(C.CopyEnumStatus)({ status: "compared" }) &&
        !S.is(C.CopyEnumStatus)({ status: "left-out" }) &&
        S.is(C.TaggedValue)(H.F.J(C.TaggedValue, '{"_tag":"none"}')) &&
        S.is(C.WorkerRequest)({ _tag: "echo", value: none }) &&
        S.is(C.WorkerReply)(rep) &&
        S.is(C.HarnessCheckReport)(
          H.F.J(
            C.HarnessCheckReport,
            `{"preflight":true,"codecEcho":true,"determinism":true,"fixtureCitation":true,"targetInvocation":true,"acceptanceRate":true,"mutantKill":true,"failures":[],"acceptRate":1,"mutantKillRate":0.95,"plantedMutantsTotal":1,"plantedMutantsKilled":1,"durationMs":5}`
          )
        ) &&
        S.is(C.DifferentialSummary)(
          H.F.J(
            C.DifferentialSummary,
            `{"total":2,"accepted":2,"agreed":1,"discrepancies":1,"acceptRate":1,"mutantKillRate":null,"durationMs":5,"counterexamples":[{"kind":"value_mismatch","shrunk":{"_tag":"none"},"left":{"_tag":"ok","value":{"_tag":"none"}},"right":{"_tag":"ok","value":{"_tag":"none"}},"steps":1}]}`
          )
        )
    );
  });
});
