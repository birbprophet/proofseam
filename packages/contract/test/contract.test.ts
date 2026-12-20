import { createHash } from "node:crypto";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as H from "./helpers.ts";

const { allFail, fails, h, must } = H;
const { claim, J, okJson: ok, rt } = H.F;

describe("@proofseam/contract", () => {
  it("evaluates de Bruijn audit budget and surface counts", () => {
    const r: C.VerificationReceipt = {
      ...H.baseReceipt,
      moduleName: "AccountingCore",
      specHash: "sha256:spec-v1",
      theoremCount: 3,
      claims: [
        claim("conservation", "proven", "lean4"),
        claim("oracle_trust", "assumed", "tcb"),
        claim("shell_glue", "unverified", "todo"),
        claim("replay", "inconclusive", "no lake"),
      ],
    };
    const over = { ...r, tcbLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC + 1 };
    assert.isTrue(C.withinAuditBudget(r) && !C.withinAuditBudget(over));
    const ss = ["proven", "assumed", "unverified", "inconclusive"] as const;
    assert.isTrue(Arr.every(ss, (s) => C.countByStatus(r, s) === 1));
  });
  it("floors CEGIS vacuity at a 90% mutant kill ratio and refuses zero mutants", () => {
    const b = {
      candidateId: S.decodeSync(C.CandidateId)("c1"),
      preAndPostSat: true,
      preAndNotPostSat: true,
    };
    const ks = [10, 9, 8, 1, 0, 899, 900, 8106479329266891, 11, Infinity];
    const ts = [10, 10, 10, 10, 0, 1000, 1000, 9007199254740991, 10, Infinity];
    const got = Arr.zipWith(ks, ts, (mutantsKilled, mutantsTotal) =>
      C.isNonVacuous({ ...b, mutantsKilled, mutantsTotal })
    );
    const want = [true, true, false, false, false, false, true];
    assert.deepStrictEqual(got, [...want, false, false, false]);
  });
  it("rejects unpaired UTF-16 surrogates on every contract string field", () => {
    const isOk = (s: S.Codec<unknown, unknown>, u: unknown) =>
      Result.isSuccess(S.decodeUnknownResult(s)(u));
    const art = J(
      C.RealizedArtifact,
      '{"moduleName":"M","specHash":"h","kind":"schema-vectors","relativePath":"a.json","contentHash":"h","vectors":[{"caseId":"c","inputJson":"{}","expectedJson":"{}"}]}'
    );
    const [vec, c] = [art.vectors[0], claim("t", "proven", "e")];
    for (const l of ["\uD800", "x\uDC00", "\uDBFFa"])
      assert.isFalse(
        isOk(C.WellFormedString, l) ||
          isOk(C.WellFormedText, l) ||
          isOk(C.CandidateId, l) ||
          isOk(C.SurfaceClaim, { ...c, evidence: l }) ||
          isOk(C.ConformanceVector, { ...vec, expectedJson: l }) ||
          isOk(C.RealizedArtifact, { ...art, relativePath: l })
      );
    assert.isTrue(
      isOk(C.WellFormedString, "\uD83D\uDE00") &&
        isOk(C.WellFormedText, "") &&
        !isOk(C.WellFormedString, "") &&
        isOk(C.SurfaceClaim, c) &&
        isOk(C.RealizedArtifact, art)
    );
  });
  it("enforces SeamIrModule, decimals, --compare, CEGIS, and trajectory/1", () => {
    const u64 = S.decodeUnknownResult(C.scalarJsonSchema("u64"));
    const i128 = S.decodeUnknownResult(C.scalarJsonSchema("i128"));
    must(u64("18446744073709551615"));
    must(i128("-170141183460469231731687303715884105728"));
    for (const v of [42, "01", "-0", "+1", "18446744073709551616", "-1"])
      fails(u64(v));
    const ir = `{"schemaVersion":"seam-ir/1","moduleName":"Arith","constants":[{"name":"M","value":{"_tag":"u64","value":"18446744073709551615"}}],"structs":[{"name":"B","fields":[{"name":"cap","type":{"_tag":"scalar","kind":"u64"}}]}],"errors":[{"name":"E","variants":["Overflow"]}],"functions":[{"name":"add","params":[{"name":"x","type":{"_tag":"struct","name":"B"}}],"returns":{"_tag":"result","ok":{"_tag":"scalar","kind":"u64"},"err":"E"}}],"invariants":[{"name":"inv","theoremName":"A.add","description":"ok"}]}`;
    const ch = `{"challengeId":"c1","moduleName":"A","requiredTheorems":[{"name":"A.add","statementHash":"h","statement":"T","allowedAxioms":["propext"]}]}`;
    const mv = `{"_tag":"Mismatch","challengeId":"c1","theoremName":"A.add","reason":"drift","detail":"w"}`;
    const badV = `{"candidateId":"c1","preAndPostSat":true,"preAndNotPostSat":true,"mutantsTotal":2,"mutantsKilled":3}`;
    const badC = `{"candidateId":"c2","specHash":"s","leanSource":"def s := True","vacuity":{"candidateId":"c1","preAndPostSat":true,"preAndNotPostSat":true,"mutantsTotal":1,"mutantsKilled":1},"eliminated":false}`;
    const goodC = Str.replace(`"c2"`, `"c1"`)(badC);
    const badP = `{"probe":{"probeId":"px","inputJson":"1","question":"q","candidateIds":["c1","c2"]},"buckets":[{"outcomeJson":"0","candidateIds":["c1"]},{"outcomeJson":"1","candidateIds":["c1"]}]}`;
    const tr = `{"schemaVersion":"trajectory/1","trajectoryId":"t1","runId":"r1","moduleName":"A","promptHash":"h","initialCandidates":5,"rounds":[{"round":1,"probeId":"p3","chosenOutcomeJson":"0","candidatesBefore":5,"candidatesAfter":1,"compilerDiagnostics":[]}],"outcome":"sealed","sealedSpecHash":"s1","vacuousFiltered":1,"tcbLoc":640,"recordedAtIso":"2026-12-10T05:00:00Z"}`;
    const tr4 = `{"schemaVersion":"trajectory/1","trajectoryId":"t2","runId":"r2","moduleName":"A","promptHash":"h","initialCandidates":5,"rounds":[{"round":1,"probeId":"p1","chosenOutcomeJson":"0","candidatesBefore":5,"candidatesAfter":4,"compilerDiagnostics":[]},{"round":2,"probeId":"p2","chosenOutcomeJson":"0","candidatesBefore":4,"candidatesAfter":3,"compilerDiagnostics":[]},{"round":3,"probeId":"p3","chosenOutcomeJson":"0","candidatesBefore":3,"candidatesAfter":2,"compilerDiagnostics":[]},{"round":4,"probeId":"p4","chosenOutcomeJson":"0","candidatesBefore":2,"candidatesAfter":1,"compilerDiagnostics":[]}],"outcome":"sealed","sealedSpecHash":"s1","vacuousFiltered":0,"tcbLoc":640,"recordedAtIso":"2026-12-10T05:00:00Z"}`;
    const vac = J(C.VacuityReport, Str.replace("3", "2")(badV));
    const rep = Str.replace;
    assert.isTrue(
      ok(C.SeamIrModule, ir) &&
        ok(C.StatementChallenge, ch) &&
        ok(C.CompareVerdict, mv) &&
        C.isNonVacuous(vac) &&
        ok(C.CegisTrajectoryRecord, tr) &&
        ok(
          C.CegisTrajectoryRecord,
          rep("2026-12-10T05:00:00Z", "2024-02-29T00:00:00.123Z")(tr)
        ) &&
        ok(C.CegisCandidate, goodC)
    );
    assert.isFalse(
      ok(C.SeamIrModule, rep(`"name":"B"}`, `"name":"X"}`)(ir)) ||
        ok(C.SeamIrModule, rep(`"err":"E"`, `"err":"X"`)(ir)) ||
        C.isNonVacuous({ ...vac, mutantsTotal: 0, mutantsKilled: 0 }) ||
        C.isNonVacuous({ ...vac, mutantsTotal: 10, mutantsKilled: 1 }) ||
        ok(C.SeamScalarValue, `{"_tag":"u128","value":"00"}`) ||
        ok(C.VacuityReport, badV) ||
        ok(C.CegisCandidate, badC) ||
        ok(C.ProbePartition, badP) ||
        ok(C.CegisTrajectoryRecord, tr4) ||
        ok(C.CegisTrajectoryRecord, rep(`"s1"`, "null")(tr)) ||
        ok(C.CegisTrajectoryRecord, rep("[]", `["\\uD800"]`)(tr)) ||
        ok(
          C.CegisTrajectoryRecord,
          rep("2026-12-10T05:00:00Z", "9999-99-99T99:99:99Z")(tr)
        ) ||
        ok(
          C.CegisTrajectoryRecord,
          rep("2026-12-10T05:00:00Z", "2026-02-30T00:00:00Z")(tr)
        ) ||
        ok(
          C.CegisTrajectoryRecord,
          rep("2026-12-10T05:00:00Z", "2026-12-10T05:00:00+02:00")(tr)
        ) ||
        ok(
          C.CegisTrajectoryRecord,
          rep("2026-12-10T05:00:00Z", "2026-12-10")(tr)
        ) ||
        ok(C.TaggedValue, `{"_tag":"struct","value":{"":{"_tag":"none"}}}`) ||
        ok(
          C.TaggedValue,
          `{"_tag":"struct","value":{"\\uD800":{"_tag":"none"}}}`
        ) ||
        ok(C.CegisCandidate, rep("def s", "\\uDC00")(goodC))
    );
    const parts = Arr.map(
      [
        `{"probe":{"probeId":"p0","inputJson":"1","question":"q","candidateIds":["c1","c2","c3","c4"]},"buckets":[{"outcomeJson":"0","candidateIds":["c1","c2","c3","c4"]}]}`,
        `{"probe":{"probeId":"p1","inputJson":"1","question":"q","candidateIds":["c1","c2","c3","c4"]},"buckets":[{"outcomeJson":"0","candidateIds":["c1","c2","c3"]},{"outcomeJson":"1","candidateIds":["c4"]}]}`,
        `{"probe":{"probeId":"p2","inputJson":"1","question":"q","candidateIds":["c1","c2","c3","c4"]},"buckets":[{"outcomeJson":"0","candidateIds":["c1","c2"]},{"outcomeJson":"1","candidateIds":["c3","c4"]}]}`,
        `{"probe":{"probeId":"p3","inputJson":"1","question":"q","candidateIds":["c1","c2","c3","c4"]},"buckets":[{"outcomeJson":"0","candidateIds":["c1","c2"]},{"outcomeJson":"1","candidateIds":["c3"]},{"outcomeJson":"2","candidateIds":["c4"]}]}`,
        `{"probe":{"probeId":"ps","inputJson":"1","question":"q","candidateIds":["c1","c2"]},"buckets":[{"outcomeJson":"0","candidateIds":["c1"]},{"outcomeJson":"1","candidateIds":["c2"]}]}`,
      ],
      (raw) => J(C.ProbePartition, raw)
    );
    const pick = (xs: ReadonlyArray<C.ProbePartition>) =>
      Option.getOrUndefined(C.selectBestProbe(xs))?.probe.probeId;
    const first = parts[0];
    assert.isDefined(first);
    const got = [pick([first]), pick(parts), pick(Arr.reverse(parts))];
    assert.deepStrictEqual(got, [undefined, "p3", "p3"]);
  });
  it("computes deterministic toolchain-pinned Merkle cache keys and rejects invalid DAGs", () => {
    const id = (raw: string) => S.decodeSync(C.DepNodeId)(raw);
    const d = S.decodeResult;
    const errOf = <A, E>(r: Result.Result<A, E>): E =>
      Result.isFailure(r) ? r.failure : assert.fail("err");
    const pin = { ...H.PIN, kernelVersion: "leanchecker:v4.36.0" } as const;
    const m = (r: string, b: string, ds: ReadonlyArray<string> = []) =>
      ({
        id: id(r),
        kind: "module",
        contentHash: h(b),
        deps: Arr.map(ds, id),
      }) as const;
    const k = (
      nodes: ReadonlyArray<C.DepNode>,
      t: string,
      p: C.ToolchainPin = pin
    ) => C.computeMerkleCacheKey({ nodes, targetId: id(t), pin: p });
    const ss = ["", "abc", Str.repeat(56)("a"), Str.repeat(200)("x"), "∀ s"];
    for (const s of ss) {
      const exp = `sha256:${createHash("sha256").update(s, "utf8").digest("hex")}`;
      assert.isTrue(h(s) === exp && Result.isSuccess(d(C.Sha256Digest)(exp)));
    }
    const [s1, a1, o1] = [m("s", "s1"), m("a", "a1"), m("o", "o1")];
    const m1 = m("m", "m1", ["s", "a"]);
    const thm: C.DepNode = { ...m("c", "c1", ["m"]), kind: "theorem" };
    const base = [s1, a1, m1, thm, o1];
    const k1 = must(k(base, "c"));
    const perm = [m("o", "o2"), thm, m("m", "m1", ["a", "s"]), a1, s1];
    assert.deepStrictEqual(k1, must(k(perm, "c")));
    rt(C.MerkleCacheKey, k1);
    allFail([
      d(C.Sha256Digest)("sha256:bad"),
      S.decodeUnknownResult(C.DepNodeKind)("axiom"),
      d(C.DepNodeId)("\uD800"),
      d(C.ToolchainPin)({ ...pin, kernelVersion: "v\uDC00" }),
      d(C.DepNode)(m("a", "1", ["b", "b"])),
      d(C.DepNode)(m("a", "1", ["a"])),
      d(C.MerkleCacheKey)({ ...k1, cacheKey: h("x") }),
    ]);
    must(d(C.DepNodeKind)("module"));
    must(d(C.DepNodeId)("\uFEFFx"));
    const ch2 = must(k([m("s", "s2"), a1, m1, thm, o1], "c")).closureHash;
    assert.notStrictEqual(ch2, k1.closureHash);
    const ik: C.ToolchainPin = { ...pin, backend: "independent-kernel" };
    const alts = [
      { ...pin, toolchain: "leanprover/lean4:v4.37.0" },
      ik,
      { ...ik, kernelVersion: "mean-bean:0.2.0" },
    ];
    for (const alt of alts) {
      const kp = must(k(base, "c", alt));
      assert.isTrue(
        kp.closureHash === k1.closureHash && kp.cacheKey !== k1.cacheKey
      );
    }
    const all = must(C.computeMerkleCacheKeys({ nodes: base, pin }));
    assert.isTrue(all.size === base.length);
    assert.deepStrictEqual(all.get(id("c")), k1);
    const illHash = { ...m("a", "1"), contentHash: "sha256:\uD800" };
    const badDags = [
      [k([m("a", "1"), m("a", "2")], "a"), "DuplicateNode"],
      [k([], "missing"), "MissingNode"],
      [k([m("a", "1", ["ghost"])], "a"), "MissingNode"],
      [k([m("a", "1", ["b"]), m("b", "2", ["a"])], "a"), "CycleDetected"],
      [k([m("a", "1", ["a"])], "a"), "CycleDetected"],
      [k(base, "c", { ...pin, kernelVersion: "v\uDC00" }), "IllFormedString"],
      [k([illHash], "a"), "IllFormedString"],
    ] as const;
    for (const [res, tag] of badDags) {
      const err = errOf(res);
      assert.isTrue(
        err._tag === tag && Result.isSuccess(d(C.MerkleDagError)(err))
      );
    }
    const cyc = errOf(badDags[3][0]);
    const path = cyc._tag === "CycleDetected" ? [...cyc.path] : [];
    assert.deepStrictEqual(path, Arr.map(["a", "b", "a"], id));
    const h0 = h("0");
    const dn = (i: number): C.DepNode => ({
      id: id(`c${String(i)}`),
      kind: "module",
      contentHash: h0,
      deps: i === 0 ? [] : [id(`c${String(i - 1)}`)],
    });
    assert.strictEqual(
      must(k(Arr.makeBy(6_001, dn), "c6000")).targetId,
      id("c6000")
    );
    const layers: Array<C.DepNode> = [m("n0", "0")];
    for (let i = 1; i <= 24; i += 1) {
      const [p, s] = [`n${String(i - 1)}`, String(i)];
      layers.push(
        m(`l${s}`, s, [p]),
        m(`r${s}`, s, [p]),
        m(`n${s}`, s, [`l${s}`, `r${s}`])
      );
    }
    const lks = must(C.computeMerkleCacheKeys({ nodes: layers, pin }));
    assert.strictEqual(lks.size, layers.length);
  });
  it("explains PROOFSEAM_* codes and enforces monotonic baseline ratchet", () => {
    const known = Arr.every(C.ProofseamDiagnosticCode.literals, (k) =>
      Option.isSome(C.explainDiagnostic(k))
    );
    assert.isTrue(known && Option.isNone(C.explainDiagnostic("NONE")));
    const f = (file: string, code: C.ProofseamDiagnosticCode) =>
      ({ code, severity: "error", file, line: 1, message: "m" }) as const;
    const baseline = must(
      C.makeBaselineManifest([
        { file: "b.ts", codes: ["PROOFSEAM_NONDETERMINISM"] },
        { file: "a.lean", codes: ["PROOFSEAM_FORBIDDEN_SYNTAX"] },
      ])
    );
    const rat = (findings: ReadonlyArray<C.DiagnosticFinding>) =>
      C.ratchetBaseline({ baseline, findings });
    const r1 = rat([f("a.lean", "PROOFSEAM_FORBIDDEN_SYNTAX")]);
    const r2 = rat([
      f("b.ts", "PROOFSEAM_UNSAFE_CODE"),
      f("n.ts", "PROOFSEAM_NONDETERMINISM"),
    ]);
    const okR =
      r1.ok &&
      r1.resolved[0] === "b.ts" &&
      !r2.ok &&
      r2.addedUnsealed[0] === "n.ts";
    assert.isTrue(okR);
  });
});
