import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const hasRefusal = (
  report: V.AntiTheaterGateReport,
  check: C.AntiTheaterVerdict["refusals"][number]["check"]
) =>
  !report.verdict.accepted &&
  Arr.some(report.verdict.refusals, (r) => r.check === check);

const PINNED_EMITTER_LEAN = `namespace Emitter
inductive Verdict where | pass | fail
deriving DecidableEq, Repr

def emitVerdict : Verdict → String
  | .pass => "PASS"
  | .fail => "FAIL"

theorem emitVerdict_exact (v : Verdict) :
    emitVerdict v = match v with | .pass => "PASS" | .fail => "FAIL" := by
  cases v <;> rfl
end Emitter
`;

const UNPINNED_EMITTER_LEAN = `namespace Emitter
inductive Verdict where | pass | fail | unknown
deriving DecidableEq, Repr

def emitVerdict : Verdict → String
  | .pass => "PASS"
  | .fail => "FAIL"
  | .unknown => "UNKNOWN"

theorem emitVerdict_nonempty (v : Verdict) : emitVerdict v ≠ "" := by
  cases v <;> decide
end Emitter
`;

const FIXED_SEED_UNUSED_BINDER_LEAN = `namespace FixedSeed
inductive Verdict where | pass | fail
deriving DecidableEq, Repr

def emit : Verdict → String
  | .pass => "PASS"
  | .fail => "FAIL"

theorem emit_fixed (_unused : Nat) : emit .pass = "PASS" := rfl
end FixedSeed
`;

const COMPILE_WARNING_LEAN = `namespace WarnMod
inductive Flag where | on | off
deriving DecidableEq, Repr

def emitFlag : Flag → Bool
  | .on => true
  | .off => false

theorem emitFlag_warn (f : Flag) (unused : Nat) :
    emitFlag f = match f with | .on => true | .off => false := by
  cases f <;> rfl
end WarnMod
`;

const PREFIX_AND_UNION_LEAN = `namespace PrefixMod
inductive Flag where | on | off
deriving DecidableEq, Repr

abbrev helperEmit : Flag → Bool
  | .on => true
  | .off => false

def instDecidableEqCustomEmit : Flag → Bool
  | .on => true
  | .off => false

def instReprFlag.authored : Flag → Bool
  | .on => true
  | .off => false

theorem authored_exact (f : Flag) :
    instReprFlag.authored f = match f with | .on => true | .off => false := by
  cases f <;> rfl

def _userEmit (f : Flag) : Bool := !(helperEmit f)

theorem helperEmit_exact (f : Flag) :
    helperEmit f = match f with | .on => true | .off => false := by
  cases f <;> rfl

theorem instDecidableEqCustomEmit_exact (f : Flag) :
    instDecidableEqCustomEmit f = match f with | .on => true | .off => false := by
  cases f <;> rfl

theorem userEmit_exact (f : Flag) :
    _userEmit f = match f with | .on => false | .off => true := by
  cases f <;> rfl
end PrefixMod
`;

const UNIVERSALITY_COUNT = 17;
const UNIVERSALITY_LEAN = `namespace Universality
inductive Verdict where | pass | fail
deriving DecidableEq, Repr
def emit : Verdict → String
  | .pass => "PASS"
  | .fail => "FAIL"
def Spec (_n : Nat) : Prop := emit .pass = "PASS"
theorem bad_unused (_n : Nat) : emit .pass = "PASS" := rfl
theorem bad_and (n : Nat) : emit .pass = "PASS" ∧ n + 0 = n := ⟨rfl, rfl⟩
theorem bad_and_refl (n : Nat) : n = n ∧ n + 1 = n + 1 := ⟨rfl, rfl⟩
theorem bad_or (n : Nat) : emit .pass = "PASS" ∨ n = 3 := Or.inl rfl
theorem bad_append (s : String) : emit .pass ++ s = "PASS" ++ s := rfl
theorem bad_const (n : Nat) : emit (Function.const Nat Verdict.pass n) = "PASS" := rfl
theorem bad_spec (n : Nat) : Spec n := rfl
theorem bad_imp (n : Nat) (_h : n = 3) : emit .pass = "PASS" := rfl
theorem bad_exists : ∃ v, emit v = "PASS" := ⟨.pass, rfl⟩
theorem bad_mixed (v : Verdict) : emit .pass = "PASS" ∧ emit v = emit v ++ "" := ⟨rfl, by simp⟩
theorem bad_ground_hyp (n : Nat) (_h : emit .pass = "PASS") : 0 + n = n := Nat.zero_add n
theorem good_exact (v : Verdict) : emit v = match v with | .pass => "PASS" | .fail => "FAIL" := by cases v <;> rfl
theorem good_ne (v : Verdict) : emit v ≠ "" := by cases v <;> decide
theorem good_inv (v : Verdict) (h : emit v = "PASS") : v = .pass := by cases v; rfl; exact absurd h (by decide)
theorem good_map (vs : List Verdict) : (vs.map emit).length = vs.length := by simp
theorem good_or (v : Verdict) : emit v = "PASS" ∨ emit v = "FAIL" := by cases v; exact Or.inl rfl; exact Or.inr rfl
theorem good_plain (n : Nat) : 0 + n = n := Nat.zero_add n
end Universality
`;

describe("@proofseam/core/verifier real Lean, Assay, and OS sandbox integration MBT", () => {
  it.live(
    "exhaustively enforces real Lean, real Assay, and real OS sandbox acceptance and refusal end-to-end",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const driverCache = yield* Effect.acquireRelease(
            Effect.sync(() => V.makeLeanDriverCache()),
            (cache) => Effect.sync(() => cache.dispose())
          );
          const runScenario = (
            scenario:
              | "pinned"
              | "hole"
              | "unused-binder"
              | "compile-warning"
              | "sandbox-off"
              | "prefix-and-union"
              | "universality"
              | "unparsed-theorem"
          ) =>
            Effect.scoped(
              Effect.gen(function* () {
                const dir = yield* Effect.acquireRelease(
                  Effect.sync(() =>
                    fs.realpathSync(
                      fs.mkdtempSync(path.join(os.tmpdir(), "ps-real-assay-"))
                    )
                  ),
                  (d) =>
                    Effect.sync(() =>
                      fs.rmSync(d, { recursive: true, force: true })
                    )
                );
                if (scenario === "sandbox-off") {
                  fs.writeFileSync(
                    path.join(dir, "Emitter.lean"),
                    PINNED_EMITTER_LEAN,
                    "utf8"
                  );
                  const res = yield* Effect.result(
                    V.runModuleDefinitionHoleGate({
                      config: {
                        projectDir: dir,
                        workspaceDir: dir,
                        sandboxMode: "off",
                      },
                      request: {
                        moduleName: "Emitter",
                        sourcePath: "Emitter.lean",
                        specHash: "unpinned",
                      },
                      targets: ["Emitter.emitVerdict"],
                      samples: 4,
                    })
                  );
                  assert.isTrue(Result.isFailure(res));
                  if (Result.isFailure(res))
                    assert.strictEqual(res.failure.code, "sandbox-unavailable");
                  return;
                }
                if (scenario === "compile-warning") {
                  fs.writeFileSync(
                    path.join(dir, "WarnMod.lean"),
                    COMPILE_WARNING_LEAN,
                    "utf8"
                  );
                  const res = yield* Effect.result(
                    V.runModuleDefinitionHoleGate({
                      config: {
                        projectDir: dir,
                        workspaceDir: dir,
                        sandboxMode: "strict",
                      },
                      request: {
                        moduleName: "WarnMod",
                        sourcePath: "WarnMod.lean",
                        specHash: "unpinned",
                      },
                      targets: ["WarnMod.emitFlag"],
                      samples: 4,
                    })
                  );
                  assert.isTrue(Result.isFailure(res));
                  if (Result.isFailure(res)) {
                    assert.strictEqual(res.failure.code, "process-failed");
                    assert.isTrue(Str.includes("unused")(res.failure.message));
                  }
                  return;
                }
                if (scenario === "universality") {
                  fs.writeFileSync(
                    path.join(dir, "Universality.lean"),
                    UNIVERSALITY_LEAN,
                    "utf8"
                  );
                  const audit = yield* V.runStrictLeanAudit({
                    config: {
                      projectDir: dir,
                      workspaceDir: dir,
                      sandboxMode: "strict",
                      driverCache,
                    },
                    request: {
                      moduleName: "Universality",
                      sourcePath: "Universality.lean",
                      specHash: "unpinned",
                    },
                  });
                  const authored = Arr.filter(
                    audit.elaboratedTheorems ?? [],
                    (t) => t.isAuxiliary !== true
                  );
                  assert.strictEqual(authored.length, UNIVERSALITY_COUNT);
                  for (const t of authored)
                    assert.strictEqual(
                      t.universality,
                      Str.startsWith("Universality.good_")(t.name)
                        ? "universal"
                        : "groundRfl",
                      t.name
                    );
                  return;
                }
                if (scenario === "unparsed-theorem") {
                  fs.writeFileSync(
                    path.join(dir, "Emitter.lean"),
                    PINNED_EMITTER_LEAN,
                    "utf8"
                  );
                  const res = yield* VG.verifyModuleWithAntiTheaterGate({
                    config: {
                      projectDir: dir,
                      workspaceDir: dir,
                      sandboxMode: "strict",
                      driverCache,
                    },
                    request: {
                      moduleName: "Emitter",
                      sourcePath: "Emitter.lean",
                      specHash: "unpinned",
                    },
                    runVacuity: true,
                  });
                  assert.isFalse(res.ok);
                  assert.deepStrictEqual(
                    Arr.map(res.gateReport.vacuityGates, (g) => [
                      g.target,
                      g.verdict,
                    ]),
                    [["Emitter.emitVerdict_exact", "inconclusive"]]
                  );
                  return;
                }
                if (scenario === "pinned") {
                  fs.writeFileSync(
                    path.join(dir, "Emitter.lean"),
                    PINNED_EMITTER_LEAN,
                    "utf8"
                  );
                  const res = yield* VG.verifyModuleWithAntiTheaterGate({
                    config: {
                      projectDir: dir,
                      workspaceDir: dir,
                      sandboxMode: "strict",
                      driverCache,
                    },
                    request: {
                      moduleName: "Emitter",
                      sourcePath: "Emitter.lean",
                      specHash: "unpinned",
                    },
                    checkEmitters: true,
                    samples: 4,
                  });
                  assert.isTrue(res.ok);
                  assert.isTrue(res.gateReport.verdict.accepted);
                  assert.isTrue(V.assayGatePassed(res.gateReport.assayReports));
                  assert.strictEqual(res.gateReport.receipt.source, "kernel");
                  assert.notStrictEqual(
                    res.gateReport.receipt.replayDigest,
                    C.receiptDigest(res.audit.receipt)
                  );
                  assert.isTrue(
                    res.gateReport.receipt.surface.productionEntries.length > 0
                  );
                  assert.isTrue(
                    res.gateReport.receipt.surface.liveSinks.length > 0
                  );
                  return;
                }
                if (scenario === "hole") {
                  fs.writeFileSync(
                    path.join(dir, "Emitter.lean"),
                    UNPINNED_EMITTER_LEAN,
                    "utf8"
                  );
                  const res = yield* VG.verifyModuleWithAntiTheaterGate({
                    config: {
                      projectDir: dir,
                      workspaceDir: dir,
                      sandboxMode: "strict",
                      driverCache,
                    },
                    request: {
                      moduleName: "Emitter",
                      sourcePath: "Emitter.lean",
                      specHash: "unpinned",
                    },
                    assayTargets: ["Emitter.emitVerdict"],
                    samples: 6,
                  });
                  assert.isFalse(res.ok);
                  assert.isFalse(res.gateReport.verdict.accepted);
                  assert.isTrue(hasRefusal(res.gateReport, "non-vacuity"));
                  assert.isTrue(
                    hasRefusal(res.gateReport, "callgraph-binding")
                  );
                  assert.isTrue(hasRefusal(res.gateReport, "mutant-floor"));
                  assert.isTrue(
                    hasRefusal(res.gateReport, "conclusive-status")
                  );
                  const [rep] = res.gateReport.assayReports;
                  assert.isDefined(rep);
                  assert.strictEqual(rep.verdict, "vacuous");
                  assert.isTrue(rep.holes > 0);
                  return;
                }
                if (scenario === "unused-binder") {
                  fs.writeFileSync(
                    path.join(dir, "FixedSeed.lean"),
                    FIXED_SEED_UNUSED_BINDER_LEAN,
                    "utf8"
                  );
                  const res = yield* VG.verifyModuleWithAntiTheaterGate({
                    config: {
                      projectDir: dir,
                      workspaceDir: dir,
                      sandboxMode: "strict",
                      driverCache,
                    },
                    request: {
                      moduleName: "FixedSeed",
                      sourcePath: "FixedSeed.lean",
                      specHash: "unpinned",
                    },
                    assayTargets: ["FixedSeed.emit"],
                    samples: 4,
                  });
                  assert.isFalse(res.ok);
                  assert.isTrue(
                    hasRefusal(res.gateReport, "universal-statement")
                  );
                  const thm = Arr.findFirst(
                    res.audit.elaboratedTheorems ?? [],
                    (t) => t.name === "FixedSeed.emit_fixed"
                  );
                  assert.strictEqual(thm._tag, "Some");
                  if (thm._tag === "Some")
                    assert.strictEqual(thm.value.universality, "groundRfl");
                  return;
                }
                fs.writeFileSync(
                  path.join(dir, "PrefixMod.lean"),
                  PREFIX_AND_UNION_LEAN,
                  "utf8"
                );
                const res = yield* VG.verifyModuleWithAntiTheaterGate({
                  config: {
                    projectDir: dir,
                    workspaceDir: dir,
                    sandboxMode: "strict",
                    driverCache,
                  },
                  request: {
                    moduleName: "PrefixMod",
                    sourcePath: "PrefixMod.lean",
                    specHash: "unpinned",
                  },
                  assayTargets: ["PrefixMod.helperEmit"],
                  checkEmitters: true,
                  samples: 4,
                });
                assert.isTrue(res.ok);
                assert.isTrue(res.gateReport.verdict.accepted);
                const targets = Arr.sort(
                  Arr.map(res.gateReport.assayReports, (r) => r.target),
                  Order.String
                );
                assert.deepStrictEqual(targets, [
                  "PrefixMod._userEmit",
                  "PrefixMod.helperEmit",
                  "PrefixMod.instDecidableEqCustomEmit",
                  "PrefixMod.instReprFlag.authored",
                ]);
              })
            );
          const [groupA, groupB] = yield* Effect.all(
            [
              exhaustive({
                axes: {
                  scenario: [
                    "pinned",
                    "hole",
                    "sandbox-off",
                    "unparsed-theorem",
                  ] as const,
                },
                prop: ({ scenario }) => runScenario(scenario),
              }),
              exhaustive({
                axes: {
                  scenario: [
                    "unused-binder",
                    "compile-warning",
                    "prefix-and-union",
                    "universality",
                  ] as const,
                },
                prop: ({ scenario }) => runScenario(scenario),
              }),
            ],
            { concurrency: 2 }
          );
          assert.strictEqual(groupA.runs + groupB.runs, 8);
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    120_000
  );
});
