import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const h = C.sha256Digest;

const makeAudit = ({
  moduleName,
  specHash,
  theoremName,
  defName,
  mode = "strict",
  claimStatus = "proven",
  evidence = "lean4 kernel proof; axioms: propext,Quot.sound; mem=none; sandbox=bwrap",
  vacuityStatus = "unconditioned",
  witnessTheorem,
  vacuousTheorems = [],
  copyStatus = { status: "compared" as const },
  referencedByTheorems = [theoremName],
  duplicateCopies = [],
  internalAxiomViolations = [],
  parameterLaunderingTheorems = [],
  atomicAssumptionCount = 0,
  tcbLoc = 120,
}: {
  readonly moduleName: string;
  readonly specHash: string;
  readonly theoremName: string;
  readonly defName: string;
  readonly mode?: "strict" | "diagnostic";
  readonly claimStatus?: C.SurfaceStatus;
  readonly evidence?: string;
  readonly vacuityStatus?: C.VacuityStatus;
  readonly witnessTheorem?: string;
  readonly vacuousTheorems?: ReadonlyArray<string>;
  readonly copyStatus?: C.CopyEnumStatus;
  readonly referencedByTheorems?: ReadonlyArray<string>;
  readonly duplicateCopies?: ReadonlyArray<string>;
  readonly internalAxiomViolations?: ReadonlyArray<string>;
  readonly parameterLaunderingTheorems?: ReadonlyArray<string>;
  readonly atomicAssumptionCount?: number;
  readonly tcbLoc?: number;
}): V.LeanAuditReport => {
  const vacEntry: C.TheoremVacuityOutcome = {
    name: theoremName,
    hypothesisCount: vacuityStatus === "unconditioned" ? 0 : 1,
    status: vacuityStatus,
    ...(witnessTheorem === undefined ? {} : { witnessTheorem }),
  };
  return {
    receipt: {
      moduleName,
      specHash,
      backend: "lean4",
      toolchain: V.KERNEL_PIN.toolchain,
      tcbLoc,
      deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
      theoremCount: 1,
      claims: [{ name: theoremName, status: claimStatus, evidence }],
      mode,
      vacuity: [vacEntry],
    },
    metrics: {
      customDefCount: 1,
      atomicAssumptionCount,
      internalAxiomViolations,
      specAndAssumptionsLoc: 80,
      proofMachineryLoc: 40,
    },
    parameterLaunderingTheorems,
    compiledDefs: [
      {
        name: defName,
        moduleName,
        kind: "def",
        bodyDigest: h(`${defName}:body`),
        referencedByTheorems,
        copyStatus,
        duplicateCopies,
      },
    ],
    vacuity: [vacEntry],
    vacuousTheorems,
  };
};

const makeAssayReport = ({
  target,
  verdict = "sound",
  killed = 6,
  holes = 0,
  untested = 0,
  equivalent = 0,
  timedOut = 0,
  stillborn = 2,
  total,
  holeMessages = [],
  warnings = [],
}: {
  readonly target: string;
  readonly verdict?: VG.VacuityVerdict;
  readonly killed?: number;
  readonly holes?: number;
  readonly untested?: number;
  readonly equivalent?: number;
  readonly timedOut?: number;
  readonly stillborn?: number;
  readonly total?: number;
  readonly holeMessages?: ReadonlyArray<string>;
  readonly warnings?: ReadonlyArray<string>;
}): V.AssayReport => ({
  target,
  verdict,
  total: total ?? killed + holes + untested + equivalent + timedOut + stillborn,
  killed,
  holes,
  untested,
  equivalent,
  timedOut,
  stillborn,
  holeMessages,
  warnings,
});

const makeVacuityOutcome = ({
  target,
  sourceHash,
  kind = "dropHypothesis",
  outcome = "killed",
  verdict = "sound",
  tamperDigest = false,
}: {
  readonly target: string;
  readonly sourceHash: C.Sha256Digest;
  readonly kind?: VG.MutationClass;
  readonly outcome?: VG.MutationOutcome;
  readonly verdict?: VG.VacuityVerdict;
  readonly tamperDigest?: boolean;
}): V.VacuityGateOutcome => {
  const spec: VG.MutationSpec = {
    target,
    kind,
    sourceHash,
    mutantHash: h(`${target}:${kind}`),
  };
  const ledger: VG.MutationLedger = {
    required: [spec],
    results: [{ spec, outcome }],
  };
  const digest = tamperDigest
    ? h(`tampered:${target}`)
    : VG.computeMutationLedgerDigest(ledger);
  return {
    target,
    required: ledger.required,
    results: ledger.results,
    verdict,
    digest,
  };
};

const hasRefusal = (
  report: V.AntiTheaterGateReport,
  check: C.AntiTheaterVerdict["refusals"][number]["check"]
) =>
  !report.verdict.accepted &&
  Arr.some(report.verdict.refusals, (r) => r.check === check);

const FAKE_ASSAY_LEAN = `#!/bin/sh
root="\${0%/*}"
root="\${root%/*}"
mode="$(cat "$root/mode")"
for a in "$@"; do
  if [ "$a" = "-o" ]; then
    if [ "$mode" = "compile-fail" ]; then
      echo "compile error" >&2
      exit 1
    fi
    shift
    : > "$2"
    exit 0
  fi
done
case "$mode" in
  pinned)
    echo "7 mutants: 7 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn"
    exit 0
    ;;
  hole)
    echo "7 mutants: 3 killed, 4 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn"
    echo "AssayProbe_0.lean:6:0: error: hole: emitVerdict: | .fail => FAIL -> PASS"
    exit 1
    ;;
  warn)
    echo "4 mutants: 4 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn"
    echo "AssayProbe_0.lean:6:0: warning: thm killed no broken version; it is not shown to constrain"
    exit 0
    ;;
  nonzero)
    echo "7 mutants: 7 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn"
    exit 1
    ;;
esac
exit 1
`;

const FAKE_SANDBOX = `#!/bin/sh
while [ "$1" != "--" ]; do shift; done
shift
exec "$@"
`;

const writeExec = (file: string, content: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, content, { mode: 0o755 });
};

describe("@proofseam/core/verifier AntiTheaterReceipt synthesis and Assay gate MBT", () => {
  it.effect(
    "synthesizes genuine AntiTheaterReceipts and enforces every refusal gate fail-closed",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x185a_7e57,
          runs: 100,
          gen: (t) => {
            const idx = t.int(1, 500);
            const killed = t.int(2, 20);
            const stillborn = t.int(0, 6);
            const equivalent = t.int(0, 3);
            const minPct = t.int(60, 100);
            const useVacuity = t.int(0, 1) === 1;
            const customAx = `External.ax_${String(idx)}`;
            return {
              idx,
              killed,
              stillborn,
              equivalent,
              minPct,
              useVacuity,
              customAx,
            };
          },
          prop: ({
            idx,
            killed,
            stillborn,
            equivalent,
            minPct,
            useVacuity,
            customAx,
          }) =>
            Effect.sync(() => {
              const moduleName = `Mod${String(idx)}`;
              const defName = `${moduleName}.emitVerdict`;
              const theoremName = `${moduleName}.emitVerdict_exact`;
              const specHash = h(`spec:${String(idx)}`);
              const baseAudit = makeAudit({
                moduleName,
                specHash,
                theoremName,
                defName,
              });
              const cleanAssay = makeAssayReport({
                target: defName,
                killed,
                stillborn,
                equivalent,
              });
              const cleanVac = makeVacuityOutcome({
                target: theoremName,
                sourceHash: specHash,
              });
              const cleanInput: V.SynthesizeAntiTheaterInput = {
                audit: baseAudit,
                theoremKinds: [[theoremName, "universal"]],
                expectedSpecHash: specHash,
                assaySpecHash: specHash,
                assayTargets: [defName],
                assayReports: [cleanAssay],
                ...(useVacuity ? { vacuityGates: [cleanVac] } : {}),
                minMutantKillPct: minPct,
              };

              const clean = V.evaluateAntiTheaterGate(cleanInput);
              assert.isTrue(S.is(V.AntiTheaterGateReport)(clean));
              assert.isTrue(clean.verdict.accepted);
              assert.strictEqual(clean.verdict.refusals.length, 0);
              assert.strictEqual(clean.receipt.source, "kernel");
              assert.strictEqual(
                clean.receipt.replayDigest,
                C.receiptDigest(baseAudit.receipt)
              );

              const noMutants = V.evaluateAntiTheaterGate({
                audit: baseAudit,
                theoremKinds: [[theoremName, "universal"]],
                expectedSpecHash: specHash,
              });
              assert.isTrue(hasRefusal(noMutants, "mutant-floor"));

              const withHole = V.evaluateAntiTheaterGate({
                ...cleanInput,
                assayReports: [
                  makeAssayReport({
                    target: defName,
                    verdict: "vacuous",
                    killed,
                    holes: 1,
                    holeMessages: ['emitVerdict: | .fail => "FAIL" ↦ "PASS"'],
                  }),
                ],
                minMutantKillPct: 100,
              });
              assert.isTrue(hasRefusal(withHole, "non-vacuity"));
              assert.isTrue(hasRefusal(withHole, "callgraph-binding"));
              assert.isTrue(hasRefusal(withHole, "mutant-floor"));
              assert.isTrue(hasRefusal(withHole, "conclusive-status"));

              const forgedSoundAssay = V.evaluateAntiTheaterGate({
                ...cleanInput,
                assayReports: [
                  makeAssayReport({
                    target: defName,
                    verdict: "sound",
                    killed,
                    holes: 1,
                  }),
                ],
                minMutantKillPct: 100,
              });
              assert.isTrue(hasRefusal(forgedSoundAssay, "non-vacuity"));
              assert.isTrue(hasRefusal(forgedSoundAssay, "conclusive-status"));
              assert.isTrue(hasRefusal(forgedSoundAssay, "mutant-floor"));

              const warnAssay = V.evaluateAntiTheaterGate({
                ...cleanInput,
                assayReports: [
                  makeAssayReport({
                    target: defName,
                    verdict: "sound",
                    killed,
                    warnings: [
                      "thm killed no broken version; it is not shown to constrain",
                    ],
                  }),
                ],
              });
              assert.isTrue(hasRefusal(warnAssay, "non-vacuity"));
              assert.isTrue(hasRefusal(warnAssay, "mutant-floor"));
              assert.isTrue(hasRefusal(warnAssay, "conclusive-status"));

              const missingAssay = V.evaluateAntiTheaterGate({
                ...cleanInput,
                assayTargets: [defName, `${moduleName}.otherEmit`],
              });
              assert.isTrue(hasRefusal(missingAssay, "non-vacuity"));
              assert.isTrue(hasRefusal(missingAssay, "callgraph-binding"));
              assert.isTrue(hasRefusal(missingAssay, "conclusive-status"));

              const groundRfl = V.evaluateAntiTheaterGate({
                ...cleanInput,
                theoremKinds: [[theoremName, "groundRfl"]],
              });
              assert.isTrue(hasRefusal(groundRfl, "universal-statement"));

              const leftOut = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  copyStatus: {
                    status: "left-out",
                    reason: "unreferenced executable definition",
                  },
                }),
              });
              assert.isTrue(hasRefusal(leftOut, "callgraph-binding"));

              const unreferenced = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  referencedByTheorems: [],
                }),
              });
              assert.isTrue(hasRefusal(unreferenced, "callgraph-binding"));
              assert.isTrue(hasRefusal(unreferenced, "universal-statement"));

              const diagnostic = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  mode: "diagnostic",
                }),
              });
              assert.isTrue(hasRefusal(diagnostic, "conclusive-status"));
              assert.isTrue(hasRefusal(diagnostic, "kernel-replay"));

              const { mode: _omitted, ...receiptWithoutMode } =
                baseAudit.receipt;
              const omittedMode = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: { ...baseAudit, receipt: receiptWithoutMode },
              });
              assert.strictEqual(omittedMode.receipt.claimed, "inconclusive");
              assert.isTrue(hasRefusal(omittedMode, "conclusive-status"));
              assert.isTrue(hasRefusal(omittedMode, "kernel-replay"));

              const staticEvidence = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  evidence: "static heuristic check",
                }),
              });
              assert.isTrue(hasRefusal(staticEvidence, "kernel-replay"));

              const unwitnessedNoAssay = V.evaluateAntiTheaterGate({
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  vacuityStatus: "unwitnessed",
                }),
                theoremKinds: [[theoremName, "universal"]],
                expectedSpecHash: specHash,
                vacuityGates: [
                  makeVacuityOutcome({
                    target: theoremName,
                    sourceHash: specHash,
                    kind: "negateConclusion",
                    verdict: "sound",
                  }),
                ],
              });
              assert.isTrue(hasRefusal(unwitnessedNoAssay, "non-vacuity"));
              assert.isTrue(hasRefusal(unwitnessedNoAssay, "mutant-floor"));

              const tamperedVacDigest = V.evaluateAntiTheaterGate({
                ...cleanInput,
                vacuityGates: [
                  makeVacuityOutcome({
                    target: theoremName,
                    sourceHash: specHash,
                    tamperDigest: true,
                  }),
                ],
              });
              assert.isTrue(hasRefusal(tamperedVacDigest, "non-vacuity"));
              assert.isTrue(hasRefusal(tamperedVacDigest, "conclusive-status"));

              const vacuousAudit = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  vacuityStatus: "vacuous",
                  vacuousTheorems: [theoremName],
                }),
              });
              assert.isTrue(hasRefusal(vacuousAudit, "non-vacuity"));
              assert.isTrue(hasRefusal(vacuousAudit, "conclusive-status"));

              const unapprovedAx = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=none; sandbox=bwrap`,
                }),
              });
              assert.isTrue(hasRefusal(unapprovedAx, "assumptions-closed"));

              const approvedAx = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=none; sandbox=bwrap`,
                }),
                approvedAssumptions: [
                  {
                    target: theoremName,
                    kind: "axiom",
                    name: customAx,
                    approvedBy: "tier1-reviewer",
                    reason: "documented boundary",
                  },
                ],
              });
              assert.isTrue(approvedAx.verdict.accepted);

              const diffWitnessAx = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=none; sandbox=bwrap`,
                }),
                differentialWitnessAssumptions: [customAx],
              });
              assert.isTrue(diffWitnessAx.verdict.accepted);

              const forbiddenAx = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  evidence:
                    "lean4 kernel proof; axioms: sorryAx; mem=none; sandbox=bwrap",
                }),
                differentialWitnessAssumptions: ["sorryAx"],
              });
              assert.isTrue(hasRefusal(forbiddenAx, "assumptions-closed"));

              const laundered = V.evaluateAntiTheaterGate({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  theoremName,
                  defName,
                  parameterLaunderingTheorems: [theoremName],
                  atomicAssumptionCount: 1,
                }),
              });
              assert.isTrue(hasRefusal(laundered, "assumptions-closed"));
              assert.isTrue(hasRefusal(laundered, "conclusive-status"));

              const pinDrift = V.evaluateAntiTheaterGate({
                ...cleanInput,
                expectedSpecHash: h(`other-pin:${String(idx)}`),
              });
              assert.isTrue(hasRefusal(pinDrift, "digest-integrity"));

              const assayDrift = V.evaluateAntiTheaterGate({
                ...cleanInput,
                assaySpecHash: h(`assay-drift:${String(idx)}`),
              });
              assert.isTrue(hasRefusal(assayDrift, "digest-integrity"));

              const badMinPct = V.evaluateAntiTheaterGate({
                ...cleanInput,
                assayReports: [
                  makeAssayReport({
                    target: defName,
                    verdict: "vacuous",
                    killed,
                    holes: 1,
                  }),
                ],
                minMutantKillPct: 0,
              });
              assert.strictEqual(
                badMinPct.receipt.ratio.minPct,
                V.DEFAULT_MIN_MUTANT_KILL_PCT
              );
              assert.isTrue(hasRefusal(badMinPct, "mutant-floor"));

              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
        assert.strictEqual(completed, 100);
      })
  );

  it.effect(
    "exhaustively checks Assay output parsing, universality classification, and emitter target selection",
    () =>
      Effect.gen(function* () {
        const assayRun = yield* exhaustive({
          axes: {
            killed: [0, 4] as const,
            holes: [0, 2] as const,
            untested: [0, 1] as const,
            timedOut: [0, 1] as const,
            stillborn: [0, 2] as const,
            warn: [false, true] as const,
            badSum: [false, true] as const,
          },
          prop: ({
            killed,
            holes,
            untested,
            timedOut,
            stillborn,
            warn,
            badSum,
          }) =>
            Effect.sync(() => {
              const actualSum =
                killed + holes + untested + timedOut + stillborn;
              const declaredTotal = badSum ? actualSum + 1 : actualSum;
              const lines = [
                `${String(declaredTotal)} mutants: ${String(killed)} killed, ${String(holes)} holes, ${String(untested)} untested, 0 equivalent, ${String(timedOut)} timed out, ${String(stillborn)} stillborn`,
                ...(holes > 0
                  ? ["Probe.lean:1:0: error: hole: emitVerdict branch"]
                  : []),
                ...(warn
                  ? [
                      "Probe.lean:2:0: warning: thm killed no broken version; it is not shown to constrain",
                    ]
                  : []),
              ];
              const report = V.parseAssayOutput({
                target: "Sample.emit",
                output: Arr.join(lines, "\n"),
              });
              const invalidSummary = badSum || actualSum === 0;
              let expectedVerdict: VG.VacuityVerdict = "sound";
              if (holes > 0) expectedVerdict = "vacuous";
              else if (
                invalidSummary ||
                untested > 0 ||
                timedOut > 0 ||
                killed === 0 ||
                warn
              )
                expectedVerdict = "inconclusive";
              assert.strictEqual(report.verdict, expectedVerdict);
              assert.strictEqual(
                V.assayGatePassed([report]),
                expectedVerdict === "sound"
              );
            }),
        });
        assert.strictEqual(assayRun.runs, 128);
        assert.isFalse(V.assayGatePassed([]));

        const univRun = yield* exhaustive({
          axes: {
            binder: ["none", "param", "forall"] as const,
            body: ["nontrivial", "true", "refl"] as const,
            present: [true, false] as const,
          },
          prop: ({ binder, body, present }) =>
            Effect.sync(() => {
              let conclusion = "f x = x + 1";
              if (body === "true") conclusion = "True";
              else if (body === "refl") conclusion = "x = x";
              let decl = `theorem t : ${conclusion} := rfl`;
              if (binder === "param")
                decl = `theorem t (x : Nat) : ${conclusion} := rfl`;
              else if (binder === "forall")
                decl = `theorem t : ∀ x : Nat, ${conclusion} := rfl`;
              const source = present
                ? `namespace S\ndef f (x : Nat) := x + 1\n${decl}\nend S\n`
                : "namespace S\ndef f (x : Nat) := x + 1\nend S\n";
              const expected =
                present && binder !== "none" && body === "nontrivial"
                  ? "universal"
                  : "groundRfl";
              assert.strictEqual(
                V.classifyTheoremUniversality({ source, target: "S.t" }),
                expected
              );
              assert.deepStrictEqual(
                V.classifyTheoremKindsFromSources({
                  files: [["S", source]],
                  theoremNames: ["S.t"],
                }),
                [["S.t", expected]]
              );
            }),
        });
        assert.strictEqual(univRun.runs, 18);

        let selectedRuns = 0;
        const selVerdict = yield* checkTape({
          seed: 0x5e1ec7,
          runs: 40,
          gen: (t) => {
            const count = t.int(1, 5);
            const entries = Arr.makeBy(count, (i) => ({
              mod: t.int(0, 1) === 0 ? "ModA" : "ModB",
              kind: t.pick(["def", "abbrev", "instance"] as const) ?? "def",
              derived: t.int(0, 2) === 0,
              idx: t.int(1, 99) + i * 100,
            }));
            return { entries };
          },
          prop: ({ entries }) =>
            Effect.sync(() => {
              const base = makeAudit({
                moduleName: "ModA",
                specHash: h("sel"),
                theoremName: "ModA.t",
                defName: "ModA.seed",
              });
              const compiledDefs: ReadonlyArray<C.CompiledDefAuditEntry> =
                Arr.map(entries, (e) => ({
                  name: e.derived
                    ? `${e.mod}.instDecidableEqT${String(e.idx)}`
                    : `${e.mod}.emit${String(e.idx)}`,
                  moduleName: e.mod,
                  kind: e.kind,
                  bodyDigest: h(`d:${String(e.idx)}`),
                  referencedByTheorems: ["ModA.t"],
                  copyStatus: { status: "compared" },
                  duplicateCopies: [],
                }));
              const expected = Arr.sort(
                Arr.map(
                  Arr.filter(
                    compiledDefs,
                    (d) =>
                      d.moduleName === "ModA" &&
                      d.kind === "def" &&
                      !Str.includes(".instDecidableEq")(d.name)
                  ),
                  (d) => d.name
                ),
                Order.String
              );
              assert.deepStrictEqual(
                V.selectModuleEmitterTargets({
                  audit: { ...base, compiledDefs },
                  moduleName: "ModA",
                }),
                expected
              );
              selectedRuns += 1;
            }),
        });
        assert.strictEqual(selVerdict._tag, "Passed");
        assert.strictEqual(selectedRuns, 40);
      })
  );

  it.live(
    "exhaustively enforces sandbox, compile, hole, warning, and exit-code fail-closed semantics in runModuleDefinitionHoleGate",
    () =>
      Effect.gen(function* () {
        const run = yield* exhaustive({
          axes: {
            mode: [
              "pinned",
              "hole",
              "warn",
              "nonzero",
              "compile-fail",
            ] as const,
            sandboxMode: ["strict", "off"] as const,
          },
          prop: ({ mode, sandboxMode }) =>
            Effect.scoped(
              Effect.gen(function* () {
                const root = yield* Effect.acquireRelease(
                  Effect.sync(() =>
                    fs.realpathSync(
                      fs.mkdtempSync(path.join(os.tmpdir(), "ps-assay-mbt-"))
                    )
                  ),
                  (d) =>
                    Effect.sync(() =>
                      fs.rmSync(d, { recursive: true, force: true })
                    )
                );
                writeExec(path.join(root, "bin/lean"), FAKE_ASSAY_LEAN);
                writeExec(
                  path.join(root, "bin/leanchecker"),
                  "#!/bin/sh\nexit 0\n"
                );
                writeExec(path.join(root, "bin/lake"), "#!/bin/sh\nexit 0\n");
                writeExec(path.join(root, "sb"), FAKE_SANDBOX);
                fs.writeFileSync(path.join(root, "mode"), mode, "utf8");
                fs.mkdirSync(path.join(root, "lib/lean"), { recursive: true });
                const assayLib = path.join(
                  root,
                  "leanDir/.lake/packages/assay/.lake/build/lib/lean"
                );
                const plausibleLib = path.join(
                  root,
                  "leanDir/.lake/packages/plausible/.lake/build/lib/lean"
                );
                fs.mkdirSync(assayLib, { recursive: true });
                fs.mkdirSync(plausibleLib, { recursive: true });
                fs.writeFileSync(path.join(assayLib, "Assay.olean"), "");
                fs.writeFileSync(
                  path.join(plausibleLib, "Plausible.olean"),
                  ""
                );
                const projectDir = path.join(root, "project");
                fs.mkdirSync(projectDir, { recursive: true });
                fs.writeFileSync(
                  path.join(projectDir, "Emitter.lean"),
                  "namespace Emitter\ndef emitVerdict (n : Nat) : Nat := n\nend Emitter\n",
                  "utf8"
                );
                const res = yield* Effect.result(
                  V.runModuleDefinitionHoleGate({
                    config: {
                      projectDir,
                      workspaceDir: projectDir,
                      lakeCommand: path.join(root, "bin/lake"),
                      sandboxMode,
                      sandboxCommand: path.join(root, "sb"),
                    },
                    request: {
                      moduleName: "Emitter",
                      sourcePath: "Emitter.lean",
                      specHash: "unpinned",
                    },
                    targets: ["Emitter.emitVerdict"],
                    leanDir: path.join(root, "leanDir"),
                  })
                );
                if (sandboxMode === "off") {
                  assert.isTrue(Result.isFailure(res));
                  if (Result.isFailure(res))
                    assert.strictEqual(res.failure.code, "sandbox-unavailable");
                  return;
                }
                if (mode === "compile-fail") {
                  assert.isTrue(Result.isFailure(res));
                  if (Result.isFailure(res))
                    assert.strictEqual(res.failure.code, "process-failed");
                  return;
                }
                assert.isTrue(Result.isSuccess(res), `${mode} ${sandboxMode}`);
                if (Result.isSuccess(res)) {
                  const [rep] = res.success.reports;
                  assert.isDefined(rep);
                  if (mode === "pinned") {
                    assert.strictEqual(rep.verdict, "sound");
                    assert.isTrue(V.assayGatePassed(res.success.reports));
                  } else if (mode === "hole") {
                    assert.strictEqual(rep.verdict, "vacuous");
                    assert.strictEqual(rep.holes, 4);
                    assert.isFalse(V.assayGatePassed(res.success.reports));
                  } else {
                    assert.strictEqual(rep.verdict, "inconclusive");
                    assert.isFalse(V.assayGatePassed(res.success.reports));
                  }
                }
              })
            ),
        });
        assert.strictEqual(run.runs, 10);
      }).pipe(Effect.provide(NodeServices.layer)),
    60_000
  );
});
