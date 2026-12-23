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
const TEST_REPLAY_SECRET = "proofseam-mbt-replay-auth-secret-v1";

const attachReplay = ({
  evidence,
  selfAttestReplay = false,
  signReplay = true,
}: {
  readonly evidence: V.LeanAuditReport;
  readonly selfAttestReplay?: boolean;
  readonly signReplay?: boolean;
}): V.LeanAuditReport => {
  const { receipt } = evidence;
  const receiptDigest = C.receiptDigest(receipt);
  const provenance: V.KernelReplayProvenance = {
    schemaVersion: "kernel-replay/1",
    backend: "lean4",
    moduleName: receipt.moduleName,
    specHash: receipt.specHash,
    toolchain: V.KERNEL_PIN.toolchain,
    sandbox: "bwrap",
    memGuard: "watchdog",
    receiptDigest,
    replayDigest: selfAttestReplay
      ? receiptDigest
      : h(`transcript:${receipt.moduleName}:${receipt.specHash}`),
    evidenceDigest: V.auditEvidenceDigest(evidence),
  };
  return {
    ...evidence,
    kernelReplay: signReplay
      ? Result.getOrElse(
          V.signKernelReplayProvenance({
            provenance,
            secret: TEST_REPLAY_SECRET,
          }),
          () => provenance
        )
      : provenance,
  };
};

const signEvidence = (
  audit: V.LeanAuditReport,
  evidence: ReadonlyArray<object>
) =>
  Result.getOrUndefined(
    V.signGateEvidence({
      scope: {
        moduleName: audit.receipt.moduleName,
        specHash: audit.receipt.specHash,
      },
      evidence,
      secret: TEST_REPLAY_SECRET,
    })
  );

const evaluateSigned = (input: V.SynthesizeAntiTheaterInput) =>
  V.evaluateAntiTheaterGate({
    ...input,
    gateEvidenceHmac: signEvidence(input.audit, [
      ...(input.assayReports ?? []),
      ...(input.vacuityGates ?? []),
    ]),
    differentialWitnessHmac: signEvidence(
      input.audit,
      input.differentialWitnessAssumptions ?? []
    ),
  });

const makeAudit = ({
  moduleName,
  specHash,
  moduleSourceHash = h(`${moduleName}:source`),
  theoremName,
  defName,
  helperName,
  mode = "strict",
  claimStatus = "proven",
  evidence = "lean4 kernel proof; axioms: propext,Quot.sound; mem=watchdog; sandbox=bwrap",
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
  universality = "universal" as const,
  defPublic = true,
  defAuxiliary = false,
  defProp = false,
  typeRefs = [defName],
  omitElaborated = false,
  omitDefs = false,
  includeKernelReplay = true,
  selfAttestReplay = false,
  signReplay = true,
}: {
  readonly moduleName: string;
  readonly specHash: C.Sha256Digest;
  readonly moduleSourceHash?: C.Sha256Digest;
  readonly theoremName: string;
  readonly defName: string;
  readonly helperName?: string;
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
  readonly universality?: "universal" | "groundRfl";
  readonly defPublic?: boolean;
  readonly defAuxiliary?: boolean;
  readonly defProp?: boolean;
  readonly typeRefs?: ReadonlyArray<string>;
  readonly omitElaborated?: boolean;
  readonly omitDefs?: boolean;
  readonly includeKernelReplay?: boolean;
  readonly selfAttestReplay?: boolean;
  readonly signReplay?: boolean;
}): V.LeanAuditReport => {
  const vacEntry: C.TheoremVacuityOutcome = {
    name: theoremName,
    hypothesisCount: vacuityStatus === "unconditioned" ? 0 : 1,
    status: vacuityStatus,
    ...(witnessTheorem === undefined ? {} : { witnessTheorem }),
  };
  const claims: Array<C.SurfaceClaim> = [
    { name: theoremName, status: claimStatus, evidence },
    ...(witnessTheorem === undefined
      ? []
      : [
          {
            name: witnessTheorem,
            status: "proven" as const,
            evidence:
              "lean4 kernel: axiom-free proof; mem=watchdog; sandbox=bwrap",
          },
        ]),
  ];
  const receipt: C.VerificationReceipt = {
    moduleName,
    specHash,
    backend: "lean4",
    toolchain: V.KERNEL_PIN.toolchain,
    tcbLoc,
    deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
    theoremCount: claims.length,
    claims,
    mode,
    vacuity: [
      vacEntry,
      ...(witnessTheorem === undefined
        ? []
        : [
            {
              name: witnessTheorem,
              hypothesisCount: 0,
              status: "unconditioned" as const,
            },
          ]),
    ],
  };
  const compiledDefs: Array<C.CompiledDefAuditEntry> = omitDefs
    ? []
    : [
        {
          name: defName,
          moduleName,
          kind: "def",
          bodyDigest: h(`${defName}:body`),
          referencedByTheorems,
          copyStatus,
          duplicateCopies,
        },
        ...(helperName === undefined
          ? []
          : [
              {
                name: helperName,
                moduleName,
                kind: "def" as const,
                bodyDigest: h(`${helperName}:body`),
                referencedByTheorems,
                copyStatus: { status: "compared" as const },
                duplicateCopies: [],
              },
            ]),
      ];
  const elaboratedDefs: Array<V.ElaboratedDefInfo> = omitDefs
    ? []
    : [
        {
          name: defName,
          moduleName,
          kind: "def",
          isPublic: defPublic,
          isAuxiliary: defAuxiliary,
          isProp: defProp,
          isType: false,
          isDerived: false,
          calls: helperName === undefined ? [] : [helperName],
        },
        ...(helperName === undefined
          ? []
          : [
              {
                name: helperName,
                moduleName,
                kind: "def" as const,
                isPublic: false,
                isAuxiliary: false,
                isProp: false,
                isType: false,
                isDerived: false,
                calls: [],
              },
            ]),
      ];
  const elaboratedTheorems: Array<V.ElaboratedTheoremInfo> = [
    {
      name: theoremName,
      moduleName,
      universality,
      isAuxiliary: false,
      typeRefs: [
        ...typeRefs,
        ...(helperName === undefined ? [] : [helperName]),
      ],
      valueRefs: [],
    },
  ];
  const audited: V.LeanAuditEvidence = {
    receipt,
    metrics: {
      customDefCount: compiledDefs.length,
      atomicAssumptionCount,
      internalAxiomViolations,
      specAndAssumptionsLoc: 80,
      proofMachineryLoc: 40,
    },
    parameterLaunderingTheorems,
    compiledDefs,
    vacuity: receipt.vacuity ?? [],
    vacuousTheorems,
    moduleSourceHash,
    ...(omitElaborated ? {} : { elaboratedDefs, elaboratedTheorems }),
  };
  return includeKernelReplay
    ? attachReplay({ evidence: audited, selfAttestReplay, signReplay })
    : audited;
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
  moduleName,
  target,
  sourceHash,
  specTarget = target,
  specSourceHash = sourceHash,
  kind = "dropHypothesis",
  outcome = "killed",
  verdict = "sound",
  tamperDigest = false,
}: {
  readonly moduleName: string;
  readonly target: string;
  readonly sourceHash: C.Sha256Digest;
  readonly specTarget?: string;
  readonly specSourceHash?: C.Sha256Digest;
  readonly kind?: VG.MutationClass;
  readonly outcome?: VG.MutationOutcome;
  readonly verdict?: VG.VacuityVerdict;
  readonly tamperDigest?: boolean;
}): V.VacuityGateOutcome => {
  const spec: VG.MutationSpec = {
    target: specTarget,
    kind,
    sourceHash: specSourceHash,
    mutantHash: h(`${specTarget}:${kind}`),
  };
  const ledger: VG.MutationLedger = {
    required: [spec],
    results: [{ spec, outcome }],
  };
  const digest = tamperDigest
    ? h(`tampered:${target}`)
    : VG.computeMutationLedgerDigest(ledger);
  return {
    moduleName,
    target,
    sourceHash,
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

describe("@proofseam/core/verifier AntiTheaterReceipt synthesis and Assay gate MBT", () => {
  it.effect(
    "synthesizes genuine AntiTheaterReceipts and enforces every refusal gate fail-closed",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x185a_7e57,
          runs: 80,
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
              const helperName = `${moduleName}.helperEmit`;
              const theoremName = `${moduleName}.emitVerdict_exact`;
              const specHash = h(`spec:${String(idx)}`);
              const sourceHash = h(`source:${String(idx)}`);
              const baseAudit = makeAudit({
                moduleName,
                specHash,
                moduleSourceHash: sourceHash,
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
                moduleName,
                target: theoremName,
                sourceHash,
              });
              const cleanInput: V.SynthesizeAntiTheaterInput = {
                audit: baseAudit,
                baseSpecHash: specHash,
                headSpecHash: specHash,
                assaySpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
                assayTargets: [defName],
                assayReports: [cleanAssay],
                ...(useVacuity ? { vacuityGates: [cleanVac] } : {}),
                minMutantKillPct: minPct,
              };

              const clean = evaluateSigned(cleanInput);
              assert.isTrue(S.is(V.AntiTheaterGateReport)(clean));
              assert.isTrue(clean.verdict.accepted);
              assert.strictEqual(clean.verdict.refusals.length, 0);
              assert.strictEqual(clean.receipt.source, "kernel");
              assert.isNotNull(clean.receipt.replayDigest);
              assert.notStrictEqual(
                clean.receipt.replayDigest,
                C.receiptDigest(baseAudit.receipt)
              );
              assert.notStrictEqual(clean.receipt.witness, 1);

              const helperAudit = makeAudit({
                moduleName,
                specHash,
                moduleSourceHash: sourceHash,
                theoremName,
                defName,
                helperName,
              });
              const helperGate = evaluateSigned({
                audit: helperAudit,
                baseSpecHash: specHash,
                headSpecHash: specHash,
                assaySpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
                assayTargets: [helperName],
                assayReports: [makeAssayReport({ target: helperName, killed })],
              });
              assert.isTrue(helperGate.verdict.accepted);
              assert.isTrue(helperGate.receipt.surface.calls.length > 0);
              assert.isTrue(helperGate.receipt.surface.flows.length > 0);

              const disconnectedAudit = attachReplay({
                evidence: {
                  ...helperAudit,
                  elaboratedDefs: Arr.map(
                    helperAudit.elaboratedDefs ?? [],
                    (d) => ({ ...d, isPublic: true, calls: [] })
                  ),
                },
              });

              const unreachedEntry = evaluateSigned({
                audit: disconnectedAudit,
                baseSpecHash: specHash,
                headSpecHash: specHash,
                assaySpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
                productionEntryDefs: [defName],
                liveSinkDefs: [defName, helperName],
                assayTargets: [defName, helperName],
                assayReports: [
                  makeAssayReport({ target: defName, killed }),
                  makeAssayReport({ target: helperName, killed }),
                ],
              });
              assert.isTrue(
                Arr.some(
                  unreachedEntry.verdict.refusals,
                  (r) =>
                    r.check === "callgraph-binding" &&
                    Str.includes("no production entry")(r.reason)
                )
              );

              const unreachedSink = evaluateSigned({
                audit: disconnectedAudit,
                baseSpecHash: specHash,
                headSpecHash: specHash,
                assaySpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
                productionEntryDefs: [defName, helperName],
                liveSinkDefs: [defName],
                assayTargets: [defName, helperName],
                assayReports: [
                  makeAssayReport({ target: defName, killed }),
                  makeAssayReport({ target: helperName, killed }),
                ],
              });
              assert.isTrue(
                Arr.some(
                  unreachedSink.verdict.refusals,
                  (r) =>
                    r.check === "callgraph-binding" &&
                    Str.includes("live sink")(r.reason)
                )
              );

              const privateDead = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  defPublic: false,
                }),
              });
              assert.isTrue(hasRefusal(privateDead, "callgraph-binding"));

              const zeroDefs = evaluateSigned({
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  omitDefs: true,
                }),
                baseSpecHash: specHash,
                headSpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
                vacuityGates: [cleanVac],
              });
              assert.isTrue(hasRefusal(zeroDefs, "callgraph-binding"));

              const noMutants = evaluateSigned({
                audit: baseAudit,
                baseSpecHash: specHash,
                headSpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
              });
              assert.isTrue(hasRefusal(noMutants, "mutant-floor"));

              const withHole = evaluateSigned({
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

              const forgedSoundAssay = evaluateSigned({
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

              const anyWarnAssay = evaluateSigned({
                ...cleanInput,
                assayReports: [
                  makeAssayReport({
                    target: defName,
                    verdict: "sound",
                    killed,
                    warnings: ["unused variable x in elaborator"],
                  }),
                ],
              });
              assert.isTrue(hasRefusal(anyWarnAssay, "non-vacuity"));
              assert.isTrue(hasRefusal(anyWarnAssay, "mutant-floor"));
              assert.isTrue(hasRefusal(anyWarnAssay, "conclusive-status"));

              const missingAssay = evaluateSigned({
                ...cleanInput,
                assayTargets: [defName, `${moduleName}.otherEmit`],
              });
              assert.isTrue(hasRefusal(missingAssay, "non-vacuity"));
              assert.isTrue(hasRefusal(missingAssay, "callgraph-binding"));
              assert.isTrue(hasRefusal(missingAssay, "conclusive-status"));

              const groundRfl = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  universality: "groundRfl",
                }),
              });
              assert.isTrue(hasRefusal(groundRfl, "universal-statement"));

              const missingElab = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  omitElaborated: true,
                }),
              });
              assert.isTrue(hasRefusal(missingElab, "universal-statement"));
              assert.isTrue(hasRefusal(missingElab, "callgraph-binding"));

              const leftOut = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  copyStatus: {
                    status: "left-out",
                    reason: "unreferenced executable definition",
                  },
                }),
              });
              assert.isTrue(hasRefusal(leftOut, "callgraph-binding"));

              const unreferenced = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  referencedByTheorems: [],
                  typeRefs: [],
                }),
              });
              assert.isTrue(hasRefusal(unreferenced, "callgraph-binding"));
              assert.isTrue(hasRefusal(unreferenced, "universal-statement"));

              const diagnostic = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  mode: "diagnostic",
                }),
              });
              assert.isTrue(hasRefusal(diagnostic, "conclusive-status"));
              assert.isTrue(hasRefusal(diagnostic, "kernel-replay"));

              const { mode: _omitted, ...receiptWithoutMode } =
                baseAudit.receipt;
              const omittedMode = evaluateSigned({
                ...cleanInput,
                audit: attachReplay({
                  evidence: { ...baseAudit, receipt: receiptWithoutMode },
                }),
              });
              assert.strictEqual(omittedMode.receipt.claimed, "inconclusive");
              assert.isTrue(hasRefusal(omittedMode, "conclusive-status"));
              assert.isTrue(hasRefusal(omittedMode, "kernel-replay"));

              const spoofedSubstring = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: "static fake lean4 kernel check",
                }),
              });
              assert.isTrue(hasRefusal(spoofedSubstring, "kernel-replay"));

              const noReplayProv = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  includeKernelReplay: false,
                }),
              });
              assert.isTrue(hasRefusal(noReplayProv, "kernel-replay"));

              const unauthReplay = evaluateSigned({
                ...cleanInput,
                replayAuthKey: undefined,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  signReplay: false,
                }),
              });
              assert.isTrue(hasRefusal(unauthReplay, "kernel-replay"));

              const wrongReplayKey = evaluateSigned({
                ...cleanInput,
                replayAuthKey: "wrong-replay-key",
              });
              assert.isTrue(hasRefusal(wrongReplayKey, "kernel-replay"));

              const selfAttested = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  selfAttestReplay: true,
                }),
              });
              assert.isTrue(hasRefusal(selfAttested, "kernel-replay"));

              const unwitnessedWithAssayOnly = evaluateSigned({
                ...cleanInput,
                vacuityGates: undefined,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  vacuityStatus: "unwitnessed",
                }),
              });
              assert.isTrue(
                hasRefusal(unwitnessedWithAssayOnly, "non-vacuity")
              );

              const unwitnessedWithBoundVac = evaluateSigned({
                ...cleanInput,
                vacuityGates: [cleanVac],
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  vacuityStatus: "unwitnessed",
                }),
              });
              assert.isTrue(unwitnessedWithBoundVac.verdict.accepted);

              const mismatchedVacModule = evaluateSigned({
                ...cleanInput,
                vacuityGates: [
                  makeVacuityOutcome({
                    moduleName: "OtherMod",
                    target: theoremName,
                    sourceHash,
                  }),
                ],
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  vacuityStatus: "unwitnessed",
                }),
              });
              assert.isTrue(hasRefusal(mismatchedVacModule, "non-vacuity"));
              assert.isTrue(
                hasRefusal(mismatchedVacModule, "conclusive-status")
              );

              const mismatchedVacSource = evaluateSigned({
                ...cleanInput,
                vacuityGates: [
                  makeVacuityOutcome({
                    moduleName,
                    target: theoremName,
                    sourceHash: h(`wrong-src:${String(idx)}`),
                    specSourceHash: sourceHash,
                  }),
                ],
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  vacuityStatus: "unwitnessed",
                }),
              });
              assert.isTrue(hasRefusal(mismatchedVacSource, "non-vacuity"));

              const mismatchedSpecTarget = evaluateSigned({
                ...cleanInput,
                vacuityGates: [
                  makeVacuityOutcome({
                    moduleName,
                    target: theoremName,
                    specTarget: `${moduleName}.other_thm`,
                    sourceHash,
                  }),
                ],
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  vacuityStatus: "unwitnessed",
                }),
              });
              assert.isTrue(hasRefusal(mismatchedSpecTarget, "non-vacuity"));

              const negationOnlyVac = evaluateSigned({
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  vacuityStatus: "unwitnessed",
                }),
                baseSpecHash: specHash,
                headSpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
                vacuityGates: [
                  makeVacuityOutcome({
                    moduleName,
                    target: theoremName,
                    sourceHash,
                    kind: "negateConclusion",
                    verdict: "sound",
                  }),
                ],
              });
              assert.isTrue(hasRefusal(negationOnlyVac, "non-vacuity"));
              assert.isTrue(hasRefusal(negationOnlyVac, "mutant-floor"));

              const tamperedVacDigest = evaluateSigned({
                ...cleanInput,
                vacuityGates: [
                  makeVacuityOutcome({
                    moduleName,
                    target: theoremName,
                    sourceHash,
                    tamperDigest: true,
                  }),
                ],
              });
              assert.isTrue(hasRefusal(tamperedVacDigest, "non-vacuity"));
              assert.isTrue(hasRefusal(tamperedVacDigest, "conclusive-status"));

              const vacuousAudit = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  vacuityStatus: "vacuous",
                  vacuousTheorems: [theoremName],
                }),
              });
              assert.isTrue(hasRefusal(vacuousAudit, "non-vacuity"));
              assert.isTrue(hasRefusal(vacuousAudit, "conclusive-status"));

              const unapprovedAx = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
                }),
              });
              assert.isTrue(hasRefusal(unapprovedAx, "assumptions-closed"));

              const wrongKindApproval = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
                }),
                approvedAssumptions: [
                  {
                    target: theoremName,
                    kind: "ffi",
                    name: customAx,
                    approvedBy: "tier1-reviewer",
                    reason: "wrong kind",
                  },
                ],
              });
              assert.isTrue(
                hasRefusal(wrongKindApproval, "assumptions-closed")
              );

              const approvedAx = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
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

              assert.isFalse(S.is(V.DifferentialAssumptionWitness)(customAx));

              const wrongKindDiffWitness = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
                }),
                differentialWitnessAssumptions: [
                  {
                    target: theoremName,
                    kind: "extern",
                    name: customAx,
                    witnessDigest: h(`diff-witness:${customAx}`),
                  },
                ],
              });
              assert.isTrue(
                hasRefusal(wrongKindDiffWitness, "assumptions-closed")
              );

              const badDigestDiffWitness = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
                }),
                differentialWitnessAssumptions: [
                  {
                    target: theoremName,
                    kind: "axiom",
                    name: customAx,
                    witnessDigest: "not-a-sha256",
                  },
                ],
              });
              assert.isTrue(
                hasRefusal(badDigestDiffWitness, "assumptions-closed")
              );

              const diffWitnessAx = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
                }),
                differentialWitnessAssumptions: [
                  {
                    target: theoremName,
                    kind: "axiom",
                    name: customAx,
                    witnessDigest: h(`diff-witness:${customAx}`),
                  },
                ],
              });
              assert.isTrue(diffWitnessAx.verdict.accepted);

              const unmatchedAtomicWithApproved = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
                  atomicAssumptionCount: 2,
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
              assert.isTrue(
                hasRefusal(unmatchedAtomicWithApproved, "assumptions-closed")
              );

              assert.isFalse(
                S.is(V.DifferentialAssumptionWitness)({
                  target: theoremName,
                  kind: "axiom",
                  name: "sorryAx",
                  witnessDigest: h("diff-sorry"),
                })
              );

              const forbiddenAx = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence:
                    "lean4 kernel proof; axioms: sorryAx; mem=watchdog; sandbox=bwrap",
                }),
                differentialWitnessAssumptions: [
                  {
                    target: theoremName,
                    kind: "axiom",
                    name: "sorryAx",
                    witnessDigest: h("diff-sorry"),
                  },
                ],
              });
              assert.isTrue(hasRefusal(forbiddenAx, "assumptions-closed"));

              const laundered = evaluateSigned({
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  parameterLaunderingTheorems: [theoremName],
                  atomicAssumptionCount: 1,
                }),
              });
              assert.isTrue(hasRefusal(laundered, "assumptions-closed"));
              assert.isTrue(hasRefusal(laundered, "conclusive-status"));

              for (const tampered of [
                {
                  elaboratedTheorems: Arr.map(
                    baseAudit.elaboratedTheorems ?? [],
                    (t) => ({ ...t, valueRefs: [defName] })
                  ),
                },
                {
                  elaboratedDefs: Arr.map(
                    baseAudit.elaboratedDefs ?? [],
                    (d) => ({ ...d, calls: [defName] })
                  ),
                },
                {
                  metrics: { ...baseAudit.metrics, proofMachineryLoc: 41 },
                },
                {
                  vacuity: Arr.map(baseAudit.vacuity, (v) => ({
                    ...v,
                    status: "witnessed" as const,
                  })),
                },
                { moduleSourceHash: h(`tampered-source:${String(idx)}`) },
              ])
                assert.isTrue(
                  hasRefusal(
                    evaluateSigned({
                      ...cleanInput,
                      audit: { ...baseAudit, ...tampered },
                    }),
                    "kernel-replay"
                  )
                );

              const unsignedAssay = V.evaluateAntiTheaterGate(cleanInput);
              assert.isTrue(hasRefusal(unsignedAssay, "non-vacuity"));
              assert.isTrue(hasRefusal(unsignedAssay, "mutant-floor"));
              assert.isFalse(hasRefusal(unsignedAssay, "kernel-replay"));

              const replayedAssay = V.evaluateAntiTheaterGate({
                ...cleanInput,
                gateEvidenceHmac: signEvidence(baseAudit, [
                  makeAssayReport({ target: defName, killed: killed + 1 }),
                ]),
              });
              assert.isTrue(hasRefusal(replayedAssay, "mutant-floor"));

              const unsignedVac = V.evaluateAntiTheaterGate({
                audit: baseAudit,
                baseSpecHash: specHash,
                headSpecHash: specHash,
                replayAuthKey: TEST_REPLAY_SECRET,
                vacuityGates: [cleanVac],
              });
              assert.isTrue(hasRefusal(unsignedVac, "mutant-floor"));
              assert.strictEqual(
                unsignedVac.vacuityGates[0]?.verdict,
                "inconclusive"
              );

              const witnessInput: V.SynthesizeAntiTheaterInput = {
                ...cleanInput,
                audit: makeAudit({
                  moduleName,
                  specHash,
                  moduleSourceHash: sourceHash,
                  theoremName,
                  defName,
                  evidence: `lean4 kernel proof; axioms: propext,${customAx}; mem=watchdog; sandbox=bwrap`,
                }),
                differentialWitnessAssumptions: [
                  {
                    target: theoremName,
                    kind: "axiom",
                    name: customAx,
                    witnessDigest: h(`invented:${customAx}`),
                  },
                ],
              };
              const unsignedWitness = V.evaluateAntiTheaterGate({
                ...witnessInput,
                gateEvidenceHmac: signEvidence(witnessInput.audit, [
                  ...(witnessInput.assayReports ?? []),
                  ...(witnessInput.vacuityGates ?? []),
                ]),
              });
              assert.isTrue(hasRefusal(unsignedWitness, "assumptions-closed"));
              assert.isFalse(hasRefusal(unsignedWitness, "mutant-floor"));

              const { assaySpecHash: _unbound, ...withoutAssayHash } =
                cleanInput;
              assert.isTrue(
                hasRefusal(evaluateSigned(withoutAssayHash), "digest-integrity")
              );

              const pinDrift = evaluateSigned({
                ...cleanInput,
                baseSpecHash: h(`other-pin:${String(idx)}`),
              });
              assert.isTrue(hasRefusal(pinDrift, "digest-integrity"));

              const missingHashes = evaluateSigned({
                ...cleanInput,
                baseSpecHash: "",
                headSpecHash: "",
              });
              assert.isTrue(hasRefusal(missingHashes, "digest-integrity"));

              const assayDrift = evaluateSigned({
                ...cleanInput,
                assaySpecHash: h(`assay-drift:${String(idx)}`),
              });
              assert.isTrue(hasRefusal(assayDrift, "digest-integrity"));

              const badMinPct = evaluateSigned({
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
        assert.strictEqual(completed, 80);
      }),
    30_000
  );

  it.effect(
    "exhaustively checks Assay output parsing and metadata-based emitter target selection",
    () =>
      Effect.gen(function* () {
        const assayRun = yield* exhaustive({
          axes: {
            killed: [0, 4] as const,
            holes: [0, 2] as const,
            untested: [0, 1] as const,
            timedOut: [0, 1] as const,
            stillborn: [0, 2] as const,
            warnKind: ["none", "assay", "compiler"] as const,
            badSum: [false, true] as const,
          },
          prop: ({
            killed,
            holes,
            untested,
            timedOut,
            stillborn,
            warnKind,
            badSum,
          }) =>
            Effect.sync(() => {
              const actualSum =
                killed + holes + untested + timedOut + stillborn;
              const declaredTotal = badSum ? actualSum + 1 : actualSum;
              let warnLines: ReadonlyArray<string> = [];
              if (warnKind === "assay")
                warnLines = [
                  "Probe.lean:2:0: warning: thm killed no broken version; it is not shown to constrain",
                ];
              else if (warnKind === "compiler")
                warnLines = ["Probe.lean:2:0: warning: unused variable x"];
              const lines = [
                `${String(declaredTotal)} mutants: ${String(killed)} killed, ${String(holes)} holes, ${String(untested)} untested, 0 equivalent, ${String(timedOut)} timed out, ${String(stillborn)} stillborn`,
                ...(holes > 0
                  ? ["Probe.lean:1:0: error: hole: emitVerdict branch"]
                  : []),
                ...warnLines,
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
                warnKind !== "none"
              )
                expectedVerdict = "inconclusive";
              assert.strictEqual(report.verdict, expectedVerdict);
              assert.strictEqual(
                V.assayGatePassed([report]),
                expectedVerdict === "sound"
              );
            }),
        });
        assert.strictEqual(assayRun.runs, 192);
        assert.isFalse(V.assayGatePassed([]));

        let selectedRuns = 0;
        const selVerdict = yield* checkTape({
          seed: 0x5e1ec7,
          runs: 40,
          gen: (t) => {
            const count = t.int(1, 6);
            const entries = Arr.makeBy(count, (i) => ({
              mod: t.int(0, 1) === 0 ? "ModA" : "ModB",
              kind: t.pick(["def", "abbrev", "instance"] as const) ?? "def",
              prefixStyle: t.pick(["normal", "inst", "underscore"] as const),
              isPublic: t.int(0, 3) !== 0,
              isAuxiliary: t.int(0, 3) === 0,
              isProp: t.int(0, 3) === 0,
              isType: t.int(0, 3) === 0,
              isDerived: t.int(0, 3) === 0,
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
              const elaboratedDefs: ReadonlyArray<V.ElaboratedDefInfo> =
                Arr.map(entries, (e) => {
                  let stem = `emit${String(e.idx)}`;
                  if (e.prefixStyle === "inst")
                    stem = `instDecidableEqUser${String(e.idx)}`;
                  else if (e.prefixStyle === "underscore")
                    stem = `_userEmit${String(e.idx)}`;
                  return {
                    name: `${e.mod}.${stem}`,
                    moduleName: e.mod,
                    kind: e.kind,
                    isPublic: e.isPublic,
                    isAuxiliary: e.isAuxiliary,
                    isProp: e.isProp,
                    isType: e.isType,
                    isDerived: e.isDerived,
                    calls: [],
                  };
                });
              const expected = Arr.sort(
                Arr.map(
                  Arr.filter(
                    elaboratedDefs,
                    (d) =>
                      d.moduleName === "ModA" &&
                      !(d.isType && d.kind !== "def") &&
                      d.isPublic &&
                      !d.isAuxiliary &&
                      !d.isDerived &&
                      !d.isProp
                  ),
                  (d) => d.name
                ),
                Order.String
              );
              assert.deepStrictEqual(
                V.selectModuleEmitterTargets({
                  audit: { ...base, elaboratedDefs },
                  moduleName: "ModA",
                }),
                expected
              );
              selectedRuns += 1;
            }),
        });
        assert.strictEqual(selVerdict._tag, "Passed");
        assert.strictEqual(selectedRuns, 40);

        const sandboxOff = yield* Effect.result(
          V.runModuleDefinitionHoleGate({
            config: {
              projectDir: ".",
              workspaceDir: ".",
              sandboxMode: "off",
            },
            request: {
              moduleName: "ModA",
              sourcePath: "ModA.lean",
              specHash: "unpinned",
            },
            targets: ["ModA.emit"],
          })
        );
        assert.isTrue(Result.isFailure(sandboxOff));
        if (Result.isFailure(sandboxOff))
          assert.strictEqual(sandboxOff.failure.code, "sandbox-unavailable");
      }).pipe(Effect.provide(NodeServices.layer)),
    30_000
  );
});
