import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const TIMEOUT = 30_000;
const UTC_DAY_MS = 86_400_000;
const BASE_MIDNIGHT_MS = 1_780_272_000_000;

const parseJsonUnknown = S.decodeUnknownSync(S.fromJsonString(S.Unknown));
const parseJsonRecord = S.decodeUnknownSync(
  S.fromJsonString(S.Record(S.String, S.Json))
);
const encodeReceiptJson = S.encodeSync(S.fromJsonString(C.VerificationReceipt));

const isJsonRecord = (v: unknown): v is Record<string, S.Json> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const mergeRecord = (
  base: Readonly<Record<string, S.Json>>,
  overrides: Readonly<Record<string, unknown>>
): Record<string, unknown> => {
  const out: Record<string, unknown> = {};
  for (const k of Rec.keys(base)) out[k] = base[k];
  for (const k of Rec.keys(overrides)) out[k] = overrides[k];
  return out;
};

const hasCode = (
  report: C.PolicySensitivityReport,
  code: C.PolicySensitivityViolationCode,
  field?: string
): boolean =>
  Arr.some(
    report.diagnostics,
    (d) => d.code === code && (field === undefined || d.field === field)
  );

const assertValidReport = (report: C.PolicySensitivityReport): void => {
  assert.strictEqual(report.schemaVersion, C.POLICY_SENSITIVITY_SCHEMA_VERSION);
  assert.isTrue(S.is(C.PolicySensitivityReport)(report));
  const decoded = C.decodePolicySensitivityReport(
    parseJsonUnknown(JSON.stringify(report))
  );
  assert.isTrue(Result.isSuccess(decoded));
  if (Result.isSuccess(decoded))
    assert.deepStrictEqual(decoded.success, report);
};

const assertAllSensitive = (
  request: C.PolicySensitivityInput,
  expectedDiagnosticByField?: Readonly<Record<string, string>>
): C.PolicySensitivityReport => {
  const report = C.checkPolicySensitivity(request);
  assertValidReport(report);
  const expectedSorted = Arr.sort([...request.declaredFields], Order.String);
  assert.isTrue(report.accepted, JSON.stringify(report.diagnostics));
  assert.deepStrictEqual(report.declaredFields, expectedSorted);
  assert.deepStrictEqual(report.coveredFields, expectedSorted);
  assert.deepStrictEqual(report.deadFields, []);
  assert.strictEqual(report.witnesses.length, expectedSorted.length);
  for (const w of report.witnesses) {
    assert.notStrictEqual(
      w.baseVerdict.status,
      w.perturbedVerdict.status,
      `expected status flip for ${w.field}`
    );
    const expectedDiag = expectedDiagnosticByField?.[w.field];
    if (expectedDiag !== undefined) {
      const rejectVerdict =
        w.baseVerdict.status === "reject" ? w.baseVerdict : w.perturbedVerdict;
      assert.strictEqual(
        rejectVerdict.diagnosticCode,
        expectedDiag,
        `unexpected diagnostic for ${w.field}`
      );
    }
  }
  const reversed = C.checkPolicySensitivity({
    declaredFields: [...request.declaredFields].reverse(),
    perturbations: [...request.perturbations].reverse(),
    evaluator: request.evaluator,
  });
  assertValidReport(reversed);
  assert.deepStrictEqual(reversed, report);
  return report;
};

const assertDeadFieldRejected = (
  request: C.PolicySensitivityInput,
  deadField: string,
  baseDeadValue: S.Json,
  perturbedDeadValue: S.Json
): void => {
  const withDeadPerturbations: Array<C.PolicySensitivityPerturbation> = Arr.map(
    request.perturbations,
    (p) => ({
      ...p,
      basePolicy: { ...p.basePolicy, [deadField]: baseDeadValue },
      perturbedPolicy: { ...p.perturbedPolicy, [deadField]: baseDeadValue },
    })
  );
  const first = request.perturbations[0];
  assert.isDefined(first);
  withDeadPerturbations.push({
    id: `p-dead-${deadField}`,
    field: deadField,
    basePolicy: { ...first.basePolicy, [deadField]: baseDeadValue },
    perturbedPolicy: { ...first.basePolicy, [deadField]: perturbedDeadValue },
    input: first.input,
  });
  const report = C.checkPolicySensitivity({
    declaredFields: [...request.declaredFields, deadField],
    perturbations: withDeadPerturbations,
    evaluator: (policy, input) => {
      const stripped: Record<string, S.Json> = {};
      for (const f of request.declaredFields) {
        const val = policy[f];
        if (val !== undefined) stripped[f] = val;
      }
      return request.evaluator(stripped, input);
    },
  });
  assertValidReport(report);
  assert.isFalse(report.accepted);
  assert.deepStrictEqual(report.deadFields, [deadField]);
  assert.deepStrictEqual(
    report.coveredFields,
    Arr.sort([...request.declaredFields], Order.String)
  );
  assert.isTrue(hasCode(report, "dead-policy-field", deadField));
};

const assertShadowKnobsRejected = (request: C.PolicySensitivityInput): void => {
  const first = request.perturbations[0];
  assert.isDefined(first);

  const nonEnum = { ...first.basePolicy };
  Object.defineProperty(nonEnum, "hiddenKnob", {
    value: 1,
    enumerable: false,
    writable: true,
    configurable: true,
  });

  const symObj = { ...first.basePolicy };
  Object.defineProperty(symObj, Symbol("shadowKnob"), {
    value: 1,
    enumerable: true,
  });

  const accessorObj = { ...first.basePolicy };
  Object.defineProperty(accessorObj, "getterKnob", {
    get: () => 1,
    enumerable: true,
  });

  const protoJson = parseJsonRecord(
    Str.replace(/\}$/u, ',"__proto__":true}')(JSON.stringify(first.basePolicy))
  );

  const report = C.checkPolicySensitivity({
    declaredFields: request.declaredFields,
    perturbations: [
      {
        id: "shadow-enum",
        field: first.field,
        basePolicy: { ...first.basePolicy, extraKnob: 1 },
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-non-enum",
        field: first.field,
        basePolicy: nonEnum,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-sym",
        field: first.field,
        basePolicy: symObj,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-accessor",
        field: first.field,
        basePolicy: accessorObj,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
      {
        id: "shadow-proto",
        field: first.field,
        basePolicy: protoJson,
        perturbedPolicy: first.perturbedPolicy,
        input: first.input,
      },
    ],
    evaluator: request.evaluator,
  });
  assertValidReport(report);
  assert.isFalse(report.accepted);
  assert.isTrue(hasCode(report, "undeclared-policy-field", "extraKnob"));
  assert.isTrue(hasCode(report, "undeclared-policy-field", "hiddenKnob"));
  assert.isTrue(
    hasCode(report, "undeclared-policy-field", "Symbol(shadowKnob)")
  );
  assert.isTrue(hasCode(report, "undeclared-policy-field", "getterKnob"));
  assert.isTrue(hasCode(report, "undeclared-policy-field", "__proto__"));
};

const quorumEvaluator: C.PolicySensitivityEvaluator = (policy, input) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = C.decodeKernelQuorumInput(mergeRecord(input, { policy }));
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateKernelQuorum(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "proven" }
    : {
        status: "reject",
        diagnosticCode: verdict.refusals[0]?.check ?? verdict.verdict,
      };
};

const antiTheaterEvaluator: C.PolicySensitivityEvaluator = (policy, input) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const rawSurface = input["surface"];
  const rawRatio = input["ratio"];
  if (!isJsonRecord(rawSurface) || !isJsonRecord(rawRatio))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const candidate = mergeRecord(input, {
    premise: policy["premise"],
    kind: policy["kind"],
    source: policy["source"],
    baseHash: policy["baseHash"],
    surface: mergeRecord(rawSurface, {
      productionEntries: policy["productionEntries"],
      liveSinks: policy["liveSinks"],
    }),
    ratio: mergeRecord(rawRatio, {
      minPct: policy["minPct"],
    }),
  });
  const decoded = C.decodeAntiTheaterReceipt(candidate);
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.acceptAntiTheaterReceipt(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.refusals[0]?.check ?? "refused",
      };
};

const VerificationPolicyParams = S.Struct({
  maxTcbLoc: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  leanDeps: S.Array(
    S.Struct({
      root: C.WellFormedString,
      sha256: S.NullOr(C.Sha256Digest),
      meta: S.Boolean,
    })
  ),
  sandboxMode: C.SandboxMode,
  allowAxioms: S.Array(C.WellFormedString),
  vacuityMode: C.NonVacuityMode,
});

const decodePolicyParams = S.decodeUnknownResult(VerificationPolicyParams);

const buildReceipt = (
  policy: C.VerificationPolicy,
  moduleName: string,
  specHash: C.Sha256Digest
): C.VerificationReceipt => ({
  moduleName,
  specHash,
  backend: "lean4",
  toolchain: "tc-4.29",
  tcbLoc: 120,
  deBruijnBudgetLoc: policy.maxTcbLoc,
  theoremCount: 1,
  claims: [
    {
      name: `${moduleName}.sound`,
      status: "proven",
      evidence:
        "lean4 kernel: axiom-free proof; premises=0; mem=systemd; sandbox=bwrap",
      premises: [],
    },
  ],
  mode: "strict",
  policy,
});

const immutabilityPolicyEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const baseRaw = decodePolicyParams(input["basePolicy"]);
  const headRaw = decodePolicyParams(policy);
  const moduleName = input["moduleName"];
  const specHash = input["specHash"];
  if (
    Result.isFailure(baseRaw) ||
    Result.isFailure(headRaw) ||
    typeof moduleName !== "string" ||
    !S.is(C.Sha256Digest)(specHash)
  )
    return { status: "reject", diagnosticCode: "invalid-input" };
  const basePolicy = C.makeVerificationPolicy(baseRaw.success);
  const headPolicy = C.makeVerificationPolicy(headRaw.success);
  const baseReceipt = buildReceipt(basePolicy, moduleName, specHash);
  const headReceipt = buildReceipt(headPolicy, moduleName, specHash);
  const verdict = V.compareReceiptJsonPair({
    baseReceiptJson: encodeReceiptJson(baseReceipt),
    headReceiptJson: encodeReceiptJson(headReceipt),
  });
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "preserved" }
    : {
        status: "reject",
        diagnosticCode: verdict.violations[0]?.code ?? "refused",
      };
};

const revertPersistenceEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = C.decodeRevertPersistenceSeamInput(
    mergeRecord(input, { policy })
  );
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateRevertPersistenceSeam(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.findings[0]?.code ?? "refused",
      };
};

const nonInterferenceEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = C.decodeNonInterferenceSeamInput(
    mergeRecord(input, { policy })
  );
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateNonInterferenceSeam(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.witnesses[0]?.code ?? "refused",
      };
};

const conservationOutflowEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = S.decodeUnknownResult(C.ConservationOutflowInput)(
    mergeRecord(input, { policy }),
    { onExcessProperty: "error" }
  );
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateConservationOutflow(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.findings[0]?.code ?? "refused",
      };
};

const makeClaimTrace = (params: {
  readonly baseSlot: number;
  readonly baseTs: number;
  readonly claims: ReadonlyArray<{
    readonly slotOffset: number;
    readonly tsOffset: number;
    readonly actor: string;
    readonly amount: bigint;
    readonly sponsorCost?: bigint | undefined;
  }>;
}): S.Json => {
  let vault = 10_000_000n;
  let trackedVault = 10_000_000n;
  let owed = 5_000_000n;
  let sponsorVault = 1_000_000n;
  const stateJson = (): Record<string, S.Json> => ({
    vault: vault.toString(),
    trackedVault: trackedVault.toString(),
    hardReserve: "0",
    owed: owed.toString(),
    fees: "0",
    peakPayout: "0",
    cuts: "0",
    totalStakes: "0",
    sponsorVault: sponsorVault.toString(),
  });
  const initialState = stateJson();
  const transitions: Array<S.Json> = [];
  for (const c of params.claims) {
    vault -= c.amount;
    trackedVault -= c.amount;
    owed -= c.amount;
    const sponsorCost = c.sponsorCost ?? 0n;
    sponsorVault -= sponsorCost;
    transitions.push({
      kind: "claim",
      slot: params.baseSlot + c.slotOffset,
      timestampMs: params.baseTs + c.tsOffset,
      actor: c.actor,
      outflow: c.amount.toString(),
      expectedOutflow: c.amount.toString(),
      ...(sponsorCost > 0n ? { sponsorOutflow: sponsorCost.toString() } : {}),
      after: stateJson(),
    });
  }
  return {
    schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
    initialState,
    transitions,
  };
};

describe("PolicySensitivity real contract evaluator MBT suite", () => {
  it.effect(
    "proves evaluateKernelQuorum policy fields are causally sensitive and rejects dead/shadow knobs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0001,
          runs: 40,
          gen: (t) => ({
            tag: String(t.int(1, 500)),
            floor: t.int(50, 90),
          }),
          prop: ({ tag, floor }) =>
            Effect.sync(() => {
              const tc = `tc-${tag}`;
              const specHash = C.sha256Digest(`quorum-spec-${tag}`);
              const kA = `kA-${tag}`;
              const kB = `kB-${tag}`;
              const fA = `fA-${tag}`;
              const fB = `fB-${tag}`;
              const basePolicy = {
                allowedKernels: [
                  { kernelId: kA, kernelFamily: fA, toolchain: tc },
                  { kernelId: kB, kernelFamily: fB, toolchain: tc },
                ],
                minDistinctKernels: 2,
              } satisfies Record<string, S.Json>;
              const input: S.Json = {
                specHash,
                layers: {
                  primary: "passed",
                  vacuity: "passed",
                  mutantScore: floor + 5,
                  mutantFloor: floor,
                },
                attestations: [
                  {
                    kernelId: kA,
                    verdict: "accept",
                    specHash,
                    toolchain: tc,
                  },
                  {
                    kernelId: kB,
                    verdict: "accept",
                    specHash,
                    toolchain: tc,
                  },
                ],
              };
              const req: C.PolicySensitivityInput = {
                declaredFields: ["allowedKernels", "minDistinctKernels"],
                perturbations: [
                  {
                    id: "p-allowedKernels-family",
                    field: "allowedKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedKernels: [
                        { kernelId: kA, kernelFamily: fA, toolchain: tc },
                        { kernelId: kB, kernelFamily: fA, toolchain: tc },
                      ],
                    },
                    input,
                  },
                  {
                    id: "p-minDistinctKernels-raise",
                    field: "minDistinctKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      minDistinctKernels: 3,
                    },
                    input,
                  },
                ],
                evaluator: quorumEvaluator,
              };
              assertAllSensitive(req, {
                allowedKernels: "independent-kernels",
                minDistinctKernels: "independent-kernels",
              });
              assertDeadFieldRejected(req, "deadQuorumKnob", 1, 2);
              assertShadowKnobsRejected(req);

              const confounded = C.checkPolicySensitivity({
                declaredFields: req.declaredFields,
                perturbations: [
                  {
                    id: "p-confounded",
                    field: "minDistinctKernels",
                    basePolicy,
                    perturbedPolicy: {
                      allowedKernels: [
                        { kernelId: kA, kernelFamily: fA, toolchain: tc },
                      ],
                      minDistinctKernels: 3,
                    },
                    input,
                  },
                ],
                evaluator: quorumEvaluator,
              });
              assertValidReport(confounded);
              assert.isFalse(confounded.accepted);
              assert.isTrue(
                hasCode(
                  confounded,
                  "confounded-perturbation",
                  "minDistinctKernels"
                )
              );

              const inert = C.checkPolicySensitivity({
                declaredFields: req.declaredFields,
                perturbations: [
                  {
                    id: "p-allowed-valid",
                    field: "allowedKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedKernels: [
                        { kernelId: kA, kernelFamily: fA, toolchain: tc },
                        { kernelId: kB, kernelFamily: fA, toolchain: tc },
                      ],
                    },
                    input,
                  },
                  {
                    id: "p-minDistinct-inert",
                    field: "minDistinctKernels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      minDistinctKernels: 1,
                    },
                    input,
                  },
                ],
                evaluator: quorumEvaluator,
              });
              assertValidReport(inert);
              assert.isFalse(inert.accepted);
              assert.deepStrictEqual(inert.deadFields, ["minDistinctKernels"]);
              assert.isTrue(
                hasCode(inert, "dead-policy-field", "minDistinctKernels")
              );
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 40);
      }),
    TIMEOUT
  );

  it.effect(
    "proves acceptAntiTheaterReceipt gate parameters are causally sensitive and rejects dead/shadow knobs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0002,
          runs: 40,
          gen: (t) => {
            const id = t.int(1, 50);
            const total = t.int(20, 100);
            const minPct = t.int(50, 80);
            const killed = Math.min(
              total - 1,
              Math.ceil((total * minPct) / 100)
            );
            return { id, total, minPct, killed, hashTag: t.int(1, 999) };
          },
          prop: ({ id, total, minPct, killed, hashTag }) =>
            Effect.sync(() => {
              const hash = `h-${String(hashTag)}`;
              const basePolicy = {
                baseHash: hash,
                kind: "universal",
                liveSinks: [3],
                minPct,
                premise: [id, id + 1],
                productionEntries: [0],
                source: "kernel",
              } satisfies Record<string, S.Json>;
              const input: S.Json = {
                witness: id,
                surface: {
                  calls: [[0, 1]],
                  verifiedFunction: 1,
                  verifiedOutputField: 2,
                  flows: [[2, 3]],
                },
                ratio: {
                  mutantsKilled: killed,
                  mutantsTotal: total,
                },
                observed: "proven",
                claimed: "proven",
                ledger: {
                  entries: [{ id, active: true }],
                  differentialWitnesses: [id],
                  humanSignOffs: [],
                },
                replayDigest: `replay-${String(id)}`,
                headHash: hash,
              };
              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "baseHash",
                  "kind",
                  "liveSinks",
                  "minPct",
                  "premise",
                  "productionEntries",
                  "source",
                ],
                perturbations: [
                  {
                    id: "p-baseHash",
                    field: "baseHash",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, baseHash: `${hash}-x` },
                    input,
                  },
                  {
                    id: "p-kind",
                    field: "kind",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, kind: "groundRfl" },
                    input,
                  },
                  {
                    id: "p-liveSinks",
                    field: "liveSinks",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, liveSinks: [99] },
                    input,
                  },
                  {
                    id: "p-minPct",
                    field: "minPct",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, minPct: 100 },
                    input,
                  },
                  {
                    id: "p-premise",
                    field: "premise",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, premise: [id + 10] },
                    input,
                  },
                  {
                    id: "p-productionEntries",
                    field: "productionEntries",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, productionEntries: [99] },
                    input,
                  },
                  {
                    id: "p-source",
                    field: "source",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, source: "static" },
                    input,
                  },
                ],
                evaluator: antiTheaterEvaluator,
              };
              assertAllSensitive(req, {
                baseHash: "digest-integrity",
                kind: "universal-statement",
                liveSinks: "callgraph-binding",
                minPct: "mutant-floor",
                premise: "non-vacuity",
                productionEntries: "callgraph-binding",
                source: "kernel-replay",
              });
              assertDeadFieldRejected(req, "ignoredReceiptNote", "a", "b");
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 40);
      }),
    TIMEOUT
  );

  it.effect(
    "proves VerificationPolicy fields in compareReceiptJsonPair are causally sensitive and rejects dead/shadow knobs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0003,
          runs: 40,
          gen: (t) => ({
            budget: 2_000 + t.int(0, 500),
            tag: String(t.int(1, 999)),
          }),
          prop: ({ budget, tag }) =>
            Effect.sync(() => {
              const pinA = C.sha256Digest(`dep-a-${tag}`);
              const pinB = C.sha256Digest(`dep-b-${tag}`);
              const specHash = C.sha256Digest(`imm-spec-${tag}`);
              const basePolicy = {
                maxTcbLoc: budget,
                leanDeps: [{ root: "Dep", sha256: pinA, meta: false }],
                sandboxMode: "strict",
                allowAxioms: [],
                vacuityMode: "require-witness",
              } satisfies Record<string, S.Json>;
              const input: S.Json = {
                basePolicy,
                moduleName: `Mod${tag}`,
                specHash,
              };
              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "allowAxioms",
                  "leanDeps",
                  "maxTcbLoc",
                  "sandboxMode",
                  "vacuityMode",
                ],
                perturbations: [
                  {
                    id: "p-allowAxioms",
                    field: "allowAxioms",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowAxioms: ["Custom.gift"],
                    },
                    input,
                  },
                  {
                    id: "p-leanDeps",
                    field: "leanDeps",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      leanDeps: [{ root: "Dep", sha256: pinB, meta: false }],
                    },
                    input,
                  },
                  {
                    id: "p-maxTcbLoc",
                    field: "maxTcbLoc",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      maxTcbLoc: budget + 50,
                    },
                    input,
                  },
                  {
                    id: "p-sandboxMode",
                    field: "sandboxMode",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sandboxMode: "auto",
                    },
                    input,
                  },
                  {
                    id: "p-vacuityMode",
                    field: "vacuityMode",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      vacuityMode: "refute-vacuous",
                    },
                    input,
                  },
                ],
                evaluator: immutabilityPolicyEvaluator,
              };
              assertAllSensitive(req, {
                allowAxioms: "policy-weakened",
                leanDeps: "policy-weakened",
                maxTcbLoc: "budget-raised",
                sandboxMode: "policy-weakened",
                vacuityMode: "policy-weakened",
              });
              assertDeadFieldRejected(req, "unusedAuditLabel", "v1", "v2");
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 40);
      }),
    TIMEOUT
  );

  it.effect(
    "proves all 9 CircuitBreakerPolicy fields in evaluateRevertPersistenceSeam are causally sensitive",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0004,
          runs: 30,
          gen: (t) => ({
            slot0: 1_000 + t.int(0, 500),
            ts0: 1_780_000_000_000 + t.int(0, 50_000),
          }),
          prop: ({ slot0, ts0 }) =>
            Effect.sync(() => {
              const basePolicy = {
                maxDrawdownBps: 1500,
                breachComparison: "gte",
                guardedActions: ["fillOrder", "openPosition", "withdraw"],
                additionalThresholds: [
                  {
                    metric: "netDeltaExposure",
                    maxValue: "10000",
                    comparison: "gte",
                  },
                ],
                allowAuthorizedReset: true,
                resetAuthorities: ["RiskCouncil"],
                resetCooldownSlots: 10,
                resetCooldownMs: 60_000,
                allowPeakRebaseOnReset: true,
              } satisfies Record<string, S.Json>;

              const healthyPre = {
                halted: false,
                tripCount: 0,
                peakEquity: "10000",
                currentEquity: "10000",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const drawdownPost = {
                halted: false,
                tripCount: 0,
                peakEquity: "10000",
                currentEquity: "8800",
                metrics: { netDeltaExposure: "5000" },
              } satisfies Record<string, S.Json>;

              const normalTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-normal",
                initialState: healthyPre,
                steps: [
                  {
                    txId: "tx-fill",
                    slot: slot0,
                    timestampMs: ts0,
                    actor: "Trader",
                    kind: "fillOrder",
                    txOutcome: "committed",
                    actionExecuted: true,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8800",
                    evaluatedMetrics: { netDeltaExposure: "5000" },
                    preState: healthyPre,
                    postState: drawdownPost,
                  },
                ],
              };

              const boundaryPost = {
                halted: false,
                tripCount: 0,
                peakEquity: "10000",
                currentEquity: "8500",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const boundaryTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-boundary",
                initialState: healthyPre,
                steps: [
                  {
                    txId: "tx-boundary",
                    slot: slot0,
                    timestampMs: ts0,
                    actor: "Trader",
                    kind: "fillOrder",
                    txOutcome: "committed",
                    actionExecuted: true,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8500",
                    evaluatedMetrics: { netDeltaExposure: "1000" },
                    preState: healthyPre,
                    postState: boundaryPost,
                  },
                ],
              };

              const trippedState = {
                halted: true,
                tripCount: 1,
                peakEquity: "10000",
                currentEquity: "8000",
                trippedAtSlot: slot0,
                trippedAtTimestampMs: ts0,
                tripReason: "drawdown-breach",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const tripStep = {
                txId: "tx-trip",
                slot: slot0,
                timestampMs: ts0,
                actor: "Keeper",
                kind: "tripBreaker",
                txOutcome: "committed-trip",
                actionExecuted: false,
                attemptedTrip: true,
                breachObserved: true,
                evaluatedEquity: "8000",
                evaluatedMetrics: { netDeltaExposure: "1000" },
                preState: healthyPre,
                postState: trippedState,
              } satisfies Record<string, S.Json>;

              const haltedSettleTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-guarded",
                initialState: healthyPre,
                steps: [
                  tripStep,
                  {
                    txId: "tx-settle-while-halted",
                    slot: slot0 + 1,
                    timestampMs: ts0 + 1_000,
                    actor: "Keeper",
                    kind: "settle",
                    txOutcome: "committed",
                    actionExecuted: true,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8000",
                    evaluatedMetrics: { netDeltaExposure: "1000" },
                    preState: trippedState,
                    postState: trippedState,
                  },
                ],
              };

              const resetPostRebased = {
                halted: false,
                tripCount: 1,
                peakEquity: "8000",
                currentEquity: "8000",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const resetTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-reset",
                initialState: healthyPre,
                steps: [
                  tripStep,
                  {
                    txId: "tx-reset",
                    slot: slot0 + 20,
                    timestampMs: ts0 + 100_000,
                    actor: "RiskCouncil",
                    kind: "resetBreaker",
                    txOutcome: "committed",
                    actionExecuted: false,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8000",
                    evaluatedMetrics: { netDeltaExposure: "1000" },
                    rebasePeakEquity: true,
                    preState: trippedState,
                    postState: resetPostRebased,
                  },
                ],
              };

              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "additionalThresholds",
                  "allowAuthorizedReset",
                  "allowPeakRebaseOnReset",
                  "breachComparison",
                  "guardedActions",
                  "maxDrawdownBps",
                  "resetAuthorities",
                  "resetCooldownMs",
                  "resetCooldownSlots",
                ],
                perturbations: [
                  {
                    id: "p-maxDrawdownBps",
                    field: "maxDrawdownBps",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, maxDrawdownBps: 1000 },
                    input: normalTrace,
                  },
                  {
                    id: "p-breachComparison",
                    field: "breachComparison",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, breachComparison: "gt" },
                    input: boundaryTrace,
                  },
                  {
                    id: "p-guardedActions",
                    field: "guardedActions",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      guardedActions: [
                        "fillOrder",
                        "openPosition",
                        "withdraw",
                        "settle",
                      ],
                    },
                    input: haltedSettleTrace,
                  },
                  {
                    id: "p-additionalThresholds",
                    field: "additionalThresholds",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      additionalThresholds: [
                        {
                          metric: "netDeltaExposure",
                          maxValue: "4000",
                          comparison: "gte",
                        },
                      ],
                    },
                    input: normalTrace,
                  },
                  {
                    id: "p-allowAuthorizedReset",
                    field: "allowAuthorizedReset",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowAuthorizedReset: false,
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-resetAuthorities",
                    field: "resetAuthorities",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      resetAuthorities: ["OtherCouncil"],
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-resetCooldownSlots",
                    field: "resetCooldownSlots",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      resetCooldownSlots: 30,
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-resetCooldownMs",
                    field: "resetCooldownMs",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      resetCooldownMs: 150_000,
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-allowPeakRebaseOnReset",
                    field: "allowPeakRebaseOnReset",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowPeakRebaseOnReset: false,
                    },
                    input: resetTrace,
                  },
                ],
                evaluator: revertPersistenceEvaluator,
              };

              assertAllSensitive(req);
              assertDeadFieldRejected(req, "deadBreakerFlag", false, true);
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 30);
      }),
    TIMEOUT
  );

  it.effect(
    "proves all 7 NonInterferencePolicy fields in evaluateNonInterferenceSeam are causally sensitive",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0005,
          runs: 30,
          gen: (t) => ({
            strike: 100_000 + t.int(0, 50_000),
            cut: String(t.int(1_000, 9_000)),
            fee: String(t.int(100, 900)),
          }),
          prop: ({ strike, cut, fee }) =>
            Effect.sync(() => {
              const basePolicy = {
                declaredChannels: ["returnData"],
                requiredPublicStateFields: ["poolStateHash"],
                allowedPublicStateFields: ["poolStateHash", "status"],
                requiredAmountFields: ["protocolRebate"],
                allowedAmountFields: ["protocolRebate", "keeperTip"],
                declaredEventNames: ["OrderFilled"],
                requiredPerturbedPrivateFields: ["volSurface.atmVol"],
              } satisfies Record<string, S.Json>;

              const makeTrace = (opts: {
                readonly includeStatus: boolean;
                readonly includeTip: boolean;
              }): S.Json => {
                const publicOutput = {
                  onChainState: {
                    poolStateHash: `state-${String(strike)}`,
                    ...(opts.includeStatus ? { status: "active" } : {}),
                  },
                  amounts: {
                    cut,
                    fee,
                    additional: {
                      protocolRebate: "25",
                      ...(opts.includeTip ? { keeperTip: "5" } : {}),
                    },
                  },
                  events: [
                    {
                      seq: 1,
                      name: "OrderFilled",
                      payload: { strike },
                    },
                  ],
                  channels: {
                    returnData: { ok: true },
                  },
                } satisfies Record<string, S.Json>;
                return {
                  schemaVersion: C.NON_INTERFERENCE_SCHEMA_VERSION,
                  law: C.EQUITY_NON_INTERFERENCE_LAW,
                  seamId: "ni-policy-sensitivity",
                  assetId: "SOL-USD",
                  runs: [
                    {
                      runId: "run-a",
                      publicInput: { strike },
                      privateInput: { volSurface: { atmVol: 50, skew: 10 } },
                      publicOutput,
                    },
                    {
                      runId: "run-b",
                      publicInput: { strike },
                      privateInput: { volSurface: { atmVol: 80, skew: 10 } },
                      publicOutput,
                    },
                  ],
                };
              };

              const minimalTrace = makeTrace({
                includeStatus: false,
                includeTip: false,
              });
              const richTrace = makeTrace({
                includeStatus: true,
                includeTip: true,
              });

              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "allowedAmountFields",
                  "allowedPublicStateFields",
                  "declaredChannels",
                  "declaredEventNames",
                  "requiredAmountFields",
                  "requiredPerturbedPrivateFields",
                  "requiredPublicStateFields",
                ],
                perturbations: [
                  {
                    id: "p-declaredChannels",
                    field: "declaredChannels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      declaredChannels: ["otherChannel"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-requiredPublicStateFields",
                    field: "requiredPublicStateFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      requiredPublicStateFields: ["poolStateHash", "status"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-allowedPublicStateFields",
                    field: "allowedPublicStateFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedPublicStateFields: ["poolStateHash"],
                    },
                    input: richTrace,
                  },
                  {
                    id: "p-requiredAmountFields",
                    field: "requiredAmountFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      requiredAmountFields: ["protocolRebate", "keeperTip"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-allowedAmountFields",
                    field: "allowedAmountFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedAmountFields: ["protocolRebate"],
                    },
                    input: richTrace,
                  },
                  {
                    id: "p-declaredEventNames",
                    field: "declaredEventNames",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      declaredEventNames: ["FeeSettled"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-requiredPerturbedPrivateFields",
                    field: "requiredPerturbedPrivateFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      requiredPerturbedPrivateFields: ["volSurface.skew"],
                    },
                    input: minimalTrace,
                  },
                ],
                evaluator: nonInterferenceEvaluator,
              };

              assertAllSensitive(req, {
                allowedAmountFields: "undeclared-channel",
                allowedPublicStateFields: "undeclared-channel",
                declaredChannels: "undeclared-channel",
                declaredEventNames: "undeclared-channel",
                requiredAmountFields: "missing-public-field",
                requiredPerturbedPrivateFields: "missing-private-perturbation",
                requiredPublicStateFields: "missing-public-field",
              });
              assertDeadFieldRejected(req, "deadChannelHint", "x", "y");
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 30);
      }),
    TIMEOUT
  );

  it.effect(
    "proves all 15 OutflowCapPolicy fields in evaluateConservationOutflow are causally sensitive",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0006,
          runs: 25,
          gen: (t) => ({
            baseSlot: 50_000 + t.int(0, 500),
            dayOffset: t.int(1_000, 10_000),
          }),
          prop: ({ baseSlot, dayOffset }) =>
            Effect.sync(() => {
              const baseTs = BASE_MIDNIGHT_MS + dayOffset;
              const basePolicy = {
                rollingWindowMs: UTC_DAY_MS,
                perWalletSlotOutflowCap: "400000",
                globalSlotOutflowCap: "600000",
                perWalletSlotOpCap: 2,
                globalSlotOpCap: 3,
                perWalletRollingOutflowCap: "500000",
                globalRollingOutflowCap: "800000",
                perWalletRollingOpCap: 3,
                globalRollingOpCap: 4,
                perWalletUtcDayOutflowCap: "500000",
                globalUtcDayOutflowCap: "800000",
                sponsorPerWalletSlotCap: "10000",
                sponsorGlobalSlotCap: "20000",
                sponsorPerWalletRollingCap: "25000",
                sponsorGlobalRollingCap: "50000",
              } satisfies Record<string, S.Json>;

              const singleClaimTrace = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                    sponsorCost: 5_000n,
                  },
                ],
              });

              const sameSlotTwoWalletAClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                  },
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                  },
                ],
              });

              const sameSlotTwoWalletsClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                  },
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletB",
                    amount: 100_000n,
                  },
                ],
              });

              const multiSlotWalletAClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 150_000n,
                  },
                  {
                    slotOffset: 5,
                    tsOffset: 60_000,
                    actor: "WalletA",
                    amount: 150_000n,
                  },
                ],
              });

              const multiSlotTwoWalletsClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 150_000n,
                  },
                  {
                    slotOffset: 5,
                    tsOffset: 60_000,
                    actor: "WalletB",
                    amount: 150_000n,
                  },
                ],
              });

              const wideRollingClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 300_000n,
                  },
                  {
                    slotOffset: 1_000,
                    tsOffset: Math.floor(UTC_DAY_MS * 1.5),
                    actor: "WalletA",
                    amount: 300_000n,
                  },
                ],
              });

              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "globalRollingOpCap",
                  "globalRollingOutflowCap",
                  "globalSlotOpCap",
                  "globalSlotOutflowCap",
                  "globalUtcDayOutflowCap",
                  "perWalletRollingOpCap",
                  "perWalletRollingOutflowCap",
                  "perWalletSlotOpCap",
                  "perWalletSlotOutflowCap",
                  "perWalletUtcDayOutflowCap",
                  "rollingWindowMs",
                  "sponsorGlobalRollingCap",
                  "sponsorGlobalSlotCap",
                  "sponsorPerWalletRollingCap",
                  "sponsorPerWalletSlotCap",
                ],
                perturbations: [
                  {
                    id: "p-rollingWindowMs",
                    field: "rollingWindowMs",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      rollingWindowMs: UTC_DAY_MS * 2,
                    },
                    input: wideRollingClaims,
                  },
                  {
                    id: "p-perWalletSlotOutflowCap",
                    field: "perWalletSlotOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletSlotOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-globalSlotOutflowCap",
                    field: "globalSlotOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalSlotOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-perWalletSlotOpCap",
                    field: "perWalletSlotOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletSlotOpCap: 1,
                    },
                    input: sameSlotTwoWalletAClaims,
                  },
                  {
                    id: "p-globalSlotOpCap",
                    field: "globalSlotOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalSlotOpCap: 1,
                    },
                    input: sameSlotTwoWalletsClaims,
                  },
                  {
                    id: "p-perWalletRollingOutflowCap",
                    field: "perWalletRollingOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletRollingOutflowCap: "200000",
                    },
                    input: multiSlotWalletAClaims,
                  },
                  {
                    id: "p-globalRollingOutflowCap",
                    field: "globalRollingOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalRollingOutflowCap: "200000",
                    },
                    input: multiSlotTwoWalletsClaims,
                  },
                  {
                    id: "p-perWalletRollingOpCap",
                    field: "perWalletRollingOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletRollingOpCap: 1,
                    },
                    input: multiSlotWalletAClaims,
                  },
                  {
                    id: "p-globalRollingOpCap",
                    field: "globalRollingOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalRollingOpCap: 1,
                    },
                    input: multiSlotTwoWalletsClaims,
                  },
                  {
                    id: "p-perWalletUtcDayOutflowCap",
                    field: "perWalletUtcDayOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletUtcDayOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-globalUtcDayOutflowCap",
                    field: "globalUtcDayOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalUtcDayOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorPerWalletSlotCap",
                    field: "sponsorPerWalletSlotCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorPerWalletSlotCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorGlobalSlotCap",
                    field: "sponsorGlobalSlotCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorGlobalSlotCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorPerWalletRollingCap",
                    field: "sponsorPerWalletRollingCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorPerWalletRollingCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorGlobalRollingCap",
                    field: "sponsorGlobalRollingCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorGlobalRollingCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                ],
                evaluator: conservationOutflowEvaluator,
              };

              assertAllSensitive(req, {
                globalRollingOpCap: "global-rolling-op-cap-exceeded",
                globalRollingOutflowCap: "global-rolling-outflow-exceeded",
                globalSlotOpCap: "global-slot-op-cap-exceeded",
                globalSlotOutflowCap: "global-slot-outflow-exceeded",
                globalUtcDayOutflowCap: "global-utc-day-outflow-exceeded",
                perWalletRollingOpCap: "per-wallet-rolling-op-cap-exceeded",
                perWalletRollingOutflowCap:
                  "per-wallet-rolling-outflow-exceeded",
                perWalletSlotOpCap: "per-wallet-slot-op-cap-exceeded",
                perWalletSlotOutflowCap: "per-wallet-slot-outflow-exceeded",
                perWalletUtcDayOutflowCap:
                  "per-wallet-utc-day-outflow-exceeded",
                rollingWindowMs: "per-wallet-rolling-outflow-exceeded",
                sponsorGlobalRollingCap: "sponsor-outflow-cap-exceeded",
                sponsorGlobalSlotCap: "sponsor-outflow-cap-exceeded",
                sponsorPerWalletRollingCap: "sponsor-outflow-cap-exceeded",
                sponsorPerWalletSlotCap: "sponsor-outflow-cap-exceeded",
              });
              assertDeadFieldRejected(req, "deadOutflowCap", "100", "200");
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 25);
      }),
    TIMEOUT
  );
});
