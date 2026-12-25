import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

const codesOf = (v: C.CrossTargetOracleVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

const assertValidVerdict = (v: C.CrossTargetOracleVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetOracleVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.violations.length === 0);
  if (v.accepted) assert.isNull(v.firstMismatch);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const permute = <T>(t: Tape, xs: ReadonlyArray<T>): ReadonlyArray<T> => {
  const out = [...xs];
  for (let i = out.length - 1; i > 0; i -= 1) {
    const j = t.int(0, i);
    const a = out[i];
    const b = out[j];
    if (a !== undefined && b !== undefined) {
      out[i] = b;
      out[j] = a;
    }
  }
  return out;
};

const simulateBouncing = (o: {
  readonly steps: number;
  readonly entityCount: number;
  readonly limit: number;
  readonly negLimitBugEntity?: number;
}): ReadonlyArray<C.CrossTargetStep> => {
  const xs = Arr.makeBy(o.entityCount, (i) =>
    i % 2 === 0 ? -o.limit + i : o.limit - i
  );
  const vs: Array<number> = Arr.makeBy(o.entityCount, (i) =>
    i % 2 === 0 ? -1 : 1
  );
  const out: Array<C.CrossTargetStep> = [];
  for (let tick = 0; tick < o.steps; tick += 1) {
    const entities: Array<{ readonly id: number; readonly x: number }> = [];
    const events: Array<{ readonly kind: string; readonly entity: number }> =
      [];
    for (let i = 0; i < o.entityCount; i += 1) {
      let nextX = (xs[i] ?? 0) + (vs[i] ?? 1);
      if (nextX > o.limit) {
        nextX = o.limit;
        vs[i] = -(vs[i] ?? 1);
        events.push({ kind: "hit-pos-limit", entity: i });
      } else if (nextX < -o.limit) {
        nextX = o.negLimitBugEntity === i ? -o.limit + 0.25 : -o.limit;
        vs[i] = -(vs[i] ?? -1);
        events.push({ kind: "hit-neg-limit", entity: i });
      }
      xs[i] = nextX;
      entities.push({ id: i, x: nextX });
    }
    out.push({ tick, state: { entities }, events });
  }
  return out;
};

describe("cross-target differential seam oracle MBT", () => {
  it.effect(
    "accepts identical multi-target traces independent of trace ordering and matches runner and JSON entrypoints",
    () =>
      checkTapeRuns({
        seed: 0x2842_0001,
        runs: 60,
        concurrency: 4,
        gen: (t) => {
          const useStandard = t.int(0, 1) === 1;
          const targets = useStandard
            ? [...C.STANDARD_SEAM_TARGETS]
            : Arr.makeBy(t.int(2, 4), (i) => `custom-target-${String(i)}`);
          const stepCount = t.int(2, 12);
          const steps: ReadonlyArray<C.CrossTargetStep> = Arr.makeBy(
            stepCount,
            (i) => ({
              tick: i * 2,
              state: {
                energy: t.int(-50, 50) / 4,
                entities: Arr.makeBy(t.int(2, 4), (e) => ({
                  id: e,
                  pos: t.int(-20, 20) / 2,
                })),
              },
              events: i % 2 === 0 ? [{ kind: "tick", seq: i }] : [],
            })
          );
          const permutedTargets = permute(t, targets);
          return { targets, permutedTargets, steps };
        },
        prop: ({ targets, permutedTargets, steps }) =>
          Effect.sync(() => {
            const tracesA: ReadonlyArray<C.CrossTargetTrace> = Arr.map(
              targets,
              (target) => ({ target, status: "ok", steps })
            );
            const tracesB: ReadonlyArray<C.CrossTargetTrace> = Arr.map(
              permutedTargets,
              (target) => ({ target, status: "ok", steps })
            );
            const inputA: C.CrossTargetOracleInput = {
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "physics/cross-target",
              declaredTargets: targets,
              traces: tracesA,
            };
            const inputB: C.CrossTargetOracleInput = {
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "physics/cross-target",
              declaredTargets: permutedTargets,
              traces: tracesB,
            };
            const vA = C.evaluateCrossTargetOracle(inputA);
            const vB = C.evaluateCrossTargetOracle(inputB);
            const vJson = C.evaluateCrossTargetOracleJson(
              C.encodeTraceJson(inputA)
            );
            const vRun = C.runCrossTargetOracle({
              seamId: "physics/cross-target",
              declaredTargets: targets,
              runners: Arr.map(targets, (target) => ({
                target,
                run: () => steps,
              })),
            });
            assertValidVerdict(vA);
            assert.isTrue(vA.accepted);
            assert.strictEqual(vA.stepsChecked, steps.length);
            assert.deepStrictEqual(vB, vA);
            assert.deepStrictEqual(vJson, vA);
            assert.deepStrictEqual(vRun, vA);
          }),
      })
  );

  it.effect(
    "enforces fail-closed target completeness, step/event alignment, and runner error capture",
    () =>
      checkTapeRuns({
        seed: 0x2842_0002,
        runs: 70,
        concurrency: 4,
        gen: (t) => ({
          fault: t.int(0, 10),
          stepCount: t.int(2, 6),
        }),
        prop: ({ fault, stepCount }) =>
          Effect.sync(() => {
            const baseSteps: ReadonlyArray<C.CrossTargetStep> = Arr.makeBy(
              stepCount,
              (i) => ({
                tick: i,
                state: { x: i },
                events: [{ e: i }],
              })
            );
            const targets = [...C.STANDARD_SEAM_TARGETS];

            if (fault === 0) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/one-target",
                declaredTargets: ["native-rust"],
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "insufficient-targets");
              return;
            }
            if (fault === 1) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/dup-declared",
                declaredTargets: ["native-rust", "native-rust", "wasm"],
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "duplicate-target");
              return;
            }
            if (fault === 2) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/missing-wgsl",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "missing-target");
              return;
            }
            if (fault === 3) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/skipped-wgsl",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                  {
                    target: "wgsl",
                    status: "skipped",
                    steps: [],
                    errorMessage: "no GPU",
                  },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "target-incomplete");
              return;
            }
            if (fault === 4) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/empty-trace",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: [] },
                  { target: "wasm", status: "ok", steps: [] },
                  { target: "wgsl", status: "ok", steps: [] },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "empty-trace");
              return;
            }
            if (fault === 5) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/undeclared",
                declaredTargets: ["native-rust", "wasm"],
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                  { target: "wgsl", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "undeclared-target");
              return;
            }
            if (fault === 6) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/step-len",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: baseSteps.slice(0, stepCount - 1),
                  },
                  { target: "wgsl", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "step-count-mismatch");
              assert.strictEqual(v.firstMismatch?.phase, "length");
              return;
            }
            if (fault === 7) {
              const badEvents = Arr.map(baseSteps, (s, idx) =>
                idx === stepCount - 1 ? { ...s, events: [] } : s
              );
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/event-len",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                  { target: "wgsl", status: "ok", steps: badEvents },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "event-count-mismatch");
              assert.strictEqual(v.firstMismatch?.fieldPath, "events.length");
              return;
            }
            if (fault === 8) {
              const regressed = Arr.map(baseSteps, (s, idx) =>
                idx === stepCount - 1 ? { ...s, tick: 0 } : s
              );
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/non-mono",
                declaredTargets: ["native-rust", "wasm"],
                traces: [
                  { target: "native-rust", status: "ok", steps: regressed },
                  { target: "wasm", status: "ok", steps: regressed },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "non-monotonic-tick");
              return;
            }
            if (fault === 9) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/min-steps",
                declaredTargets: ["native-rust", "wasm"],
                minSteps: stepCount + 2,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "insufficient-steps");
              return;
            }
            const v = C.runCrossTargetOracle({
              seamId: "fail/runner-panic",
              declaredTargets: targets,
              runners: [
                { target: "native-rust", run: () => baseSteps },
                { target: "wasm", run: () => baseSteps },
                {
                  target: "wgsl",
                  run: () => {
                    throw new Error("shader compile error");
                  },
                },
              ],
            });
            assertValidVerdict(v);
            assert.isFalse(v.accepted);
            assert.include(codesOf(v), "target-incomplete");
          }),
      })
  );

  it.effect(
    "enforces IEEE-754 edge semantics (NaN, ±Infinity, -0 vs +0, f32 overflow, all-pairs anti-widening) and prototype safety",
    () =>
      checkTapeRuns({
        seed: 0x2842_0003,
        runs: 60,
        concurrency: 4,
        gen: (t) => ({
          edge: t.int(0, 9),
          epsPow: t.int(2, 6),
        }),
        prop: ({ edge, epsPow }) =>
          Effect.sync(() => {
            const pair = (a: unknown, b: unknown, tolerance?: unknown) =>
              C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "ieee754/edge",
                declaredTargets: ["native-rust", "wasm"],
                ...(tolerance === undefined ? {} : { tolerance }),
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    steps: [{ tick: 0, state: { v: a }, events: [] }],
                  },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: [{ tick: 0, state: { v: b }, events: [] }],
                  },
                ],
              });

            if (edge === 0) {
              const strictNegZero = pair(-0, 0);
              assertValidVerdict(strictNegZero);
              assert.isFalse(strictNegZero.accepted);
              assert.strictEqual(
                strictNegZero.firstMismatch?.leftValue,
                '["n","-0"]'
              );
              assert.strictEqual(
                strictNegZero.firstMismatch?.rightValue,
                '["n",0]'
              );

              const ulpNegZero = pair(-0, 0, {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "ulp",
                    maxUlps: 4,
                    reason: "f32 rounding envelope",
                  },
                },
              });
              assert.isFalse(ulpNegZero.accepted);

              const globalEquivNegZero = pair(-0, 0, {
                mode: "exact",
                signedZeroPolicy: "equivalent",
              });
              assertValidVerdict(globalEquivNegZero);
              assert.isFalse(globalEquivNegZero.accepted);
              assert.include(codesOf(globalEquivNegZero), "invalid-input");

              const globalEquivWithReason = pair(-0, 0, {
                mode: "exact",
                signedZeroPolicy: "equivalent",
                reason: "global relaxation must fail",
              });
              assertValidVerdict(globalEquivWithReason);
              assert.isFalse(globalEquivWithReason.accepted);
              assert.include(codesOf(globalEquivWithReason), "invalid-input");

              const unreasonedFieldNegZero = pair(-0, 0, {
                mode: "exact",
                fieldPolicies: {
                  v: { mode: "exact", signedZeroPolicy: "equivalent" },
                },
              });
              assertValidVerdict(unreasonedFieldNegZero);
              assert.isFalse(unreasonedFieldNegZero.accepted);
              assert.include(codesOf(unreasonedFieldNegZero), "invalid-input");

              const perFieldNegZero = pair(-0, 0, {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "exact",
                    signedZeroPolicy: "equivalent",
                    reason: "wgsl zero sign normalization",
                  },
                },
              });
              assertValidVerdict(perFieldNegZero);
              assert.isTrue(perFieldNegZero.accepted);

              const directUnreasoned = C.compareSeamNumbers({
                left: -0,
                right: 0,
                policy: { mode: "exact", signedZeroPolicy: "equivalent" },
              });
              assert.isFalse(directUnreasoned.equal);

              const bypassPolicy: C.SeamFloatPolicy = { mode: "exact" };
              Object.assign(bypassPolicy, {
                signedZeroPolicy: "equivalent",
                reason: "attempted global bypass",
              });
              const directBypass = C.compareSeamValues({
                left: { other: -0 },
                right: { other: 0 },
                policy: bypassPolicy,
              });
              assert.isDefined(directBypass);

              const vOnlyPolicy: C.SeamFloatPolicy = {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "exact",
                    signedZeroPolicy: "equivalent",
                    reason: "wgsl zero sign normalization",
                  },
                },
              };
              assert.isUndefined(
                C.compareSeamValues({
                  left: -0,
                  right: 0,
                  policy: vOnlyPolicy,
                  rootPath: "v",
                })
              );
              assert.isUndefined(
                C.compareSeamValues({
                  left: -0,
                  right: 0,
                  policy: vOnlyPolicy,
                  rootPath: "state.v",
                })
              );
              for (const prefixed of ["statev", "eventsv", "actionsv"]) {
                const leaked = C.compareSeamValues({
                  left: -0,
                  right: 0,
                  policy: vOnlyPolicy,
                  rootPath: prefixed,
                });
                assert.isDefined(leaked);
                assert.strictEqual(leaked.path, prefixed);
                assert.strictEqual(leaked.distance?.signedZeroDiff, true);
              }
              const statevOracle = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "ieee754/statev-no-leak",
                declaredTargets: ["native-rust", "wasm"],
                tolerance: vOnlyPolicy,
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    steps: [{ tick: 0, state: { statev: -0 }, events: [] }],
                  },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: [{ tick: 0, state: { statev: 0 }, events: [] }],
                  },
                ],
              });
              assertValidVerdict(statevOracle);
              assert.isFalse(statevOracle.accepted);
              assert.strictEqual(statevOracle.firstMismatch?.field, "statev");
              return;
            }
            if (edge === 1) {
              const nanDefault = pair(Number.NaN, Number.NaN);
              assertValidVerdict(nanDefault);
              assert.isFalse(nanDefault.accepted);

              const globalNanEqual = pair(Number.NaN, Number.NaN, {
                mode: "exact",
                nanPolicy: "canonical-equal",
              });
              assertValidVerdict(globalNanEqual);
              assert.isFalse(globalNanEqual.accepted);
              assert.include(codesOf(globalNanEqual), "invalid-input");

              const globalNanWithReason = pair(Number.NaN, Number.NaN, {
                mode: "exact",
                nanPolicy: "canonical-equal",
                reason: "global NaN relaxation must fail",
              });
              assertValidVerdict(globalNanWithReason);
              assert.isFalse(globalNanWithReason.accepted);
              assert.include(codesOf(globalNanWithReason), "invalid-input");

              const unreasonedNanField = pair(Number.NaN, Number.NaN, {
                mode: "exact",
                fieldPolicies: {
                  v: { mode: "exact", nanPolicy: "canonical-equal" },
                },
              });
              assertValidVerdict(unreasonedNanField);
              assert.isFalse(unreasonedNanField.accepted);
              assert.include(codesOf(unreasonedNanField), "invalid-input");

              const directNativeBitIdentical = C.compareSeamNumbers({
                left: Number.NaN,
                right: Number.NaN,
                policy: {
                  mode: "exact",
                  nanPolicy: "bit-identical",
                  reason: "bit-identical requires tagged IEEE-754 bits",
                },
              });
              assert.isFalse(directNativeBitIdentical.equal);
              assert.strictEqual(
                directNativeBitIdentical.reason,
                "nan-forbidden"
              );

              const nativeNanBitIdentical = pair(Number.NaN, Number.NaN, {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "exact",
                    nanPolicy: "bit-identical",
                    reason: "bit-identical requires tagged IEEE-754 bits",
                  },
                },
              });
              assertValidVerdict(nativeNanBitIdentical);
              assert.isFalse(nativeNanBitIdentical.accepted);
              assert.include(
                codesOf(nativeNanBitIdentical),
                "trace-divergence"
              );

              const nanEqual = pair(Number.NaN, Number.NaN, {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "exact",
                    nanPolicy: "canonical-equal",
                    reason: "documented NaN parity on v",
                  },
                },
              });
              assertValidVerdict(nanEqual);
              assert.isTrue(nanEqual.accepted);

              const nanVsZero = pair(Number.NaN, 0, {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "abs",
                    epsilon: 100,
                    nanPolicy: "canonical-equal",
                    reason: "wide finite envelope",
                  },
                },
              });
              assert.isFalse(nanVsZero.accepted);
              return;
            }
            if (edge === 2) {
              const posInfEq = pair(
                Number.POSITIVE_INFINITY,
                Number.POSITIVE_INFINITY
              );
              assert.isTrue(posInfEq.accepted);

              const signInf = pair(
                Number.POSITIVE_INFINITY,
                Number.NEGATIVE_INFINITY,
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: {
                      mode: "abs",
                      epsilon: 1e10,
                      reason: "large finite envelope",
                    },
                  },
                }
              );
              assert.isFalse(signInf.accepted);

              const infForbid = pair(
                Number.POSITIVE_INFINITY,
                Number.POSITIVE_INFINITY,
                { mode: "exact", infinityPolicy: "forbid" }
              );
              assert.isFalse(infForbid.accepted);

              const infVsFinite = pair(Number.POSITIVE_INFINITY, 1e308, {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "ulp",
                    maxUlps: 10,
                    reason: "finite rounding envelope",
                  },
                },
              });
              assert.isFalse(infVsFinite.accepted);
              return;
            }
            if (edge === 3) {
              const f32Overflow = pair(1e100, 2e100, {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "ulp",
                    maxUlps: 1,
                    precision: "f32",
                    reason: "wgsl f32 parity",
                  },
                },
              });
              assertValidVerdict(f32Overflow);
              assert.isFalse(f32Overflow.accepted);
              return;
            }
            if (edge === 4) {
              const eps = 10 ** -epsPow;
              const triad = (topology: C.CrossTargetComparisonTopology) =>
                C.evaluateCrossTargetOracle({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/anti-widening",
                  seed: 42,
                  caseId: "case/anti-widening",
                  declaredTargets: [...C.STANDARD_SEAM_TARGETS],
                  referenceTarget: "native-rust",
                  topology,
                  tolerance: {
                    mode: "exact",
                    fieldPolicies: {
                      v: {
                        mode: "abs",
                        epsilon: eps,
                        reason: "wgsl fma difference",
                      },
                    },
                  },
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [{ tick: 0, state: { v: 1 }, events: [] }],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [
                        { tick: 0, state: { v: 1 + eps * 0.8 }, events: [] },
                      ],
                    },
                    {
                      target: "wgsl",
                      status: "ok",
                      steps: [
                        { tick: 0, state: { v: 1 - eps * 0.8 }, events: [] },
                      ],
                    },
                  ],
                });
              const allPairsV = triad("all-pairs");
              assertValidVerdict(allPairsV);
              assert.isFalse(allPairsV.accepted);
              assert.strictEqual(allPairsV.firstMismatch?.leftTarget, "wasm");
              assert.strictEqual(allPairsV.firstMismatch?.rightTarget, "wgsl");
              assert.strictEqual(allPairsV.firstMismatch?.target, "wgsl");
              assert.strictEqual(allPairsV.firstMismatch?.seed, 42);
              assert.strictEqual(
                allPairsV.firstMismatch?.caseId,
                "case/anti-widening"
              );
              assert.strictEqual(allPairsV.firstMismatch?.field, "v");
              const refOnlyV = triad("reference");
              assertValidVerdict(refOnlyV);
              assert.isTrue(refOnlyV.accepted);
              return;
            }
            if (edge === 5) {
              const badTols: ReadonlyArray<unknown> = [
                { mode: "abs", epsilon: 0.01, reason: "global forbidden" },
                { mode: "ulp", maxUlps: 1, reason: "global forbidden" },
                {
                  mode: "exact",
                  fieldPolicies: {
                    "*": { mode: "ulp", maxUlps: 1, reason: "wildcard" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    "pos.*": { mode: "abs", epsilon: 0.1, reason: "glob" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    "v?": { mode: "ulp", maxUlps: 1, reason: "wildcard q" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    " v ": { mode: "ulp", maxUlps: 1, reason: "padded" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: 1 },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: 1, reason: "   " },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: 0.01 },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: 0.01, reason: "" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: Number.NaN, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: -0.01, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: {
                      mode: "abs",
                      epsilon: Number.POSITIVE_INFINITY,
                      reason: "bad",
                    },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: -1, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: 1.5, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: Number.NaN, reason: "bad" },
                  },
                },
              ];
              for (const tol of badTols) {
                const v = C.evaluateCrossTargetOracle({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/bad-tol",
                  declaredTargets: ["native-rust", "wasm"],
                  tolerance: tol,
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [{ tick: 0, state: { v: 1 }, events: [] }],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [{ tick: 0, state: { v: 1 }, events: [] }],
                    },
                  ],
                });
                assertValidVerdict(v);
                assert.isFalse(v.accepted);
                assert.include(codesOf(v), "invalid-input");
              }
              return;
            }
            if (edge === 6) {
              const leftState = { toString: 1 };
              const rightState = { toString: 2 };
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "ieee754/proto-key",
                declaredTargets: ["native-rust", "wasm"],
                tolerance: { mode: "exact", fieldPolicies: {} },
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    steps: [{ tick: 0, state: leftState, events: [] }],
                  },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: [{ tick: 0, state: rightState, events: [] }],
                  },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "trace-divergence");
              return;
            }
            if (edge === 7) {
              const v = pair(new Date(1000), new Date(2000));
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              return;
            }
            if (edge === 8) {
              const cycA: Record<string, unknown> = {};
              cycA["self"] = cycA;
              const cycB: Record<string, unknown> = {};
              cycB["self"] = cycB;
              const v = pair(cycA, cycB);
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              return;
            }
            const jsonNegZero = C.encodeTraceJson({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "ieee754/json-neg-zero",
              declaredTargets: ["native-rust", "wasm"],
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: [{ tick: 0, state: { v: -0 }, events: [] }],
                },
                {
                  target: "wasm",
                  status: "ok",
                  steps: [{ tick: 0, state: { v: 0 }, events: [] }],
                },
              ],
            });
            const vJson = C.evaluateCrossTargetOracleJson(jsonNegZero);
            assertValidVerdict(vJson);
            assert.isFalse(vJson.accepted);
          }),
      })
  );

  it.effect(
    "catches -limit cross-target drift and multi-entity divergence and enforces boundary coverage checks",
    () =>
      checkTapeRuns({
        seed: 0x2842_0004,
        runs: 50,
        concurrency: 4,
        gen: (t) => {
          const limit = t.int(3, 8);
          const entityCount = t.int(2, 5);
          const bugEntity = t.int(0, entityCount - 1);
          const steps = limit * 3 + 4;
          return { limit, entityCount, bugEntity, steps };
        },
        prop: ({ limit, entityCount, bugEntity, steps }) =>
          Effect.sync(() => {
            const healthy = simulateBouncing({
              steps,
              entityCount,
              limit,
            });
            const checks: ReadonlyArray<C.CrossTargetBoundaryCheck> = [
              {
                _tag: "endpoint-coverage",
                name: "x-endpoints",
                fieldPath: "state.entities[*].x",
                limit,
              },
              {
                _tag: "min-entities",
                name: "multi-entity",
                fieldPath: "state.entities",
                minCount: entityCount,
              },
            ];
            const passV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/bounce",
              declaredTargets: [...C.STANDARD_SEAM_TARGETS],
              boundaryChecks: checks,
              traces: [
                { target: "native-rust", status: "ok", steps: healthy },
                { target: "wasm", status: "ok", steps: healthy },
                { target: "wgsl", status: "ok", steps: healthy },
              ],
            });
            assertValidVerdict(passV);
            assert.isTrue(passV.accepted);

            const buggyWgsl = simulateBouncing({
              steps,
              entityCount,
              limit,
              negLimitBugEntity: bugEntity,
            });
            const failV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/bounce-neg-limit-drift",
              declaredTargets: [...C.STANDARD_SEAM_TARGETS],
              boundaryChecks: checks,
              traces: [
                { target: "native-rust", status: "ok", steps: healthy },
                { target: "wasm", status: "ok", steps: healthy },
                { target: "wgsl", status: "ok", steps: buggyWgsl },
              ],
            });
            assertValidVerdict(failV);
            assert.isFalse(failV.accepted);
            assert.include(codesOf(failV), "trace-divergence");
            assert.isNotNull(failV.firstMismatch);
            assert.strictEqual(
              failV.firstMismatch.fieldPath,
              `state.entities[${String(bugEntity)}].x`
            );

            const missingNegLimitSteps: ReadonlyArray<C.CrossTargetStep> = [
              {
                tick: 0,
                state: {
                  entities: Arr.makeBy(entityCount, (i) => ({
                    id: i,
                    x: limit,
                  })),
                },
                events: [],
              },
            ];
            const missingNegV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/missing-neg-limit",
              declaredTargets: ["native-rust", "wasm"],
              boundaryChecks: checks,
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: missingNegLimitSteps,
                },
                { target: "wasm", status: "ok", steps: missingNegLimitSteps },
              ],
            });
            assertValidVerdict(missingNegV);
            assert.isFalse(missingNegV.accepted);
            assert.include(codesOf(missingNegV), "boundary-check-failed");

            const singleEntitySteps: ReadonlyArray<C.CrossTargetStep> = [
              {
                tick: 0,
                state: { entities: [{ id: 0, x: -limit }] },
                events: [],
              },
              {
                tick: 1,
                state: { entities: [{ id: 0, x: limit }] },
                events: [],
              },
            ];
            const singleEntityV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/single-entity",
              declaredTargets: ["native-rust", "wasm"],
              boundaryChecks: checks,
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: singleEntitySteps,
                },
                { target: "wasm", status: "ok", steps: singleEntitySteps },
              ],
            });
            assertValidVerdict(singleEntityV);
            assert.isFalse(singleEntityV.accepted);
            assert.include(codesOf(singleEntityV), "boundary-check-failed");

            const badPathV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/malformed-path",
              declaredTargets: ["native-rust", "wasm"],
              boundaryChecks: [
                {
                  _tag: "endpoint-coverage",
                  name: "broken-path",
                  fieldPath: "state.entities[*.x",
                  limit,
                },
              ],
              traces: [
                { target: "native-rust", status: "ok", steps: healthy },
                { target: "wasm", status: "ok", steps: healthy },
              ],
            });
            assertValidVerdict(badPathV);
            assert.isFalse(badPathV.accepted);
            assert.include(codesOf(badPathV), "invalid-boundary-check");

            const protoJson =
              '{"schemaVersion":"cross-target-oracle/1","seamId":"proto","__proto__":{"p":1},"declaredTargets":["native-rust","wasm"],"traces":[]}';
            const protoV = C.evaluateCrossTargetOracleJson(protoJson);
            assertValidVerdict(protoV);
            assert.isFalse(protoV.accepted);
            assert.include(codesOf(protoV), "invalid-input");
          }),
      })
  );

  it.effect(
    "preserves IEEE-754 f64/f32 bit patterns across JSON, ignores display in equality/hashing, rejects malformed hex, and emits actionable witnesses",
    () =>
      checkTapeRuns({
        seed: 0x2842_0005,
        runs: 60,
        concurrency: 4,
        gen: (t, run) => ({
          mode: run % 6,
          rawInt: t.int(-1000, 1000),
          seedVal: t.int(1, 999_999),
        }),
        prop: ({ mode, rawInt, seedVal }) =>
          Effect.sync(() => {
            const f64Val = C.encodeIeee754F64(
              rawInt / 8,
              `approx-${String(rawInt)}`
            );
            const f64SameNoDisplay: C.Ieee754BitsF64 = {
              kind: "f64",
              bits: f64Val.bits,
            };
            const f64DiffDisplay: C.Ieee754BitsF64 = {
              kind: "f64",
              bits: f64Val.bits,
              display: "totally-different-human-label",
            };
            assert.strictEqual(
              C.encodeSeamValue(f64Val),
              C.encodeSeamValue(f64SameNoDisplay)
            );
            assert.strictEqual(
              C.encodeSeamValue(f64Val),
              C.encodeSeamValue(f64DiffDisplay)
            );

            const f32Val = C.encodeIeee754F32(rawInt / 4, "f32-label");
            assert.strictEqual(f32Val.bits.length, 8);
            assert.strictEqual(f64Val.bits.length, 16);
            assert.isTrue(Result.isSuccess(C.decodeIeee754Bits(f64Val)));
            assert.isTrue(Result.isSuccess(C.decodeIeee754Bits(f32Val)));

            if (mode === 0) {
              const jsonInput = JSON.stringify({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "ieee754/bits-display-ignored",
                seed: seedVal,
                caseId: `case/${String(seedVal)}`,
                declaredTargets: ["native-rust", "wasm"],
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    steps: [{ tick: 0, state: { pos: f64Val }, events: [] }],
                  },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: [
                      { tick: 0, state: { pos: f64DiffDisplay }, events: [] },
                    ],
                  },
                ],
              });
              const v = C.evaluateCrossTargetOracleJson(jsonInput);
              assertValidVerdict(v);
              assert.isTrue(v.accepted);
              return;
            }
            if (mode === 1) {
              const negZero: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "8000000000000000",
                display: "-0.0",
              };
              const posZero: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "0000000000000000",
                display: "+0.0",
              };
              assert.strictEqual(C.classifyIeee754Bits(negZero), "neg-zero");
              assert.strictEqual(C.classifyIeee754Bits(posZero), "pos-zero");
              assert.strictEqual(
                C.ieee754BitsUlpDistance(negZero, posZero),
                1n
              );

              const v = C.evaluateCrossTargetOracleJson(
                JSON.stringify({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/bits-signed-zero",
                  seed: seedVal,
                  caseId: `case/sz/${String(seedVal)}`,
                  declaredTargets: ["native-rust", "wasm"],
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [
                        {
                          tick: 3,
                          state: { entities: [{ id: 0, vel: negZero }] },
                          events: [],
                        },
                      ],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [
                        {
                          tick: 3,
                          state: { entities: [{ id: 0, vel: posZero }] },
                          events: [],
                        },
                      ],
                    },
                  ],
                })
              );
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.isNotNull(v.firstMismatch);
              assert.strictEqual(v.firstMismatch.target, "wasm");
              assert.strictEqual(v.firstMismatch.tick, 3);
              assert.strictEqual(v.firstMismatch.entity, "entities[0]");
              assert.strictEqual(v.firstMismatch.field, "vel");
              assert.strictEqual(v.firstMismatch.seed, seedVal);
              assert.strictEqual(
                v.firstMismatch.caseId,
                `case/sz/${String(seedVal)}`
              );
              assert.strictEqual(
                v.firstMismatch.distance?.signedZeroDiff,
                true
              );
              return;
            }
            if (mode === 2) {
              const qNanA: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "7ff8000000000000",
                display: "NaN",
              };
              const qNanB: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "7ff8000000000001",
                display: "NaN",
              };
              assert.strictEqual(C.classifyIeee754Bits(qNanA), "nan");

              const defaultForbid = C.compareIeee754Bits({
                left: qNanA,
                right: qNanA,
              });
              assert.isFalse(defaultForbid.equal);

              const unreasonedBitIdentical = C.compareIeee754Bits({
                left: qNanA,
                right: qNanA,
                policy: { mode: "exact", nanPolicy: "bit-identical" },
              });
              assert.isFalse(unreasonedBitIdentical.equal);

              const unreasonedSignedZeroBits = C.compareIeee754Bits({
                left: { kind: "f64", bits: "8000000000000000" },
                right: { kind: "f64", bits: "0000000000000000" },
                policy: { mode: "exact", signedZeroPolicy: "equivalent" },
              });
              assert.isFalse(unreasonedSignedZeroBits.equal);

              const bitIdenticalSame = C.compareIeee754Bits({
                left: qNanA,
                right: qNanA,
                policy: {
                  mode: "exact",
                  nanPolicy: "bit-identical",
                  reason: "documented NaN payload parity",
                },
              });
              assert.isTrue(bitIdenticalSame.equal);

              const bitIdenticalDiffPayload = C.compareIeee754Bits({
                left: qNanA,
                right: qNanB,
                policy: {
                  mode: "exact",
                  nanPolicy: "bit-identical",
                  reason: "documented NaN payload parity",
                },
              });
              assert.isFalse(bitIdenticalDiffPayload.equal);
              return;
            }
            if (mode === 3) {
              const posInf: C.Ieee754BitsF32 = {
                kind: "f32",
                bits: "7f800000",
                display: "+Infinity",
              };
              const negInf: C.Ieee754BitsF32 = {
                kind: "f32",
                bits: "ff800000",
                display: "-Infinity",
              };
              assert.strictEqual(C.classifyIeee754Bits(posInf), "pos-inf");
              assert.strictEqual(C.classifyIeee754Bits(negInf), "neg-inf");
              assert.isTrue(
                C.compareIeee754Bits({ left: posInf, right: posInf }).equal
              );
              assert.isFalse(
                C.compareIeee754Bits({ left: posInf, right: negInf }).equal
              );
              return;
            }
            if (mode === 4) {
              const malformedCases: ReadonlyArray<unknown> = [
                { kind: "f64", bits: "3ff00000" },
                { kind: "f32", bits: "3ff0000000000000" },
                { kind: "f64", bits: "3FF0000000000000" },
                { kind: "f32", bits: "zzzzzzzz" },
                { kind: "f64", bits: "3ff0000000000000", extra: 1 },
                { kind: "f32", bits: "3f800000", display: "bad\0nul" },
              ];
              for (const bad of malformedCases) {
                assert.isTrue(Result.isFailure(C.decodeIeee754Bits(bad)));
                const v = C.evaluateCrossTargetOracle({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/malformed",
                  seed: seedVal,
                  caseId: "case/malformed",
                  declaredTargets: ["native-rust", "wasm"],
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [{ tick: 0, state: { x: bad }, events: [] }],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [{ tick: 0, state: { x: bad }, events: [] }],
                    },
                  ],
                });
                assertValidVerdict(v);
                assert.isFalse(v.accepted);
              }
              return;
            }
            const f32One: C.Ieee754BitsF32 = {
              kind: "f32",
              bits: "3f800000",
              display: "1.0",
            };
            const f32OnePlus2Ulp: C.Ieee754BitsF32 = {
              kind: "f32",
              bits: "3f800002",
              display: "1.0+2ulp",
            };
            assert.strictEqual(
              C.ieee754BitsUlpDistance(f32One, f32OnePlus2Ulp),
              2n
            );
            const strictFail = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "ieee754/f32-ulp",
              seed: seedVal,
              caseId: "case/f32-ulp",
              declaredTargets: ["native-rust", "wgsl"],
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: [{ tick: 0, state: { x: f32One }, events: [] }],
                },
                {
                  target: "wgsl",
                  status: "ok",
                  steps: [
                    { tick: 0, state: { x: f32OnePlus2Ulp }, events: [] },
                  ],
                },
              ],
            });
            assertValidVerdict(strictFail);
            assert.isFalse(strictFail.accepted);
            assert.strictEqual(
              strictFail.firstMismatch?.distance?.ulpDelta,
              "2"
            );

            const tolPass = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "ieee754/f32-ulp",
              seed: seedVal,
              caseId: "case/f32-ulp",
              declaredTargets: ["native-rust", "wgsl"],
              tolerance: {
                mode: "exact",
                fieldPolicies: {
                  x: {
                    mode: "ulp",
                    maxUlps: 2,
                    precision: "f32",
                    reason: "wgsl f32 trig drift",
                  },
                },
              },
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: [{ tick: 0, state: { x: f32One }, events: [] }],
                },
                {
                  target: "wgsl",
                  status: "ok",
                  steps: [
                    { tick: 0, state: { x: f32OnePlus2Ulp }, events: [] },
                  ],
                },
              ],
            });
            assertValidVerdict(tolPass);
            assert.isTrue(tolPass.accepted);
          }),
      })
  );
});
