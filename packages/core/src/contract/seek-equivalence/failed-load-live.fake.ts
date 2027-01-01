import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Result from "effect/Result";

import {
  assertValidVerdict,
  codesOf,
  makeFaultableEngine,
} from "./fixtures.fake.ts";

export const runFailedLoadLive = (input: {
  readonly mode: number;
  readonly triggerTick: number;
  readonly seedVal: number;
  readonly caseId: string;
  readonly schedule: ReadonlyArray<C.SeekScheduleStep>;
}): void => {
  const { mode, triggerTick, seedVal, caseId, schedule } = input;
  if (mode === 0) {
    const v = C.verifySeekEquivalence({
      seamId: "timeline/failed-load-clean",
      target: "wasm",
      seed: seedVal,
      caseId,
      createEngine: () => makeFaultableEngine({ triggerTick }),
      schedule,
    });
    assertValidVerdict(v);
    assert.isTrue(v.accepted);
    assert.strictEqual(v.directions.failedLoad, 1);
    return;
  }

  if (mode === 1) {
    const v = C.verifySeekEquivalence({
      seamId: "timeline/failed-load-state-leak",
      target: "wasm",
      seed: seedVal,
      caseId,
      createEngine: () =>
        makeFaultableEngine({ triggerTick, leakStateAfterFault: true }),
      schedule,
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "post-failed-load-contamination");
    assert.isNotNull(v.failureWitness);
    assert.strictEqual(v.failureWitness.phase, "post-failed-load");
    assert.strictEqual(v.failureWitness.target, "wasm");
    assert.strictEqual(v.failureWitness.seed, seedVal);
    assert.strictEqual(v.failureWitness.caseId, caseId);
    assert.strictEqual(v.failureWitness.field, "pos");
    assert.isNotEmpty(v.failureWitness.expected);
    assert.isNotEmpty(v.failureWitness.actual);
    return;
  }

  if (mode === 2) {
    const v = C.verifySeekEquivalence({
      seamId: "timeline/failed-load-event-leak",
      target: "native-rust",
      seed: seedVal,
      caseId,
      createEngine: () =>
        makeFaultableEngine({ triggerTick, leakEventAfterFault: true }),
      schedule,
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "post-failed-load-contamination");
    assert.strictEqual(v.failureWitness?.phase, "post-failed-load");
    assert.strictEqual(v.failureWitness?.target, "native-rust");
    assert.strictEqual(v.failureWitness?.seed, seedVal);
    assert.strictEqual(v.failureWitness?.caseId, caseId);
    return;
  }

  if (mode === 3) {
    const v = C.verifySeekEquivalence({
      seamId: "timeline/failed-load-swallowed",
      target: "wasm",
      seed: seedVal,
      caseId,
      createEngine: () =>
        makeFaultableEngine({ triggerTick, swallowFault: true }),
      schedule,
    });
    assertValidVerdict(v);
    assert.isFalse(v.accepted);
    assert.include(codesOf(v), "failed-load-not-rejected");
    assert.strictEqual(v.failureWitness?.phase, "failed-load");
    assert.strictEqual(v.failureWitness?.actual, '["accepted"]');
    assert.strictEqual(v.failureWitness?.target, "wasm");
    assert.strictEqual(v.failureWitness?.seed, seedVal);
    assert.strictEqual(v.failureWitness?.caseId, caseId);

    const vThrown = C.verifySeekEquivalence({
      seamId: "timeline/failed-load-arbitrary-throw",
      target: "wasm",
      seed: seedVal,
      caseId,
      createEngine: () =>
        makeFaultableEngine({ triggerTick, throwArbitraryFault: true }),
      schedule,
    });
    assertValidVerdict(vThrown);
    assert.isFalse(vThrown.accepted);
    assert.include(codesOf(vThrown), "runtime-error");
    assert.strictEqual(vThrown.failureWitness?.phase, "failed-load");

    const vUntyped = C.verifySeekEquivalence({
      seamId: "timeline/failed-load-untyped",
      target: "wasm",
      seed: seedVal,
      caseId,
      createEngine: () =>
        makeFaultableEngine({ triggerTick, untypedFaultRejection: true }),
      schedule,
    });
    assertValidVerdict(vUntyped);
    assert.isFalse(vUntyped.accepted);
    assert.include(codesOf(vUntyped), "failed-load-not-rejected");

    const vWrongId = C.verifySeekEquivalence({
      seamId: "timeline/failed-load-wrong-id",
      target: "wasm",
      seed: seedVal,
      caseId,
      createEngine: () =>
        makeFaultableEngine({ triggerTick, wrongFaultId: true }),
      schedule,
    });
    assertValidVerdict(vWrongId);
    assert.isFalse(vWrongId.accepted);
    assert.include(codesOf(vWrongId), "failed-load-not-rejected");
    return;
  }

  const v = C.verifySeekEquivalence({
    seamId: "timeline/failed-load-no-handler",
    target: "wasm",
    seed: seedVal,
    caseId,
    createEngine: () => makeFaultableEngine({ triggerTick, omitHandler: true }),
    schedule,
  });
  assertValidVerdict(v);
  assert.isFalse(v.accepted);
  assert.include(codesOf(v), "failed-load-not-rejected");
  assert.strictEqual(v.failureWitness?.phase, "failed-load");
  assert.strictEqual(v.failureWitness?.actual, '["missing-handler"]');

  const generousTol: C.SeamFloatPolicy = {
    mode: "exact",
    fieldPolicies: {
      pos: {
        mode: "abs",
        epsilon: 0.1,
        reason: "normal seek rounding tolerance",
      },
    },
  };
  const vTinyStateLeak = C.verifySeekEquivalence({
    seamId: "timeline/failed-load-zero-tol-state",
    target: "wasm",
    seed: seedVal,
    caseId,
    tolerance: generousTol,
    createEngine: () =>
      makeFaultableEngine({ triggerTick, leakTinyStateBias: 1e-4 }),
    schedule: [
      {
        kind: "failed-load",
        targetTick: 0,
        stepsAfterSeek: 0,
        faultId: "corrupt-scene-v1",
      },
    ],
  });
  assertValidVerdict(vTinyStateLeak);
  assert.isFalse(vTinyStateLeak.accepted);
  assert.include(codesOf(vTinyStateLeak), "post-failed-load-contamination");
  assert.strictEqual(vTinyStateLeak.failureWitness?.phase, "post-failed-load");

  const vTinyStepLeak = C.verifySeekEquivalence({
    seamId: "timeline/failed-load-zero-tol-step",
    target: "wasm",
    seed: seedVal,
    caseId,
    tolerance: generousTol,
    createEngine: () => {
      let leaked = false;
      let curTick = 0;
      return {
        observe: () => ({
          tick: curTick,
          state: { pos: C.encodeIeee754F64(curTick * 2) },
          events: [],
        }),
        step: () => {
          curTick += 1;
          return {
            tick: curTick,
            state: {
              pos: C.encodeIeee754F64(curTick * 2 + (leaked ? 1e-4 : 0)),
            },
            events: [],
          };
        },
        seek: (t: number) => {
          curTick = t;
          return {
            tick: curTick,
            state: { pos: C.encodeIeee754F64(curTick * 2) },
            events: [],
          };
        },
        attemptFailedLoad: (faultId: string) => {
          leaked = true;
          return Result.fail({
            _tag: "load-rejected",
            faultId,
            reason: "bad snapshot",
          });
        },
      };
    },
    schedule: [
      {
        kind: "failed-load",
        targetTick: 0,
        stepsAfterSeek: 2,
        faultId: "corrupt-scene-v1",
      },
    ],
  });
  assertValidVerdict(vTinyStepLeak);
  assert.isFalse(vTinyStepLeak.accepted);
  assert.include(codesOf(vTinyStepLeak), "post-failed-load-contamination");

  const vTinyEventLeak = C.verifySeekEquivalence({
    seamId: "timeline/failed-load-zero-tol-event",
    target: "wasm",
    seed: seedVal,
    caseId,
    tolerance: generousTol,
    createEngine: () =>
      makeFaultableEngine({ triggerTick, leakTinyEventBias: 1e-4 }),
    schedule: [
      {
        kind: "failed-load",
        targetTick: 0,
        stepsAfterSeek: 0,
        faultId: "corrupt-scene-v1",
      },
      { targetTick: triggerTick, stepsAfterSeek: 1 },
    ],
  });
  assertValidVerdict(vTinyEventLeak);
  assert.isFalse(vTinyEventLeak.accepted);
  assert.include(codesOf(vTinyEventLeak), "post-failed-load-contamination");
};
