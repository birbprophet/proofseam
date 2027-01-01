import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";

import { assertValidVerdict, codesOf } from "./fixtures.fake.ts";

export const runFailedLoadDeclarative = (input: {
  readonly mode: number;
  readonly seedVal: number;
  readonly caseId: string;
}): void => {
  const { mode, seedVal, caseId } = input;
  if (mode === 5) {
    const refObs0: C.SeekObservation = {
      tick: 0,
      state: { x: C.encodeIeee754F64(0, "0.0") },
      events: [],
    };
    const refObs1: C.SeekObservation = {
      tick: 1,
      state: { x: C.encodeIeee754F64(1, "1.0") },
      events: [],
    };
    const validRej: C.SeekLoadRejection = {
      _tag: "load-rejected",
      faultId: "bad-shader",
      reason: "corrupt shader bytecode",
    };
    const vNotRejected = C.evaluateSeekEquivalence({
      schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
      seamId: "timeline/declarative-failed-load",
      target: "wgsl",
      seed: seedVal,
      caseId,
      referenceTrace: [refObs0, refObs1],
      schedule: [
        {
          kind: "failed-load",
          targetTick: 0,
          stepsAfterSeek: 0,
          faultId: "bad-shader",
        },
        { targetTick: 0, stepsAfterSeek: 1 },
      ],
      seekRuns: [
        {
          scheduleIndex: 0,
          targetTick: 0,
          faultRejected: false,
          faultRejection: validRej,
          observations: [refObs0],
        },
        {
          scheduleIndex: 1,
          targetTick: 0,
          observations: [refObs0, refObs1],
        },
      ],
    });
    assertValidVerdict(vNotRejected);
    assert.isFalse(vNotRejected.accepted);
    assert.include(codesOf(vNotRejected), "failed-load-not-rejected");

    const vMissingAttribution = C.evaluateSeekEquivalence({
      schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
      seamId: "timeline/declarative-missing-attribution",
      target: "wgsl",
      seed: seedVal,
      caseId,
      referenceTrace: [refObs0, refObs1],
      schedule: [
        {
          kind: "failed-load",
          targetTick: 0,
          stepsAfterSeek: 0,
          faultId: "bad-shader",
        },
        { targetTick: 0, stepsAfterSeek: 1 },
      ],
      seekRuns: [
        {
          scheduleIndex: 0,
          targetTick: 0,
          faultRejected: true,
          observations: [refObs0],
        },
        {
          scheduleIndex: 1,
          targetTick: 0,
          observations: [refObs0, refObs1],
        },
      ],
    });
    assertValidVerdict(vMissingAttribution);
    assert.isFalse(vMissingAttribution.accepted);
    assert.include(codesOf(vMissingAttribution), "failed-load-not-rejected");

    const vClean = C.evaluateSeekEquivalenceJson(
      JSON.stringify({
        schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
        seamId: "timeline/declarative-failed-load",
        target: "wgsl",
        seed: seedVal,
        caseId,
        referenceTrace: [refObs0, refObs1],
        schedule: [
          {
            kind: "failed-load",
            targetTick: 0,
            stepsAfterSeek: 0,
            faultId: "bad-shader",
          },
          { targetTick: 0, stepsAfterSeek: 1 },
        ],
        seekRuns: [
          {
            scheduleIndex: 0,
            targetTick: 0,
            faultRejected: true,
            faultRejection: validRej,
            observations: [
              {
                tick: 0,
                state: {
                  x: C.encodeIeee754F64(0, "ignored-display"),
                },
                events: [],
              },
            ],
          },
          {
            scheduleIndex: 1,
            targetTick: 0,
            observations: [
              {
                tick: 0,
                state: {
                  x: C.encodeIeee754F64(0, "ignored-display"),
                },
                events: [],
              },
              {
                tick: 1,
                state: {
                  x: C.encodeIeee754F64(1, "ignored-display"),
                },
                events: [],
              },
            ],
          },
        ],
      })
    );
    assertValidVerdict(vClean);
    assert.isTrue(vClean.accepted);
    assert.strictEqual(vClean.directions.failedLoad, 1);
    return;
  }

  const vPostContam = C.evaluateSeekEquivalence({
    schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
    seamId: "timeline/declarative-post-fault-contam",
    target: "wgsl",
    seed: seedVal,
    caseId,
    tolerance: {
      mode: "exact",
      fieldPolicies: {
        x: {
          mode: "abs",
          epsilon: 10,
          signedZeroPolicy: "equivalent",
          reason: "must be ignored post-failed-load",
        },
      },
    },
    referenceTrace: [
      { tick: 0, state: { x: C.encodeIeee754F64(0) }, events: [] },
      { tick: 1, state: { x: C.encodeIeee754F64(1) }, events: [] },
    ],
    schedule: [
      {
        kind: "failed-load",
        targetTick: 0,
        stepsAfterSeek: 0,
        faultId: "bad-scene",
      },
      { targetTick: 0, stepsAfterSeek: 1 },
    ],
    seekRuns: [
      {
        scheduleIndex: 0,
        targetTick: 0,
        faultRejected: true,
        faultRejection: {
          _tag: "load-rejected",
          faultId: "bad-scene",
          reason: "invalid scene",
        },
        observations: [
          {
            tick: 0,
            state: { x: C.encodeIeee754F64(0) },
            events: [],
          },
        ],
      },
      {
        scheduleIndex: 1,
        targetTick: 0,
        observations: [
          {
            tick: 0,
            state: { x: C.encodeIeee754F64(0) },
            events: [],
          },
          {
            tick: 1,
            state: { x: C.encodeIeee754F64(1.0001) },
            events: [],
          },
        ],
      },
    ],
  });
  assertValidVerdict(vPostContam);
  assert.isFalse(vPostContam.accepted);
  assert.include(codesOf(vPostContam), "post-failed-load-contamination");
  assert.strictEqual(vPostContam.failureWitness?.target, "wgsl");
  assert.strictEqual(vPostContam.failureWitness?.tick, 1);
  assert.strictEqual(vPostContam.failureWitness?.field, "x");
  assert.strictEqual(vPostContam.failureWitness?.seed, seedVal);
  assert.strictEqual(vPostContam.failureWitness?.caseId, caseId);
};
