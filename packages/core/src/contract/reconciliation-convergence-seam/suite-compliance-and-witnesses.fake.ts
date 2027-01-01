import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  BAD,
  codesOf,
  COLD,
  COMPLIANT,
  DRIFT,
  FLIP,
  FOUR,
  HOUR,
  LABELLED,
  LOST,
  passes,
  reconcileSharedOps,
  SMALL,
  WEEK,
} from "./shared.fake.ts";
import { reconcileWitnessOps } from "./witness.fake.ts";
import { reconcileWorkerOps } from "./worker.fake.ts";

const { run } = reconcileSharedOps;
const { witnessCase } = reconcileWitnessOps;
const { worker } = reconcileWorkerOps;

export const registerComplianceAndWitnessTests = () => {
  it.effect(
    "accepts every level-triggered reconciler with faults and returning flips exercised",
    () =>
      Effect.map(
        exhaustive({
          axes: { kind: COMPLIANT, scenario: [SMALL, LABELLED] },
          prop: ({ kind, scenario }) =>
            Effect.map(run(worker(kind, scenario), scenario), (v) => {
              assert.deepStrictEqual(v.violations, [], kind);
              assert.isTrue(v.accepted);
              assert.strictEqual(v.probes, 3);
              assert.isAbove(v.faultsInjected, 0);
              assert.isAbove(v.flipsReturned, 0);
            }),
        }),
        passes
      ),
    90_000
  );

  it.effect(
    "refutes a blind interval at any age and accepts only an empty one",
    () =>
      Effect.map(
        exhaustive({
          axes: { from: [0, 1, 2, 3], width: [1, 2, 0] },
          prop: ({ from, width }) => {
            const scenario = FOUR;
            const isBlind = (age: number) => age >= from && age < from + width;
            return Effect.map(
              run(worker("diffs", scenario, isBlind), scenario),
              (v) => {
                assert.strictEqual(v.accepted, width === 0);
                assert.strictEqual(codesOf(v).includes(DRIFT), width > 0);
                assert.strictEqual(v.probes, 4);
              }
            );
          },
        }),
        passes
      ),
    90_000
  );

  it.effect(
    "refutes every scan shorter than the full week at every probed age",
    () => {
      const last = WEEK.horizonMs - 1;
      const probed = [...Arr.makeBy(7, (day) => day * 24 * HOUR), last];
      return Effect.map(
        exhaustive({
          axes: {
            scanMs: [
              last,
              167 * HOUR,
              84 * HOUR,
              24 * HOUR,
              6 * HOUR,
              WEEK.horizonMs,
            ],
          },
          prop: ({ scanMs }) => {
            const ages = new Set<number>();
            const seam = worker("diffs", WEEK, (age) => {
              ages.add(age);
              return age >= scanMs;
            });
            return Effect.map(run(seam, WEEK), (v) => {
              const isFull = scanMs === WEEK.horizonMs;
              assert.deepStrictEqual(
                codesOf(v),
                isFull ? [] : [DRIFT, LOST, FLIP]
              );
              assert.strictEqual(v.probes, probed.length);
              assert.deepStrictEqual(
                ages,
                new Set(
                  Arr.flatMap(probed, (age) => {
                    const peer = Math.max(age, last - age);
                    return [0, age, peer - age, peer];
                  })
                )
              );
            });
          },
        }),
        passes
      );
    },
    90_000
  );

  witnessCase(1, ["throws", SMALL, [BAD]]);

  witnessCase(3, ["malformedWrite", SMALL, [BAD]]);

  witnessCase(5, ["malformedCache", SMALL, [BAD]]);

  witnessCase(10, ["trustsPending", SMALL, [COLD, LOST]]);

  witnessCase(12, ["zombie", SMALL, [DRIFT]]);

  witnessCase(15, ["window", SMALL, [DRIFT, LOST, FLIP]]);

  witnessCase(16, ["almostHorizon", SMALL, [DRIFT, LOST, FLIP]]);

  witnessCase(17, ["hole", SMALL, [DRIFT, LOST, FLIP]]);

  witnessCase(18, ["windowCached", SMALL, [DRIFT, LOST, FLIP]]);

  witnessCase(19, ["staleCache", SMALL, [COLD, DRIFT, FLIP]]);

  witnessCase(20, ["cursor", SMALL, [COLD, DRIFT, FLIP]]);

  witnessCase(21, ["diffsCache", SMALL, [COLD, DRIFT, LOST, FLIP]]);

  witnessCase(22, ["savesFirst", SMALL, [COLD, DRIFT, LOST, FLIP]]);

  witnessCase(23, ["ignoresLostAck", SMALL, [COLD, DRIFT, LOST, FLIP]]);

  witnessCase(24, ["cacheLatch", SMALL, [COLD, DRIFT, FLIP]]);

  witnessCase(25, ["externalLatch", LABELLED, [DRIFT, FLIP]]);

  witnessCase(26, ["handledOnce", SMALL, [COLD, FLIP]]);
};
