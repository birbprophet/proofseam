import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  BAD_SCHEDULE_CASES,
  MALFORMED_RAWS,
} from "./fail-closed-fixtures.fake.ts";
import {
  assertValidVerdict,
  BASE_SETTLEMENT,
  codesOf,
  SOUND_INPUT,
} from "./fixtures.fake.ts";

it.effect(
  "fails closed on vacuous, duplicate, limit-exhausted, malformed, and invalid-schedule inputs",
  () =>
    Effect.gen(function* () {
      const vacuous = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        pricing: {
          workerSuccessCost: "0",
          workerRevertCost: "0",
          identitySuccessCharge: "0",
          identityRevertCharge: "0",
          reservationAmount: "0",
        },
      });
      assertValidVerdict(vacuous);
      assert.isFalse(vacuous.accepted);
      assert.include(codesOf(vacuous), "vacuous-pricing");

      const stateLimit = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        caps: {
          maxDailyCostPerIdentity: "1000",
          globalDailyBudget: "2000",
          maxGlobalDailyDrain: "2000",
        },
        limits: {
          maxStates: 2,
        },
      });
      assertValidVerdict(stateLimit);
      assert.isFalse(stateLimit.accepted);
      assert.include(codesOf(stateLimit), "state-limit-exceeded");

      const stepLimit = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        limits: {
          maxSteps: 1,
        },
      });
      assertValidVerdict(stepLimit);
      assert.isFalse(stepLimit.accepted);
      assert.include(codesOf(stepLimit), "step-limit-exceeded");

      const tooManyIdentities = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: ["a", "b", "c"],
        limits: {
          maxIdentities: 2,
        },
      });
      assertValidVerdict(tooManyIdentities);
      assert.isFalse(tooManyIdentities.accepted);
      assert.include(codesOf(tooManyIdentities), "state-limit-exceeded");

      const tooManyEpochs = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        epochs: 3,
        limits: {
          maxEpochs: 2,
        },
      });
      assertValidVerdict(tooManyEpochs);
      assert.isFalse(tooManyEpochs.accepted);
      assert.include(codesOf(tooManyEpochs), "state-limit-exceeded");

      const tooManyInFlight = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        settlement: {
          ...BASE_SETTLEMENT,
          maxConcurrentInFlight: 5,
        },
        limits: {
          maxInFlight: 2,
        },
      });
      assertValidVerdict(tooManyInFlight);
      assert.isFalse(tooManyInFlight.accepted);
      assert.include(codesOf(tooManyInFlight), "state-limit-exceeded");

      const manyDupes = Arr.flatMap(
        Arr.makeBy(100, (i) => `id_${String(i)}`),
        (id) => [id, id]
      );
      const dupeBounded = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: manyDupes,
      });
      assertValidVerdict(dupeBounded);
      assert.isFalse(dupeBounded.accepted);
      assert.isAtMost(
        Arr.filter(
          dupeBounded.violations,
          (v) => v.code === "duplicate-identity"
        ).length,
        C.MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS
      );
      assert.isAtMost(
        dupeBounded.violations.length,
        C.MAX_REVERT_COST_TOTAL_DIAGNOSTICS
      );

      const combinedManyViolations = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: manyDupes,
        schedules: Arr.flatMap(
          Arr.makeBy(10, (i) => `sched_${String(i)}`),
          (id) => [
            { id, events: [{ action: "admit" as const, identity: "id_0" }] },
            { id, events: [{ action: "admit" as const, identity: "id_0" }] },
          ]
        ),
        settlement: {
          ...BASE_SETTLEMENT,
          perIdentityOnRevert: "reset-to-zero",
          globalOnRevert: "refund",
          retryAccounting: "reset-on-retry",
        },
      });
      assertValidVerdict(combinedManyViolations);
      assert.isFalse(combinedManyViolations.accepted);
      assert.isAtMost(
        combinedManyViolations.violations.length,
        C.MAX_REVERT_COST_TOTAL_DIAGNOSTICS
      );

      const scVerdict = yield* exhaustive({
        axes: {
          name: Rec.keys(BAD_SCHEDULE_CASES),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const spec = BAD_SCHEDULE_CASES[name];
            let input: C.AdversarialRevertCostInput = {
              ...SOUND_INPUT,
              schedules: [spec.schedule],
            };
            if (name === "breachingSchedule") {
              input = {
                ...SOUND_INPUT,
                identities: ["alice"],
                caps: {
                  maxDailyCostPerIdentity: "100",
                  globalDailyBudget: "500",
                  maxGlobalDailyDrain: "500",
                },
                settlement: {
                  ...BASE_SETTLEMENT,
                  perIdentityOnRevert: "reset-to-zero",
                  maxConcurrentInFlight: 1,
                },
                schedules: [spec.schedule],
              };
            } else if (
              name === "retryZeroCap" ||
              name === "retryZeroCapAfterSpend"
            ) {
              input = {
                ...SOUND_INPUT,
                limits: { maxRetriesPerIdentity: 0 },
                schedules: [spec.schedule],
              };
            } else if (name === "retryExceedsCapAfterSpend") {
              input = {
                ...SOUND_INPUT,
                caps: {
                  maxDailyCostPerIdentity: "500",
                  globalDailyBudget: "500",
                  maxGlobalDailyDrain: "500",
                },
                limits: { maxRetriesPerIdentity: 1 },
                schedules: [spec.schedule],
              };
            }
            const res = C.evaluateAdversarialRevertCostSeam(input);
            assertValidVerdict(res);
            assert.isFalse(res.accepted, name);
            assert.include(codesOf(res), spec.code, name);
          }),
      });
      assert.strictEqual(scVerdict._tag, "Passed", JSON.stringify(scVerdict));

      for (const raw of MALFORMED_RAWS) {
        const res = C.evaluateAdversarialRevertCostSeamJson(raw);
        assertValidVerdict(res);
        assert.isFalse(res.accepted);
        assert.include(codesOf(res), "invalid-input");
      }

      const maxPathExact = `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH - 7)("p")}.rs`;
      assert.strictEqual(
        maxPathExact.length,
        C.MAX_REVERT_COST_SOURCE_PATH_LENGTH
      );
      const maxPathOver = `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH - 6)("p")}.rs`;
      assert.strictEqual(
        maxPathOver.length,
        C.MAX_REVERT_COST_SOURCE_PATH_LENGTH + 1
      );
      const exactPathRes = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        sources: [
          {
            path: maxPathExact,
            target: "rust",
            symbol: "guard",
            role: "settle-revert",
          },
        ],
      });
      assertValidVerdict(exactPathRes);
      assert.isTrue(exactPathRes.accepted);

      const overPathInput = {
        ...SOUND_INPUT,
        sources: [
          {
            path: maxPathOver,
            target: "rust" as const,
            symbol: "guard",
            role: "settle-revert" as const,
          },
        ],
      };
      const overPathOrdinary =
        C.evaluateAdversarialRevertCostSeam(overPathInput);
      const overPathWithSources =
        C.evaluateAdversarialRevertCostSeamWithSources({
          input: overPathInput,
          sources: [],
        });
      assertValidVerdict(overPathOrdinary);
      assertValidVerdict(overPathWithSources);
      assert.isFalse(overPathOrdinary.accepted);
      assert.isFalse(overPathWithSources.accepted);
      assert.include(codesOf(overPathOrdinary), "invalid-input");
      assert.strictEqual(
        overPathOrdinary.verdictDigest,
        overPathWithSources.verdictDigest
      );
      assert.isTrue(
        Result.isFailure(C.decodeAdversarialRevertCostInput(overPathInput))
      );

      const rawSourceBoundCases = {
        tooManySources: Arr.makeBy(C.MAX_REVERT_COST_SOURCES + 1, (i) => ({
          path: `src/f_${String(i)}.rs`,
          content: "fn guard() {}",
        })),
        oversizedSourceContent: [
          {
            path: "src/big.rs",
            content: Str.repeat(C.MAX_REVERT_COST_SOURCE_CHARS + 1)("a"),
          },
        ],
        oversizedSourcePath: [
          {
            path: `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH)("p")}.rs`,
            content: "fn guard() {}",
          },
        ],
      };
      const rawSourceVerdict = yield* exhaustive({
        axes: { name: Rec.keys(rawSourceBoundCases) },
        prop: ({ name }) =>
          Effect.sync(() => {
            const res = C.evaluateAdversarialRevertCostSeamWithSources({
              input: SOUND_INPUT,
              sources: rawSourceBoundCases[name],
            });
            assertValidVerdict(res);
            assert.isFalse(res.accepted, name);
            assert.include(codesOf(res), "invalid-input", name);
            assert.isNull(res.sourcesDigest, name);
          }),
      });
      assert.strictEqual(
        rawSourceVerdict._tag,
        "Passed",
        JSON.stringify(rawSourceVerdict)
      );

      const loneSurrogate = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        seamId: "bad\ud800seam",
      });
      assertValidVerdict(loneSurrogate);
      assert.isFalse(loneSurrogate.accepted);
      assert.include(codesOf(loneSurrogate), "invalid-input");

      const negZero = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        epochs: -0,
      });
      assertValidVerdict(negZero);
      assert.isFalse(negZero.accepted);
      assert.include(codesOf(negZero), "invalid-input");

      const tooManySchedules = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        schedules: Arr.makeBy(C.MAX_REVERT_COST_SCHEDULES + 1, (i) => ({
          id: `s${String(i)}`,
          events: [{ action: "admit" as const, identity: "alice" }],
        })),
      });
      assertValidVerdict(tooManySchedules);
      assert.isFalse(tooManySchedules.accepted);
      assert.include(codesOf(tooManySchedules), "step-limit-exceeded");

      const tooManyEvents = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        limits: { maxScheduleEvents: 2 },
        schedules: [
          {
            id: "s-long",
            events: [
              { action: "admit", identity: "alice" },
              { action: "settle", identity: "alice", ok: false },
              { action: "admit", identity: "alice" },
            ],
          },
        ],
      });
      assertValidVerdict(tooManyEvents);
      assert.isFalse(tooManyEvents.accepted);
      assert.include(codesOf(tooManyEvents), "step-limit-exceeded");

      const truncatedWitness = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: ["alice"],
        caps: {
          maxDailyCostPerIdentity: "100",
          globalDailyBudget: "500",
          maxGlobalDailyDrain: "500",
        },
        settlement: {
          ...BASE_SETTLEMENT,
          perIdentityOnRevert: "reset-to-zero",
          maxConcurrentInFlight: 1,
        },
        limits: { maxWitnessSteps: 2 },
      });
      assertValidVerdict(truncatedWitness);
      assert.isFalse(truncatedWitness.accepted);
      assert.isTrue(truncatedWitness.counterexampleTruncated);
      assert.strictEqual(truncatedWitness.shortestCounterexample?.length, 2);
    })
);
