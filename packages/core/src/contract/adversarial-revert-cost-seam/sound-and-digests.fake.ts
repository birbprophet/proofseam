import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import {
  assertValidVerdict,
  BASE_SETTLEMENT,
  codesOf,
  SOUND_INPUT,
} from "./fixtures.fake.ts";

it.effect(
  "accepts sound revert-cost accounting under 100% revert and mixed schedules",
  () =>
    Effect.gen(function* () {
      const variants = {
        basicTwoIdentities: SOUND_INPUT,
        singleIdentity: {
          ...SOUND_INPUT,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
        },
        multiEpochWaitDrain: {
          ...SOUND_INPUT,
          epochs: 2,
          caps: {
            maxDailyCostPerIdentity: "100",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            maxConcurrentInFlight: 1,
            crossEpochSettlement: "wait-drain",
          },
        },
        multiEpochChargeCurrent: {
          ...SOUND_INPUT,
          epochs: 2,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "100",
            globalDailyBudget: "100",
            maxGlobalDailyDrain: "100",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            maxConcurrentInFlight: 1,
            crossEpochSettlement: "charge-current",
          },
        },
        singleInFlightDebitOnSettle: {
          ...SOUND_INPUT,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            reservationMode: "debit-on-settle",
            maxConcurrentInFlight: 1,
          },
        },
        conservativeLeakedReservation: {
          ...SOUND_INPUT,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            releaseReservationOnRevert: false,
          },
        },
        bigIntU128Precision: {
          ...SOUND_INPUT,
          identities: ["alice", "bob"],
          pricing: {
            workerSuccessCost: "1000000000000000000000000000000",
            workerRevertCost: "1000000000000000000000000000000",
            identitySuccessCharge: "1000000000000000000000000000000",
            identityRevertCharge: "1000000000000000000000000000000",
            reservationAmount: "1000000000000000000000000000000",
          },
          caps: {
            maxDailyCostPerIdentity: "2000000000000000000000000000000",
            globalDailyBudget: "3000000000000000000000000000000",
            maxGlobalDailyDrain: "3000000000000000000000000000000",
          },
        },
        explicitSafeSchedule: {
          ...SOUND_INPUT,
          schedules: [
            {
              id: "safe-interleave",
              events: [
                { action: "admit", identity: "alice" },
                { action: "settle", identity: "alice", ok: false },
                { action: "admit", identity: "bob" },
                { action: "settle", identity: "bob", ok: true },
                { action: "retry", identity: "alice" },
                { action: "settle", identity: "alice", ok: false },
                { action: "admit", identity: "alice" },
              ],
            },
          ],
        },
        boundedPerIdentityConcurrent: {
          ...SOUND_INPUT,
          settlement: {
            ...BASE_SETTLEMENT,
            maxConcurrentInFlight: 2,
            maxConcurrentPerIdentity: 1,
          },
        },
        zeroCostRevertRetain: {
          ...SOUND_INPUT,
          identities: ["alice"],
          pricing: {
            workerSuccessCost: "100",
            workerRevertCost: "0",
            identitySuccessCharge: "100",
            identityRevertCharge: "0",
            reservationAmount: "100",
          },
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            perIdentityOnRevert: "retain",
            globalOnRevert: "charge",
            retryAccounting: "accumulate",
            maxConcurrentInFlight: 1,
          },
        },
        debitOnSettleAsymmetricSafe: {
          ...SOUND_INPUT,
          identities: ["alice"],
          pricing: {
            workerSuccessCost: "200",
            workerRevertCost: "100",
            identitySuccessCharge: "200",
            identityRevertCharge: "100",
            reservationAmount: "0",
          },
          caps: {
            maxDailyCostPerIdentity: "150",
            globalDailyBudget: "500",
            maxGlobalDailyDrain: "500",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            reservationMode: "debit-on-settle",
            maxConcurrentInFlight: 1,
          },
        },
      } satisfies Readonly<Record<string, C.AdversarialRevertCostInput>>;

      const verdict = yield* exhaustive({
        axes: {
          name: Rec.keys(variants),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const input = variants[name];
            assert.isDefined(input);
            const res = C.evaluateAdversarialRevertCostSeam(input);
            assertValidVerdict(res);
            assert.isTrue(res.accepted, `${name}: ${JSON.stringify(res)}`);
            assert.isNull(res.shortestCounterexample, name);
            assert.isFalse(res.counterexampleTruncated, name);
            assert.includeMembers(
              [...res.checkedSchedules],
              ["adversary-100pct-revert", "adversary-mixed-fault"]
            );
            assert.isTrue(
              BigInt(res.totals.maxObservedIdentityCost) <=
                BigInt(input.caps.maxDailyCostPerIdentity),
              name
            );
            assert.isTrue(
              BigInt(res.totals.maxObservedGlobalDrain) <=
                BigInt(input.caps.globalDailyBudget),
              name
            );
            assert.isTrue(
              BigInt(res.totals.maxObservedGlobalDrain) <=
                BigInt(input.caps.maxGlobalDailyDrain),
              name
            );
            assert.isAtMost(
              res.totals.maxObservedInFlight,
              input.settlement.maxConcurrentInFlight,
              name
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "produces permutation-invariant digests including conflicting duplicates and exact UTF-16 source digests",
  () =>
    Effect.gen(function* () {
      const schedA: C.RevertCostFaultSchedule = {
        id: "dup-sched",
        events: [{ action: "admit", identity: "alice" }],
      };
      const schedB: C.RevertCostFaultSchedule = {
        id: "dup-sched",
        events: [
          { action: "admit", identity: "bob" },
          { action: "settle", identity: "bob", ok: false },
        ],
      };
      const schedC: C.RevertCostFaultSchedule = {
        id: "z-sched",
        events: [{ action: "admit", identity: "alice" }],
      };
      const srcA: C.AdversarialRevertCostSourceSpec = {
        path: "src/a.rs",
        target: "rust",
        symbol: "charge_revert",
        role: "settle-revert",
      };
      const srcB: C.AdversarialRevertCostSourceSpec = {
        path: "src/b.ts",
        target: "ts",
        symbol: "reserveCost",
        role: "reservation",
      };

      const order1: C.AdversarialRevertCostInput = {
        ...SOUND_INPUT,
        identities: ["bob", "alice", "alice"],
        schedules: [schedA, schedC, schedB],
        sources: [srcA, srcB, srcA],
      };
      const order2: C.AdversarialRevertCostInput = {
        ...SOUND_INPUT,
        identities: ["alice", "bob", "alice"],
        schedules: [schedB, schedA, schedC],
        sources: [srcB, srcA, srcA],
      };

      const sources1: ReadonlyArray<C.AdversarialRevertCostSource> = [
        { path: "src/a.rs", content: "fn charge_revert() {}" },
        { path: "src/b.ts", content: "export function reserveCost() {}" },
      ];
      const sources2: ReadonlyArray<C.AdversarialRevertCostSource> = [
        { path: "src/b.ts", content: "export function reserveCost() {}" },
        { path: "src/a.rs", content: "fn charge_revert() {}" },
      ];

      assert.strictEqual(
        C.computeAdversarialRevertCostInputDigest(order1),
        C.computeAdversarialRevertCostInputDigest(order2)
      );
      assert.strictEqual(
        C.computeAdversarialRevertCostSourcesDigest(sources1),
        C.computeAdversarialRevertCostSourcesDigest(sources2)
      );

      const v1 = C.evaluateAdversarialRevertCostSeamWithSources({
        input: order1,
        sources: sources1,
      });
      const v2 = C.evaluateAdversarialRevertCostSeamWithSources({
        input: order2,
        sources: sources2,
      });
      assertValidVerdict(v1);
      assertValidVerdict(v2);
      assert.strictEqual(v1.inputDigest, v2.inputDigest);
      assert.strictEqual(v1.sourcesDigest, v2.sourcesDigest);
      assert.strictEqual(v1.verdictDigest, v2.verdictDigest);
      assert.includeMembers(
        [...codesOf(v1)],
        ["duplicate-identity", "duplicate-schedule", "duplicate-source-spec"]
      );

      const dupSourceInput: C.AdversarialRevertCostInput = {
        ...SOUND_INPUT,
        sources: [
          {
            path: "src/a.ts",
            target: "ts",
            symbol: "guard",
            role: "settle-revert",
          },
        ],
      };
      const dupSourcePermVerdict = yield* exhaustive({
        axes: {
          secondContent: ["", null] as const,
        },
        prop: ({ secondContent }) =>
          Effect.sync(() => {
            const pairA: ReadonlyArray<C.AdversarialRevertCostSource> = [
              { path: "src/a.ts", content: "guard();" },
              { path: "src/a.ts", content: secondContent },
            ];
            const pairB: ReadonlyArray<C.AdversarialRevertCostSource> = [
              { path: "src/a.ts", content: secondContent },
              { path: "src/a.ts", content: "guard();" },
            ];
            const ra = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: pairA,
            });
            const rb = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: pairB,
            });
            assertValidVerdict(ra);
            assertValidVerdict(rb);
            assert.isFalse(ra.accepted);
            assert.isFalse(rb.accepted);
            assert.include(codesOf(ra), "invalid-input");
            assert.notInclude(codesOf(ra), "unwired-guard-symbol");
            assert.isNotNull(ra.sourcesDigest);
            assert.strictEqual(ra.sourcesDigest, rb.sourcesDigest);
            assert.strictEqual(ra.verdictDigest, rb.verdictDigest);
          }),
      });
      assert.strictEqual(
        dupSourcePermVerdict._tag,
        "Passed",
        JSON.stringify(dupSourcePermVerdict)
      );

      const utf16Verdict = yield* exhaustive({
        axes: {
          prefix: ["\u{1f600}", "\u{1d11e}"],
          trail: [0xd800, 0xd801, 0xdc00],
        } as const,
        prop: ({ prefix, trail }) =>
          Effect.sync(() => {
            const otherTrail = trail === 0xd800 ? 0xd801 : 0xd800;
            const c1 = `guard(); // ${prefix}${String.fromCharCode(trail)}`;
            const c2 = `guard(); // ${prefix}${String.fromCharCode(otherTrail)}`;
            const d1 = C.computeAdversarialRevertCostSourcesDigest([
              {
                path: "src/a.ts",
                content: c1,
              },
            ]);
            const d2 = C.computeAdversarialRevertCostSourcesDigest([
              {
                path: "src/a.ts",
                content: c2,
              },
            ]);
            assert.notStrictEqual(d1, d2);

            const r1 = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: [{ path: "src/a.ts", content: c1 }],
            });
            const r2 = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: [{ path: "src/a.ts", content: c2 }],
            });
            assertValidVerdict(r1);
            assertValidVerdict(r2);
            assert.isFalse(r1.accepted);
            assert.isFalse(r2.accepted);
            assert.include(codesOf(r1), "invalid-input");
            assert.include(codesOf(r2), "invalid-input");
            assert.strictEqual(r1.sourcesDigest, d1);
            assert.strictEqual(r2.sourcesDigest, d2);
            assert.notStrictEqual(r1.sourcesDigest, r2.sourcesDigest);
            assert.notStrictEqual(r1.verdictDigest, r2.verdictDigest);
          }),
      });
      assert.strictEqual(
        utf16Verdict._tag,
        "Passed",
        JSON.stringify(utf16Verdict)
      );

      const malformedPathRes = C.evaluateAdversarialRevertCostSeamWithSources({
        input: dupSourceInput,
        sources: [{ path: "src/bad\ud800.ts", content: "guard();" }],
      });
      assertValidVerdict(malformedPathRes);
      assert.isFalse(malformedPathRes.accepted);
      assert.include(codesOf(malformedPathRes), "invalid-input");
    })
);
