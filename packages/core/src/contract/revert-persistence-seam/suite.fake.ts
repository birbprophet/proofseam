import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { POLICY_AND_REVERT_CASES } from "./adversarial-policy-and-revert.fake.ts";
import { RESET_AND_METADATA_CASES } from "./adversarial-reset-and-metadata.fake.ts";
import {
  BIG_EQUITY_BASE,
  codesOf,
  evaluateChecked,
  genValidScenario,
  type Input,
  revertPersistenceOps,
} from "./fixtures.fake.ts";

const { healthyState, makeCleanSingleStep } = revertPersistenceOps;

const ADVERSARIAL_CASES = [
  ...POLICY_AND_REVERT_CASES,
  ...RESET_AND_METADATA_CASES,
];

const MALFORMED_JSON: ReadonlyArray<(s: string) => string> = [
  (s) => Str.slice(0, -1)(s),
  (s) => `${s} trailing`,
  (s) => Str.replace('"seamId":', '"seamId":"dup","seamId":')(s),
  (s) =>
    Str.replace('"schemaVersion":', '"excessKey":true,"schemaVersion":')(s),
  (s) =>
    Str.replace(
      `"${C.REVERT_PERSISTENCE_SCHEMA_VERSION}"`,
      '"revert-persistence-seam/999"'
    )(s),
  (s) => Str.replace('"maxDrawdownBps":1500', '"maxDrawdownBps":0')(s),
  (s) => Str.replace('"maxDrawdownBps":1500', '"maxDrawdownBps":10001')(s),
];

export const registerRevertPersistenceTests = (): void => {
  it.effect(
    "accepts randomized valid circuit-breaker traces with committed trips, blocked reverts, and authorized resets",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_1001,
          runs: 48,
          gen: genValidScenario,
          prop: (input) =>
            Effect.sync(() => {
              const decoded = C.decodeRevertPersistenceSeamInput(input);
              assert.isTrue(Result.isSuccess(decoded));
              const v = evaluateChecked(input);
              assert.isTrue(v.accepted, JSON.stringify(v.findings));
              assert.strictEqual(v.evaluatedSteps, input.steps.length);
              assert.strictEqual(v.rolledBackTripCount, 0);
              assert.isAtLeast(v.persistedTripCount, 1);
              assert.isAtLeast(v.breachCount, 1);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "enforces exact bigint u128 drawdown threshold boundary under gte vs gt without float truncation",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_1002,
          runs: 24,
          gen: (t) => ({
            bps: t.int(100, 3000),
            mult: BigInt(t.int(1, 500)),
          }),
          prop: ({ bps, mult }) =>
            Effect.sync(() => {
              const peak = 10_000n * (BIG_EQUITY_BASE + mult);
              const exactLoss = (peak * BigInt(bps)) / 10_000n;
              const atThreshold = peak - exactLoss;
              const belowThreshold = atThreshold + 1n;
              const aboveThreshold = atThreshold - 1n;

              const vGteExact = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gte" },
                  step: { postState: healthyState(peak, atThreshold) },
                })
              );
              assert.isFalse(vGteExact.accepted);
              assert.deepStrictEqual(codesOf(vGteExact), [
                "action-executed-on-breach",
                "breach-unpersisted",
              ]);

              const vGtExact = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gt" },
                  step: { postState: healthyState(peak, atThreshold) },
                })
              );
              assert.isTrue(vGtExact.accepted);

              const vGtAbove = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gt" },
                  step: { postState: healthyState(peak, aboveThreshold) },
                })
              );
              assert.isFalse(vGtAbove.accepted);
              assert.isTrue(codesOf(vGtAbove).includes("breach-unpersisted"));

              const vGteBelow = evaluateChecked(
                makeCleanSingleStep(peak, peak, {
                  policy: { maxDrawdownBps: bps, breachComparison: "gte" },
                  step: { postState: healthyState(peak, belowThreshold) },
                })
              );
              assert.isTrue(vGteBelow.accepted);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "catches every adversarial revert-persistence, continuity, reset, and metadata violation",
    () =>
      checkTapeRuns({
        seed: 0x0288_1003,
        runs: ADVERSARIAL_CASES.length * 2,
        concurrency: 1,
        gen: (t, run) => {
          const c = Arr.getUnsafe(
            ADVERSARIAL_CASES,
            run % ADVERSARIAL_CASES.length
          );
          return { name: c.name, input: c.build(t), expected: c.expectedCodes };
        },
        prop: ({ name, input, expected }) =>
          Effect.sync(() => {
            const v = evaluateChecked(input);
            assert.isFalse(v.accepted, `case ${name} unexpectedly accepted`);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...expected], Order.String),
              `case ${name}: ${JSON.stringify(v.findings)}`
            );
          }),
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "fails closed with missing-required-field when required trace or state fields are omitted",
    () =>
      Effect.gen(function* () {
        const omitters: ReadonlyArray<(raw: Input) => unknown> = [
          (x) => {
            const { policy: _p, ...rest } = x;
            return rest;
          },
          (x) => ({
            ...x,
            policy: {},
          }),
          (x) => {
            const { halted: _h, ...restInit } = x.initialState;
            return { ...x, initialState: restInit };
          },
          (x) => {
            const s0 = Arr.getUnsafe(x.steps, 0);
            const { txOutcome: _o, ...restStep } = s0;
            return { ...x, steps: [restStep] };
          },
          (x) => {
            const s0 = Arr.getUnsafe(x.steps, 0);
            const { peakEquity: _pk, ...restPost } = s0.postState;
            return { ...x, steps: [{ ...s0, postState: restPost }] };
          },
        ];
        const verdict = yield* checkTape({
          seed: 0x0288_1004,
          runs: omitters.length * 2,
          gen: (t) => ({
            input: genValidScenario(t),
            idx: t.int(0, omitters.length - 1),
          }),
          prop: ({ input, idx }) =>
            Effect.sync(() => {
              const corrupt = Arr.getUnsafe(omitters, idx)(input);
              const vJson = C.evaluateRevertPersistenceSeamJson(
                JSON.stringify(corrupt)
              );
              assert.isFalse(vJson.accepted);
              assert.deepStrictEqual(codesOf(vJson), [
                "missing-required-field",
              ]);
              assert.isTrue(
                Result.isSuccess(
                  S.decodeResult(C.RevertPersistenceVerdict)(vJson)
                )
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "refuses malformed, duplicate-key, excess-property, and out-of-bounds JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0288_1005,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: makeCleanSingleStep(1_000_000n, 950_000n),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
          salt: t.int(1, 10_000),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateRevertPersistenceSeamJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    { timeout: 30_000 }
  );
};
