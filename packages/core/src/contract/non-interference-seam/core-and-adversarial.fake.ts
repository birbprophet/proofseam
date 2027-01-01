import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { ADVERSARIAL_CASES } from "./adversarial-cases.fake.ts";
import { codesOf, evaluateChecked, genValidScenario } from "./fixtures.fake.ts";

export const testValidScenarios = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x0288_2001,
      runs: 48,
      gen: genValidScenario,
      prop: (input) =>
        Effect.sync(() => {
          const decoded = C.decodeNonInterferenceSeamInput(input);
          assert.isTrue(Result.isSuccess(decoded));
          const v = evaluateChecked(input);
          assert.isTrue(v.accepted, JSON.stringify(v.witnesses));
          assert.strictEqual(v.law, C.EQUITY_NON_INTERFERENCE_LAW);
          assert.strictEqual(v.evaluatedRuns, input.runs.length);
          assert.strictEqual(v.comparedPerturbations, input.runs.length - 1);
          assert.isNotNull(v.publicOutputDigest);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testAdversarialCases = () =>
  checkTapeRuns({
    seed: 0x0288_2002,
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
          `case ${name}: ${JSON.stringify(v.witnesses)}`
        );
      }),
  });

export const testNativeHazardsAndRawJson = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x0288_2003,
      runs: 16,
      gen: genValidScenario,
      prop: (input) =>
        Effect.sync(() => {
          const r0 = Arr.getUnsafe(input.runs, 0);
          const r1 = Arr.getUnsafe(input.runs, 1);

          const vNativeNan = C.evaluateNonInterferenceSeam({
            ...input,
            runs: [
              {
                ...r0,
                publicOutput: {
                  ...r0.publicOutput,
                  onChainState: {
                    ...r0.publicOutput.onChainState,
                    impliedSpot: Number.NaN,
                  },
                },
              },
              {
                ...r1,
                publicOutput: {
                  ...r1.publicOutput,
                  onChainState: {
                    ...r1.publicOutput.onChainState,
                    impliedSpot: Number.NaN,
                  },
                },
              },
            ],
          });
          assert.isFalse(vNativeNan.accepted);
          assert.deepStrictEqual(codesOf(vNativeNan), ["nan-public-value"]);

          const vNegZero = C.evaluateNonInterferenceSeam({
            ...input,
            runs: [
              {
                ...r0,
                publicOutput: {
                  ...r0.publicOutput,
                  onChainState: {
                    ...r0.publicOutput.onChainState,
                    impliedSpot: 0,
                  },
                },
              },
              {
                ...r1,
                publicOutput: {
                  ...r1.publicOutput,
                  onChainState: {
                    ...r1.publicOutput.onChainState,
                    impliedSpot: -0,
                  },
                },
              },
            ],
          });
          assert.isFalse(vNegZero.accepted);
          assert.deepStrictEqual(codesOf(vNegZero), [
            "non-canonical-public-value",
            "public-state-divergence",
          ]);

          const vNonPlain = C.evaluateNonInterferenceSeam({
            ...input,
            runs: [
              {
                ...r0,
                publicOutput: {
                  ...r0.publicOutput,
                  onChainState: {
                    ...r0.publicOutput.onChainState,
                    impliedSpot: new Date(0),
                  },
                },
              },
              {
                ...r1,
                publicOutput: {
                  ...r1.publicOutput,
                  onChainState: {
                    ...r1.publicOutput.onChainState,
                    impliedSpot: new Date(0),
                  },
                },
              },
            ],
          });
          assert.isFalse(vNonPlain.accepted);
          assert.isTrue(
            codesOf(vNonPlain).includes("non-canonical-public-value")
          );

          const { cut: _cut, ...amountsWithoutCut } = r0.publicOutput.amounts;
          const rawMissingCut = {
            ...input,
            runs: [
              {
                ...r0,
                publicOutput: {
                  ...r0.publicOutput,
                  amounts: amountsWithoutCut,
                },
              },
              ...input.runs.slice(1),
            ],
          };
          const vMissingCut = C.evaluateNonInterferenceSeamJson(
            JSON.stringify(rawMissingCut)
          );
          assert.isFalse(vMissingCut.accepted);
          assert.deepStrictEqual(codesOf(vMissingCut), [
            "missing-public-field",
          ]);
          assert.strictEqual(
            vMissingCut.witnesses[0]?.fieldPath,
            "amounts.cut"
          );

          const rawExtraChan = {
            ...input,
            runs: [
              r0,
              {
                ...r1,
                publicOutput: {
                  ...r1.publicOutput,
                  covertChannel: "leaked-bits",
                },
              },
            ],
          };
          const vExtraChan = C.evaluateNonInterferenceSeamJson(
            JSON.stringify(rawExtraChan)
          );
          assert.isFalse(vExtraChan.accepted);
          assert.deepStrictEqual(codesOf(vExtraChan), ["undeclared-channel"]);
          assert.strictEqual(vExtraChan.witnesses[0]?.channel, "covertChannel");
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
