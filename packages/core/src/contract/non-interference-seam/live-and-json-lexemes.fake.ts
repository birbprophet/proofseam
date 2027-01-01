import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  codesOf,
  genValidScenario,
  nonInterferenceOps,
  NUMERIC_OUTPUT,
  NUMERIC_SLOT,
} from "./fixtures.fake.ts";

const { withOutputs } = nonInterferenceOps;

const MALFORMED_JSON: ReadonlyArray<(s: string) => string> = [
  (s) => Str.slice(0, -1)(s),
  (s) => `${s} extra`,
  (s) => Str.replace('"assetId":', '"assetId":"dup","assetId":')(s),
  (s) => Str.replace('"schemaVersion":', '"rogueRoot":1,"schemaVersion":')(s),
  (s) =>
    Str.replace(
      `"${C.EQUITY_NON_INTERFERENCE_LAW}"`,
      '"wrong_non_interference_law"'
    )(s),
  (s) =>
    Str.replace(
      `"${C.NON_INTERFERENCE_SCHEMA_VERSION}"`,
      '"non-interference-seam/999"'
    )(s),
];

export const registerLiveAndJsonLexemeTests = (): void => {
  it.effect(
    "verifies live evaluators via verifyEquityNonInterference including shared-output aliasing, input mutation, and thrown errors",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0288_2004,
          runs: 20,
          gen: (t) => ({
            strike: 100_000_000 + t.int(0, 10_000_000),
            stake: 500_000 + t.int(0, 500_000),
            v0: t.int(15, 35) / 100,
            v1: t.int(40, 70) / 100,
            v2: t.int(75, 99) / 100,
          }),
          prop: ({ strike, stake, v0, v1, v2 }) =>
            Effect.sync(() => {
              const publicInput = { strikeE6: strike, stake };
              const clean = C.verifyEquityNonInterference({
                seamId: "equity-runner",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [
                  { volSurface: { atmVol: v1 } },
                  { volSurface: { atmVol: v2 } },
                ],
                policy: {
                  requiredPerturbedPrivateFields: ["volSurface.atmVol"],
                },
                evaluate: ({ publicInput: p }) => {
                  const s = Number(p["stake"]);
                  return {
                    onChainState: { strikeE6: p["strikeE6"] },
                    amounts: {
                      cut: String(Math.floor(s / 100)),
                      fee: String(Math.floor(s / 200)),
                    },
                    events: [
                      {
                        seq: 0,
                        name: "Filled",
                        payload: { stake: s },
                      },
                    ],
                  };
                },
              });
              assert.isTrue(clean.accepted, JSON.stringify(clean.witnesses));

              const sharedMutable = {
                onChainState: { strikeE6: strike },
                amounts: { cut: "0", fee: "100" },
                events: Arr.empty<C.PublicEmittedEvent>(),
              };
              const aliasedLeak = C.verifyEquityNonInterference({
                seamId: "equity-runner-aliased",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [{ volSurface: { atmVol: v1 } }],
                evaluate: ({ privateInput: priv }) => {
                  const vs = priv["volSurface"];
                  const vol =
                    typeof vs === "object" && vs !== null && "atmVol" in vs
                      ? Number(vs.atmVol)
                      : 0;
                  sharedMutable.amounts.cut = String(Math.round(vol * 1000));
                  return sharedMutable;
                },
              });
              assert.isFalse(aliasedLeak.accepted);
              assert.deepStrictEqual(codesOf(aliasedLeak), [
                "cut-amount-divergence",
              ]);
              assert.deepStrictEqual(
                aliasedLeak.witnesses[0]?.privateDeltaFields,
                ["volSurface.atmVol"]
              );

              const mutated = C.verifyEquityNonInterference({
                seamId: "equity-runner-mutate",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [{ volSurface: { atmVol: v1 } }],
                evaluate: ({ publicInput: p }) => {
                  p["stake"] = 0;
                  return {
                    onChainState: { strikeE6: strike },
                    amounts: { cut: "10", fee: "5" },
                    events: [],
                  };
                },
              });
              assert.isFalse(mutated.accepted);
              assert.deepStrictEqual(codesOf(mutated), ["input-mutated"]);

              const thrown = C.verifyEquityNonInterference({
                seamId: "equity-runner-throw",
                assetId: "TSLA-2026-CALL",
                publicInput,
                baselinePrivateInput: { volSurface: { atmVol: v0 } },
                perturbedPrivateInputs: [{ volSurface: { atmVol: v1 } }],
                evaluate: () => {
                  throw new Error("pricing oracle crash");
                },
              });
              assert.isFalse(thrown.accepted);
              assert.deepStrictEqual(codesOf(thrown), ["runtime-error"]);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses JSON number lexemes that collide after conversion and keeps exact lexemes",
    () =>
      checkTapeRuns({
        seed: 0x0288_2006,
        runs: 40,
        concurrency: 1,
        gen: (t) => {
          const unsafe = 2n ** 53n + BigInt(t.int(0, 1_000_000));
          const tenths = t.int(1, 9);
          return {
            json: JSON.stringify(
              withOutputs(t, NUMERIC_OUTPUT, NUMERIC_OUTPUT)
            ),
            inexact: [
              `${unsafe}`,
              `-${unsafe}`,
              `${unsafe}.0`,
              `${unsafe}e0`,
              "9.007199254740993e15",
              `0.${tenths}0000000000000000001`,
              `${t.int(1, 1_000)}.00000000000000000000001`,
              `${tenths}e-400`,
              `-${tenths}e-400`,
              "1e309",
              "-1e309",
              `${tenths}E+${t.int(309, 9_999)}`,
              `-${tenths}${Str.repeat(309)("0")}.5`,
            ],
            exact: [
              ["9007199254740991", "9007199254740991.0"],
              ["-9007199254740991", "-90071992547409910e-1"],
              [`0.${tenths}`, `${tenths}.0E-1`],
              [`${tenths}e3`, `${tenths}000`],
              ["0", "0.000e+5"],
              [`"${unsafe}"`, `"${unsafe}"`],
              ['"\\\\\\"9007199254740993"', '"\\\\\\"9007199254740993"'],
            ],
          };
        },
        prop: ({ json, inexact, exact }) =>
          Effect.sync(() => {
            const render = (left: string, right: string): string =>
              Str.replace(
                NUMERIC_SLOT,
                right
              )(Str.replace(NUMERIC_SLOT, left)(json));
            for (const lexeme of inexact) {
              for (const text of [
                render(lexeme, "1"),
                render("1", lexeme),
                Str.replace(
                  '"strikeE6":200000000',
                  `"strikeE6":${lexeme}`
                )(render("1", "1")),
                Str.replace(
                  '"atmVol":0.25',
                  `"atmVol":${lexeme}`
                )(render("1", "1")),
              ]) {
                const v = C.evaluateNonInterferenceSeamJson(text);
                assert.isFalse(v.accepted, lexeme);
                assert.deepStrictEqual(codesOf(v), ["invalid-input"], lexeme);
                assert.strictEqual(v.witnesses[0]?.perturbedValue, lexeme);
              }
            }
            for (const [left = "", right = ""] of exact) {
              const same = C.evaluateNonInterferenceSeamJson(
                render(left, right)
              );
              assert.isTrue(same.accepted, JSON.stringify(same.witnesses));
              const diverged = C.evaluateNonInterferenceSeamJson(
                render(left, "7777")
              );
              assert.deepStrictEqual(codesOf(diverged), [
                "public-state-divergence",
              ]);
            }
            for (const lexeme of ["1e309", "-1e309"]) {
              const nested = C.evaluateNonInterferenceSeamJson(
                `{"label":"7e999","nested":[${lexeme}]}`
              );
              assert.strictEqual(nested.witnesses[0]?.perturbedValue, lexeme);
              const unterminated = C.evaluateNonInterferenceSeamJson(
                `{"nested":["${lexeme}`
              );
              assert.strictEqual(
                unterminated.witnesses[0]?.perturbedValue,
                "Unterminated string literal"
              );
            }
            const signedZero = C.evaluateNonInterferenceSeamJson(
              render("0", "-0")
            );
            assert.isFalse(signedZero.accepted);
            assert.deepStrictEqual(codesOf(signedZero), ["invalid-input"]);
            assert.include(
              signedZero.witnesses[0]?.message ?? "",
              "JSON number -0 "
            );
          }),
      }),
    30_000
  );

  it.effect(
    "refuses malformed, duplicate-key, wrong-law, and excess-property JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0288_2005,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidScenario(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateNonInterferenceSeamJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );
};
