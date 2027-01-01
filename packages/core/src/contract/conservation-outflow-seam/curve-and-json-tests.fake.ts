import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { format } from "effect/Formatter";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { codesOf, genValidScenario } from "./fixtures.fake.ts";
import { genPoolScenario, poolBase, toRawPool } from "./pool-helpers.fake.ts";

const INEXACT_TOKENS = [
  "5000.0000000000000001",
  "5000.0",
  "5e3",
  "50000e-1",
  "-0",
  "9007199254740993",
] as const;
const INEXACT_KEYS = [
  "startBps",
  "maxRateBps",
  "era",
  String.raw`start\u0042ps`,
  String.raw`\u0065ra`,
] as const;

const INVALID_CURVE_NUMBERS = [
  -1,
  0.5,
  Number.NaN,
  Number.POSITIVE_INFINITY,
  Number.NEGATIVE_INFINITY,
  10_000,
  Number.MAX_SAFE_INTEGER + 1,
] as const;

const NON_OBJECTS: ReadonlyArray<unknown> = [
  null,
  undefined,
  0,
  1n,
  "curve",
  true,
  [],
  {},
];

const unchecked = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is never => true)
);

const MALFORMED_JSON: ReadonlyArray<(raw: string) => string> = [
  () => "",
  () => "[1,2]",
  (s) =>
    Str.replace(
      '"schemaVersion":',
      '"schemaVersion":"bad","schemaVersion":'
    )(s),
  (s) => `${Str.slice(0, -1)(s)},"extra":true}`,
  (s) =>
    Str.replace(
      "conservation-outflow-seam/1",
      "conservation-outflow-seam/2"
    )(s),
];

export const registerCurveAndJsonTests = (): void => {
  it.effect(
    "keeps haircut rates bounded, monotone, jump-free, and offered bids within liquidity",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0303_2003,
          runs: 200,
          gen: (t) => {
            const startBps = t.int(0, 9_999);
            const u = t.int(0, 12_000);
            return {
              curve: {
                startBps,
                maxRateBps: t.int(0, Math.min(9_999, 10_000 - startBps)),
              },
              u: BigInt(u),
              v: BigInt(u + t.int(0, 3_000)),
              lp: BigInt(t.int(0, 3)) * BigInt(t.int(0, 1_000_000)),
              reserved: BigInt(t.int(0, 3)) * BigInt(t.int(0, 1_000_000)),
              fairBid: BigInt(t.int(1, 1_000_000)),
              available: BigInt(t.int(1, 1_000_000)),
            };
          },
          prop: ({ curve, u, v, lp, reserved, fairBid, available }) =>
            Effect.sync(() => {
              const max = BigInt(curve.maxRateBps);
              const start = BigInt(curve.startBps);
              const low = C.haircutRateBps({ curve, utilization: u });
              const high = C.haircutRateBps({ curve, utilization: v });
              assert.isTrue(C.isValidHaircutCurve(curve));
              assert.isTrue(low <= high && high <= max);
              assert.isTrue(high <= low + (v - u));
              assert.strictEqual(
                C.haircutRateBps({ curve, utilization: start }),
                0n
              );
              assert.strictEqual(
                C.haircutRateBps({ curve, utilization: 10_000n }),
                max
              );
              assert.strictEqual(
                C.haircutRateBps({ curve, utilization: 10_001n + u }),
                max
              );
              const used = C.utilizationBps({ lp, reserved });
              const base = lp + reserved;
              assert.isTrue(
                base === 0n
                  ? used === 0n
                  : used * base <= reserved * 10_000n &&
                      reserved * 10_000n < (used + 1n) * base
              );
              const cut = C.haircutAmount({ fairBid, rateBps: low });
              assert.isTrue(
                cut * 10_000n <= fairBid * low &&
                  fairBid * low < (cut + 1n) * 10_000n
              );
              const bid = C.offeredBid({ fairBid, rateBps: low, available });
              assert.isTrue(bid > 0n && bid <= available);
              assert.isTrue(bid === available || bid === fairBid - cut);
              assert.isTrue(bid <= fairBid - cut);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", format(verdict));
      }),
    30_000
  );

  it.effect(
    "fails closed on every invalid curve number and negative helper amount",
    () =>
      checkTapeRuns({
        seed: 0x0303_2004,
        runs: INVALID_CURVE_NUMBERS.length * 2,
        concurrency: 1,
        gen: (t, run) => {
          const bad = Arr.getUnsafe(
            INVALID_CURVE_NUMBERS,
            run % INVALID_CURVE_NUMBERS.length
          );
          return {
            curve:
              run < INVALID_CURVE_NUMBERS.length
                ? { startBps: bad, maxRateBps: 0 }
                : { startBps: 0, maxRateBps: bad },
            amount: BigInt(t.int(1, 1_000_000)),
          };
        },
        prop: ({ curve, amount }) =>
          Effect.sync(() => {
            assert.isFalse(C.isValidHaircutCurve(curve));
            const rateBps = C.haircutRateBps({ curve, utilization: amount });
            assert.strictEqual(rateBps, 10_000n);
            const offer = (
              fairBid: bigint,
              rate: bigint,
              available: bigint
            ): bigint => C.offeredBid({ fairBid, rateBps: rate, available });
            assert.strictEqual(offer(amount, rateBps, amount), 0n);
            assert.strictEqual(offer(amount, -1n, amount), 0n);
            assert.strictEqual(offer(amount, 10_000n + amount, amount), 0n);
            assert.strictEqual(offer(-amount, 0n, amount), 0n);
            assert.strictEqual(offer(amount, 0n, -amount), 0n);
            assert.strictEqual(
              C.utilizationBps({ lp: -amount, reserved: amount }),
              -1n
            );
            assert.strictEqual(
              C.utilizationBps({ lp: amount, reserved: -1n }),
              -1n
            );
            assert.strictEqual(
              C.haircutRateBps({
                curve: { startBps: 5000, maxRateBps: 2000 },
                utilization: -amount,
              }),
              10_000n
            );
          }),
      }),
    30_000
  );

  it.effect(
    "returns fail-closed helper results without throwing on non-object arguments",
    () =>
      checkTapeRuns({
        seed: 0x0303_2006,
        runs: NON_OBJECTS.length,
        concurrency: 1,
        gen: (t, run) => ({
          bad: Arr.getUnsafe(NON_OBJECTS, run),
          amount: BigInt(t.int(1, 1_000_000)),
        }),
        prop: ({ bad, amount }) =>
          Effect.sync(() => {
            assert.isFalse(C.isValidHaircutCurve(unchecked(bad)));
            assert.strictEqual(C.utilizationBps(unchecked(bad)), -1n);
            assert.strictEqual(C.haircutRateBps(unchecked(bad)), 10_000n);
            assert.strictEqual(C.haircutAmount(unchecked(bad)), 0n);
            assert.strictEqual(C.offeredBid(unchecked(bad)), 0n);
            const rateBps = C.haircutRateBps(
              unchecked({
                curve: bad,
                utilization: 0n,
              })
            );
            assert.strictEqual(rateBps, 10_000n);
            assert.strictEqual(
              C.offeredBid(
                unchecked({
                  fairBid: amount,
                  rateBps,
                  available: amount,
                })
              ),
              0n
            );
            assert.strictEqual(
              C.offeredBid(unchecked({ fairBid: amount, rateBps: 0n })),
              0n
            );
          }),
      }),
    30_000
  );

  it.effect(
    "offers nothing when invalid utilization flows through a valid partial haircut curve",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0303_2007,
          runs: 100,
          gen: (t) => {
            const amount = BigInt(t.int(1, 1_000_000));
            const startBps = t.int(0, 9_999);
            const invalid: ReadonlyArray<unknown> = [
              ...NON_OBJECTS,
              { lp: -amount, reserved: amount },
              { lp: amount, reserved: -amount },
              { lp: -amount, reserved: -amount },
              { lp: Number(amount), reserved: amount },
              { lp: amount },
            ];
            return {
              args: Arr.getUnsafe(invalid, t.int(0, invalid.length - 1)),
              curve: {
                startBps,
                maxRateBps: t.int(0, Math.min(9_999, 10_000 - startBps)),
              },
              amount,
            };
          },
          prop: ({ args, curve, amount }) =>
            Effect.sync(() => {
              assert.isTrue(C.isValidHaircutCurve(curve));
              const offer = (utilization: bigint): bigint =>
                C.offeredBid({
                  fairBid: amount,
                  rateBps: C.haircutRateBps({ curve, utilization }),
                  available: amount,
                });
              assert.strictEqual(offer(C.utilizationBps(unchecked(args))), 0n);
              const full = C.utilizationBps({ lp: 0n, reserved: amount });
              assert.strictEqual(full, 10_000n);
              assert.isTrue(offer(full) > 0n);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", format(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses raw JSON pool numbers that are not exact canonical integer tokens",
    () =>
      checkTapeRuns({
        seed: 0x0303_2005,
        runs: INEXACT_TOKENS.length * INEXACT_KEYS.length,
        concurrency: 1,
        gen: (t, run) => ({
          input: genPoolScenario(t),
          token: Arr.getUnsafe(INEXACT_TOKENS, run % INEXACT_TOKENS.length),
          key: Arr.getUnsafe(
            INEXACT_KEYS,
            Math.floor(run / INEXACT_TOKENS.length)
          ),
        }),
        prop: ({ input, token, key }) =>
          Effect.sync(() => {
            const plain = Str.replaceAll(
              String.raw`\u0065`,
              "e"
            )(Str.replaceAll(String.raw`\u0042`, "B")(key));
            const raw = JSON.stringify({
              ...input,
              transitions: [],
              initialState: toRawPool(
                poolBase({ haircut: { startBps: 5000, maxRateBps: 5000 } })
              ),
            });
            const member = new RegExp(`"${plain}":\\d+`, "u");
            assert.match(raw, member);
            assert.isTrue(C.evaluateConservationOutflowJson(raw).accepted);
            const canonical = Str.replace(member, `"${key}" : 1`)(raw);
            assert.isTrue(
              C.evaluateConservationOutflowJson(canonical).accepted
            );
            const v = C.evaluateConservationOutflowJson(
              Str.replace(member, `"${key}" : ${token}`)(raw)
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );

  it.effect(
    "refuses malformed, duplicate-key, and excess-property JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0286_2004,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidScenario(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateConservationOutflowJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );
};
