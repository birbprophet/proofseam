import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  compareFixedPointTargets,
  compareFixedPointValues,
  EXACT_FIXED_POINT_TOLERANCE,
  fixedPointBounds,
  formatFixedPointReport,
  renderFixedPointBound,
  validateFixedPointTolerance,
} from "@proofseam/core/realize";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";

const TWO_53 = 1n << 53n;
const U64_MAX = (1n << 64n) - 1n;
const I64_MIN = -(1n << 63n);
const I64_MAX = (1n << 63n) - 1n;

it.effect(
  "enforces exact default and evaluates fixed-point deltas of 0, 1, and 2 units accurately beyond 2^53",
  () =>
    Effect.gen(function* () {
      assert.deepStrictEqual(EXACT_FIXED_POINT_TOLERANCE, { mode: "exact" });
      assert.strictEqual(
        renderFixedPointBound(EXACT_FIXED_POINT_TOLERANCE),
        "exact"
      );
      assert.strictEqual(
        renderFixedPointBound({
          mode: "fixed-unit",
          maxUnits: 1,
          scale: "10000",
          width: 64,
        }),
        "abs_diff_le 1 (scale=10000, u64)"
      );
      const invalidTwo = validateFixedPointTolerance({
        mode: "fixed-unit",
        maxUnits: 2 as 1,
      });
      assert.isTrue(Result.isFailure(invalidTwo));
      const verdict = yield* exhaustive({
        axes: {
          mode: ["exact", "tol0", "tol1"] as const,
          delta: [0n, 1n, 2n] as const,
          base: [10n, TWO_53, U64_MAX - 10n] as const,
        },
        prop: ({ mode, delta, base }) =>
          Effect.sync(() => {
            const tolerance =
              mode === "exact"
                ? EXACT_FIXED_POINT_TOLERANCE
                : {
                    mode: "fixed-unit" as const,
                    maxUnits: (mode === "tol0" ? 0 : 1) as 0 | 1,
                    width: 64 as const,
                  };
            const res = compareFixedPointValues({
              expected: { kind: "value", value: base },
              actual: { kind: "value", value: base + delta },
              tolerance,
            });
            const expectedOk =
              mode === "tol1" ? delta <= 1n : delta === 0n;
            assert.strictEqual(
              res.ok,
              expectedOk,
              `${mode} delta=${delta.toString()} base=${base.toString()}: ${res.message}`
            );
            assert.strictEqual(res.absDelta, delta.toString());
            assert.strictEqual(res.bound, renderFixedPointBound(tolerance));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "refuses wrong sign, wrap-around, and overflow even when tolerance is 1 unit",
  () =>
    Effect.gen(function* () {
      const traps = [
        {
          label: "sign-zero-neg-one",
          tolerance: {
            mode: "fixed-unit" as const,
            maxUnits: 1 as const,
            width: 64 as const,
            signed: true,
          },
          expected: { kind: "value" as const, value: 0n },
          actual: { kind: "value" as const, value: -1n },
          reason: "wrong-sign" as const,
        },
        {
          label: "sign-neg-one-pos-one",
          tolerance: {
            mode: "fixed-unit" as const,
            maxUnits: 1 as const,
            width: 64 as const,
            signed: true,
          },
          expected: { kind: "value" as const, value: -1n },
          actual: { kind: "value" as const, value: 1n },
          reason: "wrong-sign" as const,
        },
        {
          label: "u64-wrap-zero-max",
          tolerance: {
            mode: "fixed-unit" as const,
            maxUnits: 1 as const,
            width: 64 as const,
            signed: false,
          },
          expected: { kind: "value" as const, value: 0n },
          actual: { kind: "value" as const, value: U64_MAX },
          reason: "wrap-around" as const,
        },
        {
          label: "i64-wrap-min-max",
          tolerance: {
            mode: "fixed-unit" as const,
            maxUnits: 1 as const,
            width: 64 as const,
            signed: true,
          },
          expected: { kind: "value" as const, value: I64_MIN },
          actual: { kind: "value" as const, value: I64_MAX },
          reason: "wrap-around" as const,
        },
        {
          label: "u64-overflow-by-one",
          tolerance: {
            mode: "fixed-unit" as const,
            maxUnits: 1 as const,
            width: 64 as const,
            signed: false,
          },
          expected: { kind: "value" as const, value: U64_MAX },
          actual: { kind: "value" as const, value: U64_MAX + 1n },
          reason: "overflow" as const,
        },
        {
          label: "flagged-overflow-same-value",
          tolerance: {
            mode: "fixed-unit" as const,
            maxUnits: 1 as const,
            width: 64 as const,
            signed: false,
          },
          expected: { kind: "value" as const, value: 10n },
          actual: { kind: "value" as const, value: 10n, overflowed: true },
          reason: "overflow" as const,
        },
        {
          label: "kind-mismatch-none",
          tolerance: { mode: "fixed-unit" as const, maxUnits: 1 as const },
          expected: { kind: "value" as const, value: 0n },
          actual: { kind: "none" as const },
          reason: "kind-mismatch" as const,
        },
      ];
      const [uMin, uMax] = fixedPointBounds(64, false);
      assert.strictEqual(uMin, 0n);
      assert.strictEqual(uMax, U64_MAX);
      const verdict = yield* exhaustive({
        axes: { trap: traps },
        prop: ({ trap }) =>
          Effect.sync(() => {
            const res = compareFixedPointValues({
              expected: trap.expected,
              actual: trap.actual,
              tolerance: trap.tolerance,
            });
            assert.isFalse(res.ok, trap.label);
            assert.strictEqual(res.reason, trap.reason, trap.label);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "compares the same fixed-point inputs across lean, rust, wasm, and ts targets with bound recorded in the report",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x6640_0002,
        runs: 80,
        gen: (t) => ({
          base: TWO_53 + BigInt(t.int(1, 10_000)),
          drift: BigInt(t.int(0, 2)),
        }),
        prop: ({ base, drift }) =>
          Effect.sync(() => {
            const report = compareFixedPointTargets({
              name: "fixed_sqrt_q16",
              inputs: [base.toString()],
              tolerance: {
                mode: "fixed-unit",
                maxUnits: 1,
                scale: "65536",
                width: 64,
              },
              outputs: {
                lean: [{ kind: "value", value: base }],
                rust: [{ kind: "value", value: base + drift }],
                wasm: [{ kind: "value", value: base + drift }],
                ts: [{ kind: "value", value: base }],
              },
            });
            assert.strictEqual(report.ok, drift <= 1n);
            assert.strictEqual(
              report.bound,
              "abs_diff_le 1 (scale=65536, u64)"
            );
            assert.deepStrictEqual([...report.targets], [
              "lean",
              "rust",
              "wasm",
              "ts",
            ]);
            const rendered = formatFixedPointReport(report);
            assert.include(rendered, "abs_diff_le 1 (scale=65536, u64)");
            if (drift === 2n) assert.include(rendered, "exceeds-tolerance");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const missingTarget = compareFixedPointTargets({
        name: "single_target",
        inputs: ["1"],
        outputs: { rust: [{ kind: "value", value: 1n }] },
      });
      assert.isFalse(missingTarget.ok);
      assert.isDefined(missingTarget.refusal);
    })
);
