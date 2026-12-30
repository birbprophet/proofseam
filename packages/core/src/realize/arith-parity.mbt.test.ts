import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  ARITH_MODES,
  ARITH_OPS,
  arityOfArithOp,
  buildSmallWidthExhaustiveCases,
  buildU64ArithCases,
  compareArithParity,
  evalBoundedArith,
  evalUnboundedLeanNat,
  formatArithInputLine,
  formatArithOutcome,
  parseArithOutcome,
  renderArithLeanScript,
  u64RequiredLimits,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";

const U64_MAX = (1n << 64n) - 1n;
const TWO_53 = 1n << 53n;

it.effect(
  "covers exhaustive small widths and detects every unbounded Nat vs bounded Rust arithmetic divergence",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { op: ARITH_OPS, mode: ARITH_MODES },
        prop: ({ op, mode }) =>
          Effect.sync(() => {
            const width: 2 | 4 = op === "mix" ? 2 : 4;
            const cases = buildSmallWidthExhaustiveCases({ width, op, mode });
            const expectedCount = op === "mix" ? 64 : 256;
            assert.strictEqual(cases.length, expectedCount);
            const bounded = Arr.map(cases, (c) =>
              formatArithOutcome(
                evalBoundedArith({ mode, width, op, args: c.args })
              )
            );
            const decl = {
              name: `${mode}_u${String(width)}_${op}`,
              width,
              op,
              expectedMode: mode,
              minCases: expectedCount,
              requiredLimits: [0n, 1n, width === 2 ? 3n : 15n],
              exhaustive: true,
            };
            const eq = compareArithParity({
              declaration: decl,
              cases,
              leanOutputs: bounded,
              rustOutputs: bounded,
            });
            assert.strictEqual(eq.status, "equivalent", JSON.stringify(eq));
            const unbounded = Arr.map(cases, (c) => {
              const out = evalUnboundedLeanNat({ op, args: c.args });
              assert.isDefined(out);
              return formatArithOutcome(out);
            });
            const diff = compareArithParity({
              declaration: decl,
              cases,
              leanOutputs: unbounded,
              rustOutputs: bounded,
            });
            const shouldDiverge =
              !(op === "shr" && mode === "sat") &&
              !(op === "sub" && mode === "sat");
            if (shouldDiverge) {
              assert.strictEqual(diff.status, "diverged", decl.name);
            } else {
              assert.strictEqual(diff.status, "equivalent", decl.name);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "preserves exact u64 integer precision beyond 2^53 and reports the smallest failing input",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { op: ARITH_OPS, mode: ARITH_MODES },
        prop: ({ op, mode }) =>
          Effect.sync(() => {
            const limits = u64RequiredLimits(op);
            const cases = buildU64ArithCases({
              op,
              mode,
              seed: 0x6640_0003n,
              randomRuns: 32,
            });
            assert.isTrue(cases.length >= 60, `${op}/${mode}`);
            const line0 = formatArithInputLine(
              cases[0] ?? { op, width: 64, mode, args: [0n, 0n] }
            );
            assert.include(line0, `${mode} 64 ${op} `);
            const rustOut = Arr.map(cases, (c) =>
              formatArithOutcome(
                evalBoundedArith({ mode, width: 64, op, args: c.args })
              )
            );
            const leanScript = renderArithLeanScript({ cases });
            assert.include(leanScript, "#eval");
            const decl = {
              name: `${mode}_u64_${op}`,
              width: 64 as const,
              op,
              expectedMode: mode,
              minCases: cases.length,
              requiredLimits: limits,
            };
            const eq = compareArithParity({
              declaration: decl,
              cases,
              leanOutputs: rustOut,
              rustOutputs: rustOut,
            });
            assert.strictEqual(eq.status, "equivalent", JSON.stringify(eq));
            const sumExact = evalUnboundedLeanNat({
              op: "add",
              args: [TWO_53, 1n],
            });
            assert.deepStrictEqual(sumExact, {
              kind: "val",
              value: TWO_53 + 1n,
            });
            const parsed = parseArithOutcome(`val ${(TWO_53 + 1n).toString()}`);
            assert.deepStrictEqual(parsed, { kind: "val", value: TWO_53 + 1n });
            const overExact = evalUnboundedLeanNat({
              op: "add",
              args: [U64_MAX, 1n],
            });
            assert.deepStrictEqual(overExact, {
              kind: "val",
              value: U64_MAX + 1n,
            });
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const addCases = buildU64ArithCases({
        op: "add",
        mode: "wrap",
        seed: 7n,
        randomRuns: 8,
      });
      const leanOuts = Arr.map(addCases, (c) =>
        formatArithOutcome(
          evalUnboundedLeanNat({ op: "add", args: c.args }) ?? { kind: "none" }
        )
      );
      const rustOuts = Arr.map(addCases, (c) =>
        formatArithOutcome(
          evalBoundedArith({ mode: "wrap", width: 64, op: "add", args: c.args })
        )
      );
      const diff = compareArithParity({
        declaration: {
          name: "wrap_u64_add",
          width: 64,
          op: "add",
          expectedMode: "wrap",
          minCases: addCases.length,
          requiredLimits: u64RequiredLimits("add"),
        },
        cases: addCases,
        leanOutputs: leanOuts,
        rustOutputs: rustOuts,
      });
      assert.strictEqual(diff.status, "diverged");
      if (diff.status === "diverged") {
        const [a = 0n, b = 0n] = Arr.map(diff.smallestFailure.args, BigInt);
        assert.strictEqual(a + b, U64_MAX + 1n);
        assert.strictEqual(diff.smallestFailure.rust, "val 0");
      }
    })
);

it.effect(
  "refuses too few cases, unreached limits, incomplete exhaustive coverage, and malformed outputs",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x6640_0033,
        runs: 60,
        gen: (t) => ({
          kind:
            t.pick([
              "insufficient",
              "missingLimit",
              "missingPair",
              "unsupportedExhaustive",
              "shortOutput",
              "badOutput",
            ]) ?? "insufficient",
          op:
            t.pick(["add", "sub", "mul", "div", "shl", "shr"] as const) ??
            "add",
        }),
        prop: ({ kind, op }) =>
          Effect.sync(() => {
            assert.strictEqual(arityOfArithOp(op), 2);
            const full = buildSmallWidthExhaustiveCases({
              width: 2,
              op,
              mode: "wrap",
            });
            const outs = Arr.map(full, (c) =>
              formatArithOutcome(
                evalBoundedArith({ mode: "wrap", width: 2, op, args: c.args })
              )
            );
            const baseDecl = {
              name: "check",
              width: 2 as const,
              op,
              expectedMode: "wrap" as const,
              minCases: 16,
              requiredLimits: [0n, 1n, 2n, 3n],
              exhaustive: true,
            };
            if (kind === "insufficient") {
              const r = compareArithParity({
                declaration: baseDecl,
                cases: Arr.take(full, 15),
                leanOutputs: Arr.take(outs, 15),
                rustOutputs: Arr.take(outs, 15),
              });
              assert.strictEqual(r.status, "refused");
              if (r.status === "refused")
                assert.strictEqual(r.code, "insufficient-cases");
            } else if (kind === "missingLimit") {
              const noThree = Arr.filter(
                full,
                (c) => !Arr.contains(c.args, 3n)
              );
              const noThreeOut = Arr.map(noThree, (c) =>
                formatArithOutcome(
                  evalBoundedArith({ mode: "wrap", width: 2, op, args: c.args })
                )
              );
              const r = compareArithParity({
                declaration: { ...baseDecl, minCases: 1 },
                cases: noThree,
                leanOutputs: noThreeOut,
                rustOutputs: noThreeOut,
              });
              assert.strictEqual(r.status, "refused");
              if (r.status === "refused")
                assert.strictEqual(r.code, "limits-not-reached");
            } else if (kind === "missingPair") {
              const replacement = full[1];
              assert.isDefined(replacement);
              const dup = [...Arr.drop(full, 1), replacement];
              const dupOut = Arr.map(dup, (c) =>
                formatArithOutcome(
                  evalBoundedArith({ mode: "wrap", width: 2, op, args: c.args })
                )
              );
              const r = compareArithParity({
                declaration: baseDecl,
                cases: dup,
                leanOutputs: dupOut,
                rustOutputs: dupOut,
              });
              assert.strictEqual(r.status, "refused");
              if (r.status === "refused")
                assert.strictEqual(r.code, "incomplete-exhaustive-coverage");
            } else if (kind === "unsupportedExhaustive") {
              const r = compareArithParity({
                declaration: {
                  ...baseDecl,
                  width: 64,
                  minCases: 1,
                  requiredLimits: [0n],
                },
                cases: [{ op, width: 64, mode: "wrap", args: [0n, 0n] }],
                leanOutputs: ["val 0"],
                rustOutputs: ["val 0"],
              });
              assert.strictEqual(r.status, "refused");
              if (r.status === "refused")
                assert.strictEqual(r.code, "invalid-declaration");
            } else if (kind === "shortOutput") {
              const r = compareArithParity({
                declaration: baseDecl,
                cases: full,
                leanOutputs: Arr.take(outs, 15),
                rustOutputs: outs,
              });
              assert.strictEqual(r.status, "refused");
              if (r.status === "refused")
                assert.strictEqual(r.code, "malformed-output");
            } else {
              const bad = [...outs];
              bad[0] = "val -1";
              const r = compareArithParity({
                declaration: baseDecl,
                cases: full,
                leanOutputs: bad,
                rustOutputs: outs,
              });
              assert.strictEqual(r.status, "refused");
              if (r.status === "refused")
                assert.strictEqual(r.code, "malformed-output");
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
