import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

it.effect(
  "rejects any warning, hole, zero-kill, count mismatch, or non-zero exit in Assay output parsing",
  () =>
    Effect.gen(function* () {
      assert.isFalse(V.assayGatePassed([]));
      const warnKinds = [
        "unused variable `x`",
        "declaration uses deprecated constant",
        "linter.unusedVariables: unused",
        "no broken version was killed",
        "custom elaborator diagnostic",
      ] as const;
      const verdict = yield* checkTape({
        seed: 0xa55a_2002,
        runs: 200,
        gen: (t) => {
          const clean = t.int(0, 1) === 1;
          return {
            killed: clean ? t.int(1, 12) : t.int(0, 12),
            holes: clean ? 0 : t.int(0, 3),
            untested: clean ? 0 : t.int(0, 3),
            equivalent: t.int(0, 3),
            timedOut: clean ? 0 : t.int(0, 2),
            stillborn: t.int(0, 2),
            hasWarn: t.int(0, 1) === 1,
            warnText: t.pick(warnKinds) ?? warnKinds[0],
            extraTotal: clean ? 0 : t.int(0, 2),
          };
        },
        prop: (c) =>
          Effect.sync(() => {
            const sum =
              c.killed +
              c.holes +
              c.untested +
              c.equivalent +
              c.timedOut +
              c.stillborn;
            const total = sum + c.extraTotal;
            const lines: Array<string> = [];
            if (c.hasWarn)
              lines.push(`AssayProbe_0.lean:5:0: warning: ${c.warnText}`);
            if (c.holes > 0)
              lines.push("AssayProbe_0.lean:6:0: error: hole: branch swap");
            lines.push(
              `${String(total)} mutants: ${String(c.killed)} killed, ${String(c.holes)} holes, ${String(c.untested)} untested, ${String(c.equivalent)} equivalent, ${String(c.timedOut)} timed out, ${String(c.stillborn)} stillborn`
            );
            const report = V.parseAssayOutput({
              target: "emit",
              output: Arr.join(lines, "\n"),
            });
            const shouldBeSound =
              c.extraTotal === 0 &&
              total > 0 &&
              c.killed > 0 &&
              c.holes === 0 &&
              c.untested === 0 &&
              c.timedOut === 0 &&
              !c.hasWarn;
            assert.strictEqual(report.verdict === "sound", shouldBeSound);
            assert.strictEqual(V.assayGatePassed([report]), shouldBeSound);
            if (c.hasWarn) {
              assert.isAbove(report.warnings.length, 0);
              assert.isTrue(
                Arr.some(report.warnings, (w) => Str.includes(c.warnText)(w))
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
