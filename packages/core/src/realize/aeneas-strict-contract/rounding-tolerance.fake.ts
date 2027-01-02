import { expect } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import {
  compareDeclaredTrace,
  expectedStatement,
  kernelVectorModule,
  MAX_ROUNDING_TOLERANCE_UNITS,
  readTraceDeclarations,
  validateRustFunctionSignature,
} from "@proofseam/core/realize";
import * as E from "effect/Effect";
import * as R from "effect/Result";

export const testRoundingTolerance = () =>
  E.gen(function* () {
    expect(MAX_ROUNDING_TOLERANCE_UNITS).toBe(1);
    const sigCases = [
      {
        label: "u64-tol-1",
        returnType: { kind: "scalar", scalar: "u64" },
        roundingTolerance: { maxUnits: 1, reason: "bps floor vs ceil" },
        ok: true,
      },
      {
        label: "i64-tol-1",
        returnType: { kind: "scalar", scalar: "i64" },
        roundingTolerance: { maxUnits: 1, reason: "fixed-point rounding" },
        ok: true,
      },
      {
        label: "bool-tol-1-refused",
        returnType: { kind: "scalar", scalar: "bool" },
        roundingTolerance: { maxUnits: 1, reason: "invalid bool tolerance" },
        ok: false,
      },
      {
        label: "option-tol-1-refused",
        returnType: {
          kind: "option",
          inner: { kind: "scalar", scalar: "u64" },
        },
        roundingTolerance: {
          maxUnits: 1,
          reason: "invalid option tolerance",
        },
        ok: false,
      },
      {
        label: "u64-tol-2-refused",
        returnType: { kind: "scalar", scalar: "u64" },
        roundingTolerance: { maxUnits: 2, reason: "exceeds bound" },
        ok: false,
      },
      {
        label: "u64-tol-0-refused",
        returnType: { kind: "scalar", scalar: "u64" },
        roundingTolerance: { maxUnits: 0, reason: "use exact omission" },
        ok: false,
      },
      {
        label: "u64-blank-reason-refused",
        returnType: { kind: "scalar", scalar: "u64" },
        roundingTolerance: { maxUnits: 1, reason: "   " },
        ok: false,
      },
    ] as const;
    const sigVerdict = yield* exhaustive({
      axes: { tc: sigCases },
      prop: ({ tc: { label, returnType, roundingTolerance, ok } }) =>
        E.sync(() => {
          const res = validateRustFunctionSignature({
            rustPath: "bps_mul",
            leanName: "Spec.bpsMul",
            params: [
              { name: "amount", type: { kind: "scalar", scalar: "u64" } },
              { name: "bps", type: { kind: "scalar", scalar: "u64" } },
            ],
            returnType,
            roundingTolerance,
          });
          expect(R.isSuccess(res), label).toBe(ok);
          if (R.isSuccess(res)) {
            const stmt = expectedStatement({
              sig: res.success,
              extracted: "demo.bps_mul",
            });
            expect(stmt).toContain("_root_.Int.natAbs");
            expect(stmt).toContain("≤ 1");
            const mod = kernelVectorModule({
              imports: ["Spec"],
              vectors: [
                {
                  leanName: "Spec.bpsMul",
                  renderedArgs: ["1000", "2500"],
                  renderedExpected: "250",
                  returnType: "Aeneas.Std.U64",
                  maxToleranceUnits: 1,
                },
              ],
            });
            expect(mod).toContain("≤ 1 := by decide");
          }
        }),
    });
    expect(sigVerdict._tag).toBe("Passed");

    const makeTraceToml = (
      type: "u64" | "i64",
      eps: string,
      faultVal: string,
      withFault = true
    ) => `[[trace-diff]]
name = "bps_seam"
reference = ["ref"]
candidate = ["port"]
rows = 2
timeout_ms = 5000
max_bytes = 65536
fields = [
  { name = "out", type = "${type}", comparator = "abs", epsilon = ${eps}, range = { min = "0", max = "100000" } }
]
must_hit = [{ name = "hit0", field = "out", value = "500" }]
${withFault ? `faults = [{ name = "drift2", field = "out", tick = 0, value = "${faultVal}" }]` : ""}
`;
    expect(
      R.isFailure(readTraceDeclarations(makeTraceToml("u64", "0.5", "505")))
    ).toBe(true);
    expect(
      R.isFailure(readTraceDeclarations(makeTraceToml("i64", "-1", "505")))
    ).toBe(true);
    expect(
      R.isFailure(
        readTraceDeclarations(makeTraceToml("u64", "1", "505", false))
      )
    ).toBe(true);

    const traceVerdict = yield* checkTape({
      seed: 0x664_0001,
      runs: 80,
      gen: (t) => ({
        type: t.pick(["u64", "i64"] as const) ?? "u64",
        base: t.int(10, 50_000),
        delta: t.int(-3, 3),
      }),
      prop: ({ type, base, delta }) =>
        E.sync(() => {
          const source = makeTraceToml(type, "1", "503");
          const decls = readTraceDeclarations(source);
          expect(R.isSuccess(decls)).toBe(true);
          const refLines = `${JSON.stringify({ tick: 0, state: { out: "500" } })}\n${JSON.stringify({ tick: 1, state: { out: String(base) } })}\n`;
          const portLines = `${JSON.stringify({ tick: 0, state: { out: "500" } })}\n${JSON.stringify({ tick: 1, state: { out: String(base + delta) } })}\n`;
          const cap = (text: string) => ({
            stdout: Buffer.from(text),
            exitCode: 0,
            elapsedMs: 1,
            timedOut: false,
            truncated: false,
          });
          const cmp = compareDeclaredTrace({
            source,
            name: "bps_seam",
            reference: cap(refLines),
            candidate: cap(portLines),
          });
          if (R.isFailure(cmp)) {
            expect.unreachable(JSON.stringify(cmp));
          } else {
            expect(cmp.success.verdict).toBe(
              Math.abs(delta) <= 1 ? "equivalent" : "diverged"
            );
            if (Math.abs(delta) <= 1) {
              expect(cmp.success.killed[0]?.detectedAbsoluteDifference).toBe(
                "3"
              );
            }
          }
        }),
    });
    expect(traceVerdict._tag, JSON.stringify(traceVerdict)).toBe("Passed");
  });
