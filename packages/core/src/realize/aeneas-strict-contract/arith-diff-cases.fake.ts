import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  evaluateArithDiff,
  extractCargoExampleExecutable,
  formatArithDiffRustInput,
  maxForWidth,
  parseFramedArithDiffRows,
  parseRustArithDiffRows,
  renderLeanArithDiffScript,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/String";

export const testArithDiffAndParsers = () =>
  E.gen(function* () {
    const max64 = maxForWidth(64);
    expect(max64).toBe((1n << 64n) - 1n);
    const vectors = [
      {
        op: "add" as const,
        mode: "sat" as const,
        width: 64 as const,
        a: String(max64),
        b: "1",
      },
      {
        op: "sub" as const,
        mode: "chk" as const,
        width: 64 as const,
        a: "0",
        b: "1",
      },
      {
        op: "div" as const,
        mode: "chk" as const,
        width: 64 as const,
        a: "7",
        b: "0",
      },
      {
        op: "bps_floor" as const,
        mode: "chk" as const,
        width: 64 as const,
        a: "999",
        b: "5000",
      },
    ];
    expect(formatArithDiffRustInput(vectors)).toContain(
      `add sat 64 ${String(max64)} 1`
    );
    expect(
      renderLeanArithDiffScript({
        arithLeanSource: "",
        vectors,
        leanSemantic: "unbounded-nat",
        nonce: "nn",
      })
    ).toContain("DIFF:nn:");

    const ovf = evaluateArithDiff({
      vectors,
      leanRows: [String(max64 + 1n), "0", "0", "500"],
      rustRows: [String(max64), "none", "none", "499"],
      toleranceUnits: 1,
    });
    expect(ovf.ok).toBe(false);
    expect(ovf.overflowDivergences).toBe(1);
    expect(ovf.matchedVectors).toBe(1);
    expect(A.map(ovf.mismatches, (m) => m.kind)).toStrictEqual([
      "overflow-nat-vs-u64",
      "underflow-nat-vs-u64",
      "div-by-zero-mismatch",
    ]);

    const tolVerdict = yield* checkTape({
      seed: 0x664_0002,
      runs: 100,
      gen: (t) => ({
        base: t.int(10, 100_000),
        diff: t.int(-3, 3),
        tol: t.int(0, 1),
      }),
      prop: ({ base, diff, tol }) =>
        E.sync(() => {
          const rep = evaluateArithDiff({
            vectors: [
              {
                op: "bps_floor",
                mode: "chk",
                width: 64,
                a: String(base),
                b: "5000",
              },
            ],
            leanRows: [String(base + diff)],
            rustRows: [String(base)],
            toleranceUnits: tol,
          });
          const within = Math.abs(diff) <= tol;
          expect(rep.ok).toBe(within);
          if (!within)
            expect(rep.mismatches[0]?.kind).toBe(
              tol > 0 ? "tolerance-exceeded" : "value-mismatch"
            );
        }),
    });
    expect(tolVerdict._tag).toBe("Passed");

    expect(
      evaluateArithDiff({
        vectors,
        leanRows: ["0", "0", "0", "0"],
        rustRows: ["0", "0", "0", "0"],
        toleranceUnits: 2,
      }).ok
    ).toBe(false);
    expect(
      evaluateArithDiff({
        vectors: [],
        leanRows: [],
        rustRows: [],
      }).ok
    ).toBe(false);

    const twoBitVec = [
      {
        op: "add" as const,
        mode: "sat" as const,
        width: 2 as const,
        a: "1",
        b: "2",
      },
    ];
    const rustOobTol = evaluateArithDiff({
      vectors: twoBitVec,
      leanRows: ["3"],
      rustRows: ["4"],
      toleranceUnits: 1,
    });
    expect(rustOobTol.ok).toBe(false);
    expect(rustOobTol.matchedVectors).toBe(0);
    expect(rustOobTol.overflowDivergences).toBe(1);
    expect(rustOobTol.mismatches[0]).toMatchObject({
      kind: "overflow-nat-vs-u64",
      leanValue: "3",
      rustValue: "4",
      delta: "1",
    });
    const bothOobExact = evaluateArithDiff({
      vectors: twoBitVec,
      leanRows: ["4"],
      rustRows: ["4"],
      toleranceUnits: 0,
    });
    expect(bothOobExact.ok).toBe(false);
    expect(bothOobExact.matchedVectors).toBe(0);
    expect(bothOobExact.overflowDivergences).toBe(1);
    expect(bothOobExact.mismatches[0]).toMatchObject({
      kind: "overflow-nat-vs-u64",
      leanValue: "4",
      rustValue: "4",
      delta: "0",
    });
    const fourBitOob = evaluateArithDiff({
      vectors: [
        {
          op: "add",
          mode: "sat",
          width: 4,
          a: "15",
          b: "0",
        },
      ],
      leanRows: ["15"],
      rustRows: ["16"],
      toleranceUnits: 1,
    });
    expect(fourBitOob.ok).toBe(false);
    expect(fourBitOob.overflowDivergences).toBe(1);
    const u64RustOob = evaluateArithDiff({
      vectors: [
        {
          op: "add",
          mode: "sat",
          width: 64,
          a: String(max64),
          b: "0",
        },
      ],
      leanRows: [String(max64)],
      rustRows: [String(max64 + 1n)],
      toleranceUnits: 1,
    });
    expect(u64RustOob.ok).toBe(false);
    expect(u64RustOob.overflowDivergences).toBe(1);
    const twoBitInRangeTol = evaluateArithDiff({
      vectors: twoBitVec,
      leanRows: ["2"],
      rustRows: ["3"],
      toleranceUnits: 1,
    });
    expect(twoBitInRangeTol.ok).toBe(true);
    expect(twoBitInRangeTol.matchedVectors).toBe(1);

    const libArt = JSON.stringify({
      reason: "compiler-artifact",
      target: { name: "proofseam_core", kind: ["lib"] },
      executable: null,
    });
    const customTripleExe =
      "/repo/rust/target/x86_64-unknown-linux-musl/debug/examples/arith_eval";
    const exArt = JSON.stringify({
      reason: "compiler-artifact",
      target: { name: "arith_eval", kind: ["example"] },
      executable: customTripleExe,
    });
    const finishedOk = JSON.stringify({
      reason: "build-finished",
      success: true,
    });
    const cargoOk = extractCargoExampleExecutable({
      result: {
        code: 0,
        stdout: `${libArt}\n${exArt}\n${finishedOk}\n`,
        stderr: "",
      },
      exampleName: "arith_eval",
    });
    expect(R.isSuccess(cargoOk)).toBe(true);
    if (R.isSuccess(cargoOk)) expect(cargoOk.success).toBe(customTripleExe);

    const badCargoCases = [
      {
        label: "zero-matching-example-artifacts",
        stdout: `${libArt}\n${finishedOk}\n`,
        stderr: "",
      },
      {
        label: "wrong-target-kind-bin",
        stdout: `${JSON.stringify({
          reason: "compiler-artifact",
          target: { name: "arith_eval", kind: ["bin"] },
          executable: customTripleExe,
        })}\n${finishedOk}\n`,
        stderr: "",
      },
      {
        label: "duplicate-matching-example-artifacts",
        stdout: `${exArt}\n${exArt}\n${finishedOk}\n`,
        stderr: "",
      },
      {
        label: "null-executable-on-example",
        stdout: `${JSON.stringify({
          reason: "compiler-artifact",
          target: { name: "arith_eval", kind: ["example"] },
          executable: null,
        })}\n${finishedOk}\n`,
        stderr: "",
      },
      {
        label: "compiler-warning-json-message",
        stdout: `${JSON.stringify({
          reason: "compiler-message",
          message: { level: "warning", rendered: "warning: unused" },
        })}\n${exArt}\n${finishedOk}\n`,
        stderr: "",
      },
      {
        label: "missing-build-finished",
        stdout: `${exArt}\n`,
        stderr: "",
      },
      {
        label: "build-finished-false",
        stdout: `${exArt}\n${JSON.stringify({
          reason: "build-finished",
          success: false,
        })}\n`,
        stderr: "",
      },
      {
        label: "stderr-warning",
        stdout: `${exArt}\n${finishedOk}\n`,
        stderr: "warning: unused profile\n",
      },
      {
        label: "invalid-json-line",
        stdout: `not-json\n${finishedOk}\n`,
        stderr: "",
      },
    ] as const;
    for (const tc of badCargoCases) {
      const res = extractCargoExampleExecutable({
        result: { code: 0, stdout: tc.stdout, stderr: tc.stderr },
        exampleName: "arith_eval",
      });
      expect(R.isFailure(res), tc.label).toBe(true);
    }

    expect(
      R.isSuccess(
        parseRustArithDiffRows({
          result: { code: 0, stdout: "1\nnone\npanic\n", stderr: "" },
          expectedCount: 3,
        })
      )
    ).toBe(true);
    expect(
      R.isFailure(
        parseRustArithDiffRows({
          result: { code: 0, stdout: "1\nbad\n", stderr: "" },
          expectedCount: 2,
        })
      )
    ).toBe(true);
    expect(
      R.isSuccess(
        parseFramedArithDiffRows({
          result: {
            code: 0,
            stdout: "DIFF:xy:0:42\nDIFF_DONE:xy:1\n",
            stderr: "",
          },
          nonce: "xy",
          expectedCount: 1,
        })
      )
    ).toBe(true);
    expect(
      R.isFailure(
        parseFramedArithDiffRows({
          result: {
            code: 0,
            stdout: "warning: oops\nDIFF:xy:0:42\nDIFF_DONE:xy:1\n",
            stderr: "",
          },
          nonce: "xy",
          expectedCount: 1,
        })
      )
    ).toBe(true);
    expect(
      R.isFailure(
        parseFramedArithDiffRows({
          result: {
            code: 0,
            stdout: S.replace("xy", "zz")("DIFF:xy:0:42\nDIFF_DONE:xy:1\n"),
            stderr: "",
          },
          nonce: "xy",
          expectedCount: 1,
        })
      )
    ).toBe(true);
  });
