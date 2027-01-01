import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { collectDiagnostics } from "../dx.ts";
import { parseSourceSync } from "../js-parse.ts";
import * as W from "../obligation-tautology.ts";
import { isRecord, UNRESOLVED } from "./shared.fake.ts";

export const assertBudgetCrashRecovery = ({
  buildBudgetProgram,
  expectedMessage,
}: {
  readonly buildBudgetProgram: (depth: number, padLines: number) => string;
  readonly expectedMessage: (steps: number, limit: number) => string;
}) => {
  const run = () => {
    const verify = () => {
      const baseSource = buildBudgetProgram(4, 2);
      const zeroBudget = W.detectTautologicalObligations({
        filename: "zero.mbt.test.ts",
        source: baseSource,
        workLimit: 0,
      });
      assert.strictEqual(zeroBudget.length, 1);
      const zeroFinding = zeroBudget[0];
      assert.isDefined(zeroFinding);
      assert.strictEqual(zeroFinding.kind, "unresolved");
      assert.strictEqual(zeroFinding.offset, 0);
      assert.isDefined(zeroFinding.budget);
      assert.strictEqual(zeroFinding.budget.workLimit, 0);
      assert.strictEqual(zeroFinding.budget.steps, 1);
      const zeroDiags = collectDiagnostics({
        filename: "zero.mbt.test.ts",
        source: baseSource,
        obligationWorkLimit: 0,
      });
      assert.strictEqual(zeroDiags.length, 1);
      assert.strictEqual(zeroDiags[0]?.code, UNRESOLVED);
      assert.strictEqual(zeroDiags[0]?.line, 1);
      assert.strictEqual(zeroDiags[0]?.severity, "error");
      assert.strictEqual(zeroDiags[0]?.message, expectedMessage(1, 0));

      const nanFindings = W.detectTautologicalObligations({
        filename: "nan.mbt.test.ts",
        source: baseSource,
        workLimit: Number.NaN,
      });
      assert.deepStrictEqual(nanFindings, [
        { kind: "unresolved", offset: 0, refusal: true },
      ]);

      const parseErrSource = "checkTape({ gen: (t) => 1, prop: (x) => {";
      const parseFindings = W.detectTautologicalObligations({
        filename: "parse.mbt.test.ts",
        source: parseErrSource,
      });
      assert.deepStrictEqual(parseFindings, [
        { kind: "unresolved", offset: 0 },
      ]);
      const parseDiags = collectDiagnostics({
        filename: "parse.mbt.test.ts",
        source: parseErrSource,
      });
      assert.strictEqual(parseDiags.length, 1);
      assert.strictEqual(parseDiags[0]?.code, UNRESOLVED);
      assert.strictEqual(parseDiags[0]?.line, 1);
      assert.strictEqual(parseDiags[0]?.message, "Unresolved proof obligation");
      assert.notInclude(parseDiags[0]?.message ?? "", "work-limit");
      assert.notInclude(parseDiags[0]?.message ?? "", "budget");

      const recipe = Option.getOrUndefined(C.explainDiagnostic(UNRESOLVED));
      assert.isDefined(recipe);
      assert.include(recipe.summary, "work-limit budget");

      const crashSource =
        "checkTape({ gen: () => 1, prop: (x) => assert(x === 1) });";
      const prefix =
        'import { assert } from "vitest";\ncheckTape({ gen: () => 1, prop: (x) => assert(x === x) });\n';
      const makeCrashingParsed = (throwOn: number, source = crashSource) => {
        const realParsed = parseSourceSync({
          filename: "crash.mbt.test.ts",
          source,
        });
        const body = realParsed.program["body"];
        if (!Arr.isArray(body)) throw new Error("expected body array");
        const stmt: unknown = body.at(-1);
        if (
          typeof stmt !== "object" ||
          stmt === null ||
          !("expression" in stmt)
        )
          throw new Error("expected statement object");
        const expr: unknown = stmt.expression;
        if (typeof expr !== "object" || expr === null || !("arguments" in expr))
          throw new Error("expected call expression object");
        const args: unknown = expr.arguments;
        let reads = 0;
        let threw = false;
        Object.defineProperty(expr, "arguments", {
          configurable: true,
          enumerable: true,
          get: () => {
            reads += 1;
            if (throwOn === 0 || reads === throwOn) {
              threw = true;
              throw new Error("synthetic analyzer crash");
            }
            return args;
          },
        });
        return { parsed: realParsed, didThrow: () => threw };
      };
      const crashCase = makeCrashingParsed(7);
      const crashFindings = W.analyzeObligations({
        parsed: crashCase.parsed,
        source: crashSource,
        workLimit: 100_000,
      });
      assert.isTrue(crashCase.didThrow());
      assert.deepStrictEqual(crashFindings, [
        { kind: "unresolved", offset: 0, refusal: true },
      ]);

      const completed = { kind: "constant-obligation", offset: 79 } as const;
      const filename = "crash.mbt.test.ts";
      assert.deepStrictEqual(
        W.detectTautologicalObligations({
          filename,
          source: prefix,
          workLimit: 100,
        }),
        [completed]
      );
      assert.deepStrictEqual(
        W.detectTautologicalObligations({
          filename,
          source: prefix + Str.repeat(100)("void 0;"),
          workLimit: 100,
        }),
        [
          {
            kind: "unresolved",
            offset: 0,
            budget: { steps: 101, workLimit: 100 },
          },
          completed,
        ]
      );
      const manifest = C.makeBaselineManifest([
        { file: filename, codes: [UNRESOLVED] },
      ]);
      if (Result.isFailure(manifest)) throw manifest.failure;
      const nested =
        "checkTape(" + Str.repeat(100000)("(") + "1" + Str.repeat(100001)(")");
      for (const input of [
        {
          label: "nan-work-limit",
          source: prefix,
          obligationWorkLimit: Number.NaN,
        },
        { label: "nested-parens", source: nested },
        { label: "syntax-error", source: "checkTape({" },
      ]) {
        const { label, ...diagInput } = input;
        const findings = collectDiagnostics({ filename, ...diagInput });
        const syntax = input.source === "checkTape({";
        assert.strictEqual(findings.length, 1, label);
        assert.strictEqual(findings[0]?.code, UNRESOLVED, label);
        assert.strictEqual(
          findings[0]?.message,
          "Unresolved proof obligation",
          label
        );
        const ratchet = C.ratchetBaseline({
          baseline: manifest.success,
          findings,
        });
        assert.strictEqual(ratchet.ok, syntax, label);
        assert.deepStrictEqual(
          ratchet.regressions,
          syntax ? [] : findings,
          label
        );
      }
      for (const workLimit of [
        0,
        -1,
        Number.NEGATIVE_INFINITY,
        Number.POSITIVE_INFINITY,
      ]) {
        assert.deepStrictEqual(
          W.detectTautologicalObligations({
            filename,
            source: prefix,
            workLimit,
          }),
          workLimit > 0
            ? [completed]
            : [
                {
                  kind: "unresolved",
                  offset: 0,
                  budget: { steps: 1, workLimit },
                },
              ]
        );
      }
      for (const separator of ["\n", "\r", "\r\n", "\u2028", "\u2029"]) {
        const call =
          "checkTape({ gen: () => 1, prop: (x) => assert(x === x) });";
        const source = Arr.join(
          [
            'import { assert } from "vitest";',
            call,
            call,
            Str.repeat(200)("void 0;"),
          ],
          separator
        );
        const findings = collectDiagnostics({
          filename,
          source,
          obligationWorkLimit: 150,
        });
        assert.deepStrictEqual(
          Arr.map(findings, (f) => [f.code, f.line]),
          [
            [UNRESOLVED, 1],
            ["PROOFSEAM_VACUOUS_OBLIGATION", 2],
            ["PROOFSEAM_VACUOUS_OBLIGATION", 3],
          ]
        );
        assert.include(findings[0]?.message, "151 steps used, limit 150");
      }
      const interrupted = 'eval("1");\n' + crashSource;
      const repeated = makeCrashingParsed(0, interrupted);
      const partial = collectDiagnostics({
        filename,
        source: interrupted,
        parsed: repeated.parsed,
      });
      assert.isTrue(repeated.didThrow());
      assert.deepStrictEqual(
        Arr.map(partial, (f) => [f.code, f.line, f.refusal]),
        [
          ["PROOFSEAM_UNSAFE_CODE", 1, undefined],
          [UNRESOLVED, 1, true],
        ]
      );
      const flatSource = 'eval("1");\n' + prefix + "1+1;";
      const makeDeepBinaryParsed = (depth: number) => {
        const realParsed = parseSourceSync({ filename, source: flatSource });
        const body = realParsed.program["body"];
        if (!Arr.isArray(body)) throw new Error("expected body array");
        const stmt: unknown = body.at(-1);
        if (!isRecord(stmt) || !("expression" in stmt))
          throw new Error("expected statement object");
        const expr = stmt["expression"];
        if (!isRecord(expr) || !("left" in expr) || !("right" in expr))
          throw new Error("expected binary expression object");
        const right = expr["right"];
        if (!isRecord(right)) throw new Error("expected right literal object");
        let node = { ...expr };
        for (let i = 1; i < depth; i += 1) {
          const next = { ...expr };
          next["left"] = node;
          next["right"] = { ...right };
          node = next;
        }
        stmt["expression"] = node;
        return realParsed;
      };
      const flatParsed = makeDeepBinaryParsed(200_000);
      for (const mathPaths of [[], [filename]]) {
        const label =
          mathPaths.length > 0 ? "deep-binary:math" : "deep-binary:plain";
        const findings = collectDiagnostics({
          filename,
          source: flatSource,
          parsed: flatParsed,
          mathPaths,
        });
        assert.strictEqual(
          Arr.filter(
            findings,
            (f) => f.code === UNRESOLVED && f.refusal === true
          ).length,
          1,
          label
        );
        assert.isTrue(
          Arr.some(
            findings,
            (f) => f.code === "PROOFSEAM_UNSAFE_CODE" && f.line === 1
          ),
          label
        );
        assert.strictEqual(
          Arr.some(findings, (f) => f.code === "PROOFSEAM_ANALYZER_REFUSAL"),
          mathPaths.length > 0,
          label
        );
      }
      const calls =
        prefix +
        Str.repeat(2)(
          "checkTape({ gen: () => 1, prop: (x) => assert(x === x) });\n"
        ) +
        Str.repeat(500)("void 0;");
      const report = () =>
        collectDiagnostics({
          filename,
          source: calls,
          obligationWorkLimit: 200,
        });
      const intact = report();
      assert.deepStrictEqual(
        Arr.map(intact, (f) => f.line),
        [1, 2, 3, 4]
      );
      assert.isDefined(intact[0]);
      assert.include(intact[0].message, "work-limit budget exhausted");
      const registry = C.DIAGNOSTIC_REGISTRY;
      const get = registry.get.bind(registry);
      for (const failAt of [1, 2, 3]) {
        let reads = 0;
        Object.defineProperty(registry, "get", {
          configurable: true,
          value: (code: C.ProofseamDiagnosticCode) => {
            reads += 1;
            if (reads === failAt) throw new Error("synthetic lookup failure");
            return get(code);
          },
        });
        try {
          const degraded = report();
          assert.strictEqual(reads, 3);
          assert.deepStrictEqual(degraded, [
            intact[0],
            {
              code: UNRESOLVED,
              file: filename,
              severity: "error",
              line: 1,
              refusal: true,
              message: "Unresolved proof obligation",
            },
            ...Arr.map(Arr.drop(intact, 1), (finding, i) =>
              i + 1 === failAt
                ? { ...finding, message: "Diagnostic description unavailable" }
                : finding
            ),
          ]);
        } finally {
          Reflect.deleteProperty(registry, "get");
        }
      }
      const late = makeCrashingParsed(7, prefix + crashSource);
      assert.deepStrictEqual(
        W.analyzeObligations({
          parsed: late.parsed,
          source: prefix + crashSource,
        }),
        [{ kind: "unresolved", offset: 0, refusal: true }, completed]
      );
      assert.isTrue(late.didThrow());
      const scanFault = makeCrashingParsed(1);
      const ordinary = collectDiagnostics({ filename, source: crashSource });
      assert.deepStrictEqual(
        collectDiagnostics({
          filename,
          source: crashSource,
          parsed: scanFault.parsed,
        }),
        [
          {
            code: UNRESOLVED,
            file: filename,
            severity: "error",
            line: 1,
            refusal: true,
            message: "Unresolved proof obligation",
          },
          ...ordinary,
        ]
      );
      assert.isTrue(scanFault.didThrow());
      for (const read of [2, 7, 8]) {
        const dxCrash = makeCrashingParsed(read);
        const crashDiags = collectDiagnostics({
          filename: "crash.mbt.test.ts",
          source: crashSource,
          parsed: dxCrash.parsed,
          obligationWorkLimit: 100_000,
        });
        assert.isTrue(dxCrash.didThrow());
        assert.strictEqual(crashDiags.length, 1);
        assert.strictEqual(crashDiags[0]?.code, UNRESOLVED);
        assert.strictEqual(crashDiags[0]?.line, 1);
        assert.strictEqual(
          crashDiags[0]?.message,
          "Unresolved proof obligation"
        );
        assert.notInclude(crashDiags[0]?.message ?? "", "work-limit");
        assert.notInclude(crashDiags[0]?.message ?? "", "budget");
        assert.strictEqual(crashDiags[0]?.severity, "error");
        assert.isFalse(Arr.some(crashDiags, C.isBaselinable));
      }
    };
    verify();
  };
  run();
};
