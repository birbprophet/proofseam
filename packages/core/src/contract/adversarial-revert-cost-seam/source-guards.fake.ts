import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { assertValidVerdict, codesOf, SOUND_INPUT } from "./fixtures.fake.ts";

it.effect(
  "verifies source guard symbols lexically across Rust, TypeScript, Wasm, and FFI",
  () =>
    Effect.gen(function* () {
      const sourceCases = {
        tsRealCall: {
          target: "ts" as const,
          content: "const x = a / b; debit_revert();",
          expected: true,
        },
        tsRegexFake: {
          target: "ts" as const,
          content: 'const r = /debit_revert/; const s = "debit_revert";',
          expected: false,
        },
        tsRegexCharClass: {
          target: "ts" as const,
          content: 'const r = /[/"]/; const s = "debit_revert";',
          expected: false,
        },
        tsRegexFollowedByCode: {
          target: "ts" as const,
          content: 'const r = /"/; const s = "a"; debit_revert();',
          expected: true,
        },
        tsAsiDebuggerRegex: {
          target: "ts" as const,
          content: 'function f() {\n  debugger\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiBreakRegex: {
          target: "ts" as const,
          content: 'while (true) {\n  break\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiContinueRegex: {
          target: "ts" as const,
          content: 'while (true) {\n  continue\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiBreakLabelRegex: {
          target: "ts" as const,
          content:
            'outer: while (true) {\n  break outer\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiContinueLabelBlockCommentNewline: {
          target: "ts" as const,
          content:
            'outer: while (true) {\n  continue outer /*\n*/ /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetRegex: {
          target: "ts" as const,
          content: 'function f() {\n  let x\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiVarRegex: {
          target: "ts" as const,
          content: 'function f() {\n  var x\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiConstRegex: {
          target: "ts" as const,
          content:
            'function f() {\n  const a = 1\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetBlockCommentNewlineRegex: {
          target: "ts" as const,
          content: 'function f() {\n  let x /*\n*/ /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetLineCommentRegex: {
          target: "ts" as const,
          content:
            'function f() {\n  let x // note\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetRegexEscapeAndCharClass: {
          target: "ts" as const,
          content:
            'function f() {\n  let x\n  /a\\/b[c/d]debit_revert/.test("x")\n}',
          expected: false,
        },
        tsDivisionAcrossNewline: {
          target: "ts" as const,
          content: "const x = a\n/ b;\ndebit_revert();",
          expected: true,
        },
        tsDivisionAcrossNewlineSameLine: {
          target: "ts" as const,
          content: "const x = a\n/ b + debit_revert();",
          expected: true,
        },
        tsDivisionAcrossNewlineCharClass: {
          target: "ts" as const,
          content: "const x = a\n/ arr[a / b] + debit_revert();",
          expected: true,
        },
        tsPropertyDebuggerDivision: {
          target: "ts" as const,
          content: "const x = obj.debugger / b + debit_revert() / c;",
          expected: true,
        },
        tsLineCommentBackslashNotSpliced: {
          target: "ts" as const,
          content: "// comment \\\ndebit_revert();",
          expected: true,
        },
        tsCrlfContinuationString: {
          target: "ts" as const,
          content: 'const s = "line1\\\r\ndebit_revert";',
          expected: false,
        },
        tsTemplateString: {
          target: "ts" as const,
          content: "const s = `debit_revert`;",
          expected: false,
        },
        tsLongUnicodeEscapePrefix: {
          target: "ts" as const,
          content:
            "\\u{000000000000000000000000000000000000000061}debit_revert();",
          expected: false,
        },
        rustNestedBlockComment: {
          target: "rust" as const,
          content: "/* outer /* inner */ debit_revert(); */",
          expected: false,
        },
        rustRawString: {
          target: "rust" as const,
          content: 'let s = r#"debit_revert();"#;',
          expected: false,
        },
        wasmBlockComment: {
          target: "wasm" as const,
          content: "(; outer (; inner ;) debit_revert ;)",
          expected: false,
        },
        wasmRealSymbol: {
          target: "wasm" as const,
          content: "(call debit_revert)",
          expected: true,
        },
        ffiSingleQuotedString: {
          target: "ffi" as const,
          content: "const char *s = 'debit_revert';",
          expected: false,
        },
        ffiLineCommentSpliceLf: {
          target: "ffi" as const,
          content: "// comment \\\ndebit_revert();",
          expected: false,
        },
        ffiLineCommentSpliceCrlf: {
          target: "ffi" as const,
          content: "// comment \\\r\ndebit_revert();",
          expected: false,
        },
        ffiLineCommentDoubleBackslashSplice: {
          target: "ffi" as const,
          content: "// comment \\\\\ndebit_revert();",
          expected: false,
        },
        ffiLineCommentNoSplice: {
          target: "ffi" as const,
          content: "// comment\ndebit_revert();",
          expected: true,
        },
      };

      const verdict = yield* exhaustive({
        axes: {
          name: Rec.keys(sourceCases),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const spec = sourceCases[name];
            const res = C.evaluateAdversarialRevertCostSeamWithSources({
              input: {
                ...SOUND_INPUT,
                sources: [
                  {
                    path: "src/guard.ext",
                    target: spec.target,
                    symbol: "debit_revert",
                    role: "settle-revert",
                  },
                ],
              },
              sources: [{ path: "src/guard.ext", content: spec.content }],
            });
            assertValidVerdict(res);
            assert.strictEqual(res.accepted, spec.expected, name);
            if (!spec.expected) {
              assert.include(codesOf(res), "unwired-guard-symbol", name);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const dedupedScan = C.evaluateAdversarialRevertCostSeamWithSources({
        input: {
          ...SOUND_INPUT,
          sources: [
            {
              path: "src/dup.ts",
              target: "ts",
              symbol: "missing_guard",
              role: "settle-revert",
            },
            {
              path: "src/dup.ts",
              target: "ts",
              symbol: "missing_guard",
              role: "settle-revert",
            },
            {
              path: "src/dup.ts",
              target: "ts",
              symbol: "present_guard",
              role: "admit",
            },
          ],
        },
        sources: [{ path: "src/dup.ts", content: "present_guard();" }],
      });
      assertValidVerdict(dedupedScan);
      assert.isFalse(dedupedScan.accepted);
      assert.strictEqual(
        Arr.filter(
          dedupedScan.violations,
          (v) => v.code === "unwired-guard-symbol"
        ).length,
        1
      );

      const missing = C.evaluateAdversarialRevertCostSeamWithSources({
        input: {
          ...SOUND_INPUT,
          sources: [
            {
              path: "src/missing.rs",
              target: "rust",
              symbol: "debit_revert",
              role: "settle-revert",
            },
          ],
        },
        sources: [{ path: "src/missing.rs", content: null }],
      });
      assertValidVerdict(missing);
      assert.isFalse(missing.accepted);
      assert.include(codesOf(missing), "unresolved-source");
    })
);
