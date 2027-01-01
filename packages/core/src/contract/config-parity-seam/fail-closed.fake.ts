import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  configParityOps,
  VALID_INPUT,
  VALID_LEAN,
  VALID_SOURCES,
  VALID_TABLE,
} from "./fixtures.fake.ts";

const { hasCode } = configParityOps;

export const registerFailClosedTests = (): void => {
  it.effect(
    "fails closed on comments-only decoys, ambiguous defs, unparseable expressions, bad selectors, and malformed inputs",
    () =>
      Effect.sync(() => {
        const unresolvedCases: ReadonlyArray<{
          readonly label: string;
          readonly extractor: C.ConfigParityExtractorKind;
          readonly src: string;
          readonly selector: string;
          readonly expectedCode: C.ConfigParityViolationCode;
        }> = [
          {
            label: "lean-comment-only",
            extractor: "lean:Const",
            src: "/- def x := 2 -/\n-- def x := 2\n",
            selector: "x",
            expectedCode: "unresolved-symbol",
          },
          {
            label: "lean-nested-comment",
            extractor: "lean:Const",
            src: "/- outer /- inner -/ def x := 2 -/\n",
            selector: "x",
            expectedCode: "unresolved-symbol",
          },
          {
            label: "lean-ambiguous",
            extractor: "lean:Const",
            src: "def x : Nat := 2\ndef x : Nat := 2\n",
            selector: "x",
            expectedCode: "ambiguous-definition",
          },
          {
            label: "lean-expr-add",
            extractor: "lean:Const",
            src: "def x : Nat := 1 + 2\n",
            selector: "x",
            expectedCode: "unparseable-expression",
          },
          {
            label: "lean-fn-param",
            extractor: "lean:Const",
            src: "def x (n : Nat) : Nat := n\n",
            selector: "x",
            expectedCode: "unparseable-expression",
          },
          {
            label: "lean-where-clause",
            extractor: "lean:Const",
            src: "def x : Nat := 2\nwhere\n  helper := 1\n",
            selector: "x",
            expectedCode: "unparseable-expression",
          },
          {
            label: "lean-bad-selector",
            extractor: "lean:Const",
            src: "def x : Nat := 2\n",
            selector: "1bad",
            expectedCode: "invalid-selector",
          },
          {
            label: "rust-raw-str-decoy",
            extractor: "rust:const",
            src: 'const D: &str = r#"pub const X: u32 = 2;"#;\n',
            selector: "X",
            expectedCode: "unresolved-symbol",
          },
          {
            label: "rust-nested-comment",
            extractor: "rust:const",
            src: "/* a /* b */ pub const X: u32 = 2; */\n",
            selector: "X",
            expectedCode: "unresolved-symbol",
          },
          {
            label: "rust-ambiguous-const",
            extractor: "rust:const",
            src: "pub const X: u32 = 2;\npub const X: u32 = 3;\n",
            selector: "X",
            expectedCode: "ambiguous-definition",
          },
          {
            label: "rust-expr-add",
            extractor: "rust:const",
            src: "pub const X: u32 = 1 + 2;\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "rust-byte-string",
            extractor: "rust:const",
            src: 'pub const X: &[u8] = b"hi";\n',
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "rust-enum-payload",
            extractor: "rust:enum",
            src: "pub enum E { A(u32), B }\n",
            selector: "E",
            expectedCode: "unparseable-expression",
          },
          {
            label: "rust-enum-dup",
            extractor: "rust:enum",
            src: "pub enum E { A = 1, A = 2 }\n",
            selector: "E",
            expectedCode: "ambiguous-definition",
          },
          {
            label: "rust-enum-missing",
            extractor: "rust:enum",
            src: "pub enum Other { A = 1 }\n",
            selector: "E",
            expectedCode: "unresolved-symbol",
          },
          {
            label: "ts-mutable-let",
            extractor: "ts:export",
            src: "export let X = 2;\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-ambient-declare",
            extractor: "ts:export",
            src: "export declare const X: number;\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-as-any",
            extractor: "ts:export",
            src: "export const X = 2 as any;\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-spread-obj",
            extractor: "ts:export",
            src: "const base = { a: 1 }; export const X = { ...base };\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-computed-key",
            extractor: "ts:export",
            src: 'const k = "a"; export const X = { [k]: 1 };\n',
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-interp-template",
            extractor: "ts:export",
            src: "const n = 2; export const X = `${n}`;\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-lossy-int",
            extractor: "ts:export",
            src: "export const X = 9007199254740993;\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-reexport",
            extractor: "ts:export",
            src: "const a = 2; export { a as X };\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-syntax-err",
            extractor: "ts:export",
            src: "export const X = ;\n",
            selector: "X",
            expectedCode: "unparseable-expression",
          },
          {
            label: "ts-missing",
            extractor: "ts:export",
            src: "export const Y = 2;\n",
            selector: "X",
            expectedCode: "unresolved-symbol",
          },
          {
            label: "ts-proto-selector",
            extractor: "ts:export",
            src: "export const X = 2;\n",
            selector: "__proto__",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-proto-selector",
            extractor: "json:jsonpath",
            src: '{"a": 2}',
            selector: "$.__proto__",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-constructor-selector",
            extractor: "json:jsonpath",
            src: '{"a": 2}',
            selector: "constructor",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-prototype-bracket",
            extractor: "json:jsonpath",
            src: '{"a": 2}',
            selector: '$["prototype"]',
            expectedCode: "invalid-selector",
          },
          {
            label: "json-wildcard",
            extractor: "json:jsonpath",
            src: '{"a": 2}',
            selector: "$.*",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-recursive",
            extractor: "json:jsonpath",
            src: '{"a": 2}',
            selector: "$..a",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-slice",
            extractor: "json:jsonpath",
            src: '{"a": [1, 2]}',
            selector: "$.a[0:1]",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-leading-zero-idx",
            extractor: "json:jsonpath",
            src: '{"a": [1, 2]}',
            selector: "$.a[01]",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-root-only",
            extractor: "json:jsonpath",
            src: '{"a": 2}',
            selector: "$",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-dup-key-escape",
            extractor: "json:jsonpath",
            src: '{"a": 1, "\\u0061": 2}',
            selector: "$.a",
            expectedCode: "ambiguous-definition",
          },
          {
            label: "json-proto-source-key",
            extractor: "json:jsonpath",
            src: '{"__proto__": {"polluted": 1}}',
            selector: "$.a",
            expectedCode: "invalid-selector",
          },
          {
            label: "json-null-value",
            extractor: "json:jsonpath",
            src: '{"a": null}',
            selector: "$.a",
            expectedCode: "unparseable-expression",
          },
          {
            label: "json-missing-key",
            extractor: "json:jsonpath",
            src: '{"b": 2}',
            selector: "$.a",
            expectedCode: "unresolved-symbol",
          },
          {
            label: "json-oob-index",
            extractor: "json:jsonpath",
            src: '{"a": [1]}',
            selector: "$.a[5]",
            expectedCode: "unresolved-symbol",
          },
        ];

        for (const c of unresolvedCases) {
          const res = C.evaluateConfigParitySeam({
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: c.label,
            parityTable: [
              {
                symbolId: "sym",
                bindings: [
                  {
                    extractor: c.extractor,
                    sourcePath: "target.src",
                    selector: c.selector,
                  },
                  {
                    extractor: "json:jsonpath",
                    sourcePath: "ok.json",
                    selector: "$.ok",
                  },
                ],
              },
            ],
            sources: [
              { path: "target.src", content: c.src },
              { path: "ok.json", content: '{"ok": 2}' },
            ],
          });
          assert.isFalse(res.accepted, c.label);
          assert.isTrue(
            hasCode(res, c.expectedCode),
            `${c.label}: expected ${c.expectedCode}, got ${JSON.stringify(res.violations)}`
          );
          if (c.label === "rust-enum-payload") {
            assert.include(
              res.violations[0]?.message ?? "",
              "carries payload data"
            );
          }
        }

        const emptyTable = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "empty",
          parityTable: [],
          sources: [],
        });
        assert.isFalse(emptyTable.accepted);
        assert.isTrue(hasCode(emptyTable, "empty-parity-table"));

        const firstSym = VALID_TABLE[0];
        const firstSrc = VALID_SOURCES[0];
        assert.isDefined(firstSym);
        assert.isDefined(firstSrc);

        const dupSymbol = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "dup-sym",
          parityTable: [firstSym, firstSym],
          sources: VALID_SOURCES,
        });
        assert.isFalse(dupSymbol.accepted);
        assert.isTrue(hasCode(dupSymbol, "duplicate-symbol"));

        const dupSource = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "dup-src",
          parityTable: [firstSym],
          sources: [...VALID_SOURCES, firstSrc],
        });
        assert.isFalse(dupSource.accepted);
        assert.isTrue(hasCode(dupSource, "duplicate-source-path"));

        const dupBinding = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "dup-bind",
          parityTable: [
            {
              symbolId: "x",
              bindings: [
                {
                  extractor: "json:jsonpath",
                  sourcePath: "ok.json",
                  selector: "$.ok",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "ok.json",
                  selector: "$.ok",
                },
              ],
            },
          ],
          sources: [{ path: "ok.json", content: '{"ok": 2}' }],
        });
        assert.isFalse(dupBinding.accepted);
        assert.isTrue(hasCode(dupBinding, "duplicate-binding"));
        assert.isTrue(hasCode(dupBinding, "insufficient-bindings"));

        const oneBinding = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "one-bind",
          parityTable: [
            {
              symbolId: "x",
              bindings: [
                {
                  extractor: "json:jsonpath",
                  sourcePath: "ok.json",
                  selector: "$.ok",
                },
              ],
            },
          ],
          sources: [{ path: "ok.json", content: '{"ok": 2}' }],
        });
        assert.isFalse(oneBinding.accepted);
        assert.isTrue(hasCode(oneBinding, "insufficient-bindings"));

        const missingSource = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "missing-src",
          parityTable: [firstSym],
          sources: [],
        });
        assert.isFalse(missingSource.accepted);
        assert.isTrue(hasCode(missingSource, "unresolved-source"));

        const oversizedDisk = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "oversized",
            parityTable: [
              {
                symbolId: "x",
                bindings: [
                  {
                    extractor: "ts:export",
                    sourcePath: "big.ts",
                    selector: "X",
                  },
                  {
                    extractor: "json:jsonpath",
                    sourcePath: "ok.json",
                    selector: "$.ok",
                  },
                ],
              },
            ],
          },
          sources: [
            {
              path: "big.ts",
              content: Str.repeat(C.MAX_CONFIG_PARITY_SOURCE_CHARS + 1)(" "),
            },
            { path: "ok.json", content: '{"ok": 2}' },
          ],
        });
        assert.isFalse(oversizedDisk.accepted);
        assert.isTrue(hasCode(oversizedDisk, "oversized-source"));

        const mixedSources = C.evaluateConfigParitySeamWithSources({
          input: VALID_INPUT,
          sources: [{ path: "lean/Game.lean", content: VALID_LEAN }],
        });
        assert.isFalse(mixedSources.accepted);
        assert.isTrue(hasCode(mixedSources, "invalid-input"));
      })
  );
};
