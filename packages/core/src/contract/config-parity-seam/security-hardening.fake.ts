import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { configParityOps } from "./fixtures.fake.ts";

const { hasCode } = configParityOps;

export const registerSecurityHardeningTests = (): void => {
  it.effect(
    "rejects unqualified namespace aliasing, hoisted Object shadowing, dynamic eval, Rust macros/types, mutable enums, safe-int enum overflow, and dotted Lean end mismatch",
    () =>
      Effect.sync(() => {
        const rustAlias = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "r2-p1-1-rust",
            parityTable: [
              {
                symbolId: "x",
                bindings: [
                  {
                    id: "unqual",
                    extractor: "rust:const",
                    sourcePath: "lib.rs",
                    selector: "X",
                  },
                  {
                    id: "qual",
                    extractor: "rust:const",
                    sourcePath: "lib.rs",
                    selector: "f::X",
                  },
                ],
              },
            ],
          },
          sources: [
            { path: "lib.rs", content: "mod f { pub const X: u32 = 2; }\n" },
          ],
        });
        assert.isFalse(rustAlias.accepted);
        assert.isTrue(hasCode(rustAlias, "unresolved-symbol"));
        assert.isTrue(S.is(C.ConfigParityVerdict)(rustAlias));

        const rustTopAndNested = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "r2-p1-1-rust-scoped",
            parityTable: [
              {
                symbolId: "x",
                bindings: [
                  {
                    extractor: "rust:const",
                    sourcePath: "lib.rs",
                    selector: "X",
                  },
                  {
                    extractor: "json:jsonpath",
                    sourcePath: "cfg.json",
                    selector: "$.x",
                  },
                ],
              },
            ],
          },
          sources: [
            {
              path: "lib.rs",
              content:
                "pub const X: u32 = 2;\nmod f { pub const X: u32 = 9; }\n",
            },
            { path: "cfg.json", content: '{"x": 2}' },
          ],
        });
        assert.isTrue(rustTopAndNested.accepted);

        const leanAlias = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "r2-p1-1-lean",
            parityTable: [
              {
                symbolId: "x",
                bindings: [
                  {
                    id: "unqual",
                    extractor: "lean:Const",
                    sourcePath: "a.lean",
                    selector: "X",
                  },
                  {
                    id: "qual",
                    extractor: "lean:Const",
                    sourcePath: "a.lean",
                    selector: "A.X",
                  },
                ],
              },
            ],
          },
          sources: [
            {
              path: "a.lean",
              content: "namespace A\ndef X : Nat := 2\nend A\n",
            },
          ],
        });
        assert.isFalse(leanAlias.accepted);
        assert.isTrue(hasCode(leanAlias, "unresolved-symbol"));
        assert.isTrue(S.is(C.ConfigParityVerdict)(leanAlias));

        const evalTs = (src: string, selector: string, jsonContent: string) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "r2-p1-ts",
              parityTable: [
                {
                  symbolId: "s",
                  bindings: [
                    { extractor: "ts:export", sourcePath: "a.ts", selector },
                    {
                      extractor: "json:jsonpath",
                      sourcePath: "a.json",
                      selector: "$.s",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "a.ts", content: src },
              { path: "a.json", content: jsonContent },
            ],
          });

        const hoistedVar = evalTs(
          "if (true) { var Object = { freeze: (_: number) => 3 }; }\nexport const X = Object.freeze(2);\n",
          "X",
          '{"s": 2}'
        );
        assert.isFalse(hoistedVar.accepted);
        assert.isTrue(hasCode(hoistedVar, "unparseable-expression"));

        const hoistedFn = evalTs(
          "if (true) { function Object() {} }\nexport const X = Object.freeze(2);\n",
          "X",
          '{"s": 2}'
        );
        assert.isFalse(hoistedFn.accepted);
        assert.isTrue(hasCode(hoistedFn, "unparseable-expression"));

        const hoistedLoop = evalTs(
          "for (var Object = { freeze: (n: number) => n }; false; ) {}\nexport const X = Object.freeze(2);\n",
          "X",
          '{"s": 2}'
        );
        assert.isFalse(hoistedLoop.accepted);
        assert.isTrue(hasCode(hoistedLoop, "unparseable-expression"));

        const innerFnVar = evalTs(
          "function helper() { var Object = { freeze: (n: number) => n }; return Object; }\nexport const X = Object.freeze(2);\n",
          "X",
          '{"s": 2}'
        );
        assert.isTrue(innerFnVar.accepted);

        const dynamicTableCases = [
          'export const T = { a: 2 };\neval("T.a = 3");\n',
          'export const T = { a: 2 };\n(0, eval)("T.a = 3");\n',
          'export const T = { a: 2 };\nglobalThis.eval("T.a = 3");\n',
          'export const T = { a: 2 };\nwindow["eval"]("T.a = 3");\n',
          'export const T = { a: 2 };\nnew Function("return 1")();\n',
          "export const T = { a: 2 };\nwith ({}) { }\n",
          'export const T = Object.freeze({ a: 2 });\neval("Object.freeze = (x) => x");\n',
        ];
        for (const src of dynamicTableCases) {
          const res = evalTs(src, "T", '{"s": {"a": 2}}');
          assert.isFalse(res.accepted, src);
          assert.isTrue(hasCode(res, "unparseable-expression"), src);
        }

        const evalRust = (src: string, selector: string, jsonContent: string) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "r2-p1-rust",
              parityTable: [
                {
                  symbolId: "s",
                  bindings: [
                    { extractor: "rust:const", sourcePath: "lib.rs", selector },
                    {
                      extractor: "json:jsonpath",
                      sourcePath: "a.json",
                      selector: "$.s",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "lib.rs", content: src },
              { path: "a.json", content: jsonContent },
            ],
          });

        const macroCases = [
          "ignore!(pub const X: u32 = 2;);\n",
          "ignore![pub const X: u32 = 2;];\n",
          "ignore!{ pub const X: u32 = 2; }\n",
          "macro_rules! mk { () => { pub const X: u32 = 2; }; }\n",
        ];
        for (const src of macroCases) {
          const res = evalRust(src, "X", '{"s": 2}');
          assert.isFalse(res.accepted, src);
          assert.isTrue(hasCode(res, "unresolved-symbol"), src);
        }

        const macroDoesNotShadow = evalRust(
          "ignore!(pub const X: u32 = 999;);\npub const X: u32 = 2;\n",
          "X",
          '{"s": 2}'
        );
        assert.isTrue(macroDoesNotShadow.accepted);

        const badMacroUnbalanced = evalRust(
          "ignore!(pub const X: u32 = 2;\n",
          "X",
          '{"s": 2}'
        );
        assert.isFalse(badMacroUnbalanced.accepted);
        assert.isTrue(hasCode(badMacroUnbalanced, "unparseable-expression"));

        const rustTypeRejects = [
          { src: "pub const X: u8 = 258;\n", json: '{"s": 258}' },
          { src: "pub const X: u8 = -1;\n", json: '{"s": -1}' },
          { src: "pub const X: i8 = 128;\n", json: '{"s": 128}' },
          { src: "pub const X: usize = -1;\n", json: '{"s": -1}' },
          {
            src: "pub const X: usize = 4294967296;\n",
            json: '{"s": 4294967296}',
          },
          { src: "pub const X: u8 = 2u32;\n", json: '{"s": 2}' },
          {
            src: "pub const X: f32 = 16777217.0;\n",
            json: '{"s": 16777217.0}',
          },
          { src: "pub const X: f32 = 1.1;\n", json: '{"s": 1.1}' },
          {
            src: "pub const X: f64 = 9007199254740993.0;\n",
            json: '{"s": 9007199254740993.0}',
          },
          { src: "pub const X: f64 = 1.5f32;\n", json: '{"s": 1.5}' },
          { src: "pub const X: MyNum = 2;\n", json: '{"s": 2}' },
          { src: "pub const X: f64 = 2;\n", json: '{"s": 2.0}' },
        ];
        for (const tc of rustTypeRejects) {
          const res = evalRust(tc.src, "X", tc.json);
          assert.isFalse(res.accepted, tc.src);
          assert.isTrue(hasCode(res, "unparseable-expression"), tc.src);
        }

        const rustF32Exact = evalRust(
          "pub const X: f32 = 16777216.0;\n",
          "X",
          '{"s": 16777216.0}'
        );
        assert.isTrue(rustF32Exact.accepted);

        const rustStaticStr = evalRust(
          'pub const X: &\'static str = "ok";\n',
          "X",
          '{"s": "ok"}'
        );
        assert.isTrue(rustStaticStr.accepted);

        const evalTsEnum = (src: string, otherSrc: string) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "r2-p1-6-7-enum",
              parityTable: [
                {
                  symbolId: "e",
                  bindings: [
                    {
                      extractor: "ts:export",
                      sourcePath: "a.ts",
                      selector: "E",
                    },
                    {
                      extractor: "ts:export",
                      sourcePath: "b.ts",
                      selector: "E",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "a.ts", content: src },
              { path: "b.ts", content: otherSrc },
            ],
          });

        const mutableEnumAssign = evalTsEnum(
          'export enum E { A = "a" }\nObject.assign(E, { A: "b" });\n',
          'export enum E { A = "a" }\n'
        );
        assert.isFalse(mutableEnumAssign.accepted);
        assert.isTrue(hasCode(mutableEnumAssign, "unparseable-expression"));

        const mutableEnumEval = evalTsEnum(
          'export enum E { A = "a" }\neval("E.A = \'b\'");\n',
          'export enum E { A = "a" }\n'
        );
        assert.isFalse(mutableEnumEval.accepted);
        assert.isTrue(hasCode(mutableEnumEval, "unparseable-expression"));

        const mutableEnumAlias = evalTsEnum(
          'export enum E { A = "a" }\nconst copy = E;\ncopy.A = "b";\n',
          'export enum E { A = "a" }\n'
        );
        assert.isFalse(mutableEnumAlias.accepted);
        assert.isTrue(hasCode(mutableEnumAlias, "unparseable-expression"));

        const constEnumOk = evalTsEnum(
          'export const enum E { A = "a" }\n',
          'export const enum E { A = "a" }\n'
        );
        assert.isTrue(constEnumOk.accepted);

        const enumOverflow = evalTsEnum(
          "export enum E { A = 9007199254740991, B, C }\n",
          "export enum E { A = 9007199254740991, B, C }\n"
        );
        assert.isFalse(enumOverflow.accepted);
        assert.isTrue(hasCode(enumOverflow, "unparseable-expression"));

        const enumAtMaxSafe = evalTsEnum(
          "export enum E { A = 9007199254740991 }\n",
          "export enum E { A = 9007199254740991 }\n"
        );
        assert.isTrue(enumAtMaxSafe.accepted);

        const evalLeanSimple = (src: string, selector: string, json: string) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "r2-p1-8-lean",
              parityTable: [
                {
                  symbolId: "s",
                  bindings: [
                    { extractor: "lean:Const", sourcePath: "a.lean", selector },
                    {
                      extractor: "json:jsonpath",
                      sourcePath: "a.json",
                      selector: "$.s",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "a.lean", content: src },
              { path: "a.json", content: json },
            ],
          });

        const dottedEndValid = evalLeanSimple(
          "namespace A\nnamespace B\ndef X : Nat := 1\nend A.B\ndef Y : Nat := 2\n",
          "Y",
          '{"s": 2}'
        );
        assert.isTrue(dottedEndValid.accepted);

        const dottedOpenClose = evalLeanSimple(
          "namespace A.B\ndef X : Nat := 1\nend A.B\ndef Y : Nat := 2\n",
          "Y",
          '{"s": 2}'
        );
        assert.isTrue(dottedOpenClose.accepted);

        const dottedEndReverse = evalLeanSimple(
          "namespace A.B\ndef X : Nat := 1\nend B\ndef Y : Nat := 2\nend A\n",
          "A.Y",
          '{"s": 2}'
        );
        assert.isTrue(dottedEndReverse.accepted);

        const dottedEndMismatch = evalLeanSimple(
          "namespace A\nnamespace B\ndef X : Nat := 2\nend B.A\n",
          "A.B.X",
          '{"s": 2}'
        );
        assert.isFalse(dottedEndMismatch.accepted);
        assert.isTrue(hasCode(dottedEndMismatch, "unparseable-expression"));

        const unmatchedEnd = evalLeanSimple(
          "def X : Nat := 2\nend A\n",
          "X",
          '{"s": 2}'
        );
        assert.isFalse(unmatchedEnd.accepted);
        assert.isTrue(hasCode(unmatchedEnd, "unparseable-expression"));
      })
  );
};
