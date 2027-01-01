import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { configParityOps } from "./fixtures.fake.ts";

const { hasCode } = configParityOps;

export const registerRustTsCanonicalTests = (): void => {
  it.effect(
    "hardens Rust scope nesting, cfg fail-closed, duplicate discriminants, radix f32 literals, and enum ident bounds",
    () =>
      Effect.sync(() => {
        const evalRustConst = (
          src: string,
          selector: string,
          jsonVal: string
        ) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "rust-const-hardening",
              parityTable: [
                {
                  symbolId: "x",
                  bindings: [
                    { extractor: "rust:const", sourcePath: "lib.rs", selector },
                    {
                      extractor: "json:jsonpath",
                      sourcePath: "a.json",
                      selector: "$.x",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "lib.rs", content: src },
              { path: "a.json", content: `{"x": ${jsonVal}}` },
            ],
          });

        const fnLocal = evalRustConst(
          "mod f { pub fn g() { const X: u32 = 2; let _ = X; } }\n",
          "f::X",
          "2"
        );
        assert.isFalse(fnLocal.accepted);
        assert.isTrue(hasCode(fnLocal, "unresolved-symbol"));

        const implLocal = evalRustConst(
          "struct S;\nimpl S { const X: u32 = 2; }\n",
          "X",
          "2"
        );
        assert.isFalse(implLocal.accepted);
        assert.isTrue(hasCode(implLocal, "unresolved-symbol"));

        const cfgConst = evalRustConst(
          "#[cfg(any())]\npub const X: u32 = 2;\n",
          "X",
          "2"
        );
        assert.isFalse(cfgConst.accepted);
        assert.isTrue(hasCode(cfgConst, "unparseable-expression"));

        const cfgAttrConst = evalRustConst(
          '#[cfg_attr(feature = "a", allow(dead_code))]\npub const X: u32 = 2;\n',
          "X",
          "2"
        );
        assert.isFalse(cfgAttrConst.accepted);
        assert.isTrue(hasCode(cfgAttrConst, "unparseable-expression"));

        const cfgMod = evalRustConst(
          "#[cfg(test)]\nmod f { pub const X: u32 = 2; }\n",
          "f::X",
          "2"
        );
        assert.isFalse(cfgMod.accepted);
        assert.isTrue(hasCode(cfgMod, "unparseable-expression"));

        const hexF32 = evalRustConst(
          "pub const X: u32 = 0xf32;\n",
          "X",
          "3890"
        );
        assert.isTrue(hexF32.accepted);

        const evalRustEnum = (rustSrc: string, tsSrc: string) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "rust-enum-hardening",
              parityTable: [
                {
                  symbolId: "e",
                  bindings: [
                    {
                      extractor: "rust:enum",
                      sourcePath: "lib.rs",
                      selector: "X",
                    },
                    {
                      extractor: "ts:export",
                      sourcePath: "a.ts",
                      selector: "X",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "lib.rs", content: rustSrc },
              { path: "a.ts", content: tsSrc },
            ],
          });

        const cfgVariant = evalRustEnum(
          "pub enum X { A = 0, #[cfg(any())] B = 1, C = 2 }\n",
          "export enum X { A = 0, B = 1, C = 2 }\n"
        );
        assert.isFalse(cfgVariant.accepted);
        assert.isTrue(hasCode(cfgVariant, "unparseable-expression"));

        const dupDisc = evalRustEnum(
          "pub enum X { A = 1, B, C = 2 }\n",
          "export enum X { A = 1, B = 2, C = 2 }\n"
        );
        assert.isFalse(dupDisc.accepted);
        assert.isTrue(hasCode(dupDisc, "ambiguous-definition"));

        const longVariant = Str.repeat(C.MAX_CONFIG_PARITY_SYMBOL_LENGTH + 1)(
          "A"
        );
        const tooLongRust = evalRustEnum(
          `pub enum X { ${longVariant} = 0 }\n`,
          `export enum X { ${longVariant} = 0 }\n`
        );
        assert.isFalse(tooLongRust.accepted);
        assert.isTrue(hasCode(tooLongRust, "unparseable-expression"));
        assert.isTrue(S.is(C.ConfigParityVerdict)(tooLongRust));
      })
  );

  it.effect(
    "hardens TS Object.freeze shadowing, decimal IEEE-754 precision, mutable tables, +BigInt, and string enums",
    () =>
      Effect.sync(() => {
        const evalTs = (tsSrc: string, jsonVal: string, selector = "X") =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "ts-hardening",
              parityTable: [
                {
                  symbolId: "x",
                  bindings: [
                    { extractor: "ts:export", sourcePath: "a.ts", selector },
                    {
                      extractor: "json:jsonpath",
                      sourcePath: "a.json",
                      selector: "$.x",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "a.ts", content: tsSrc },
              { path: "a.json", content: `{"x": ${jsonVal}}` },
            ],
          });

        const shadowedObj = evalTs(
          "const Object = { freeze: <T>(v: T): T => v };\nexport const X = Object.freeze({ a: 2 });\n",
          '{"a": 2}'
        );
        assert.isFalse(shadowedObj.accepted);
        assert.isTrue(hasCode(shadowedObj, "unparseable-expression"));

        const impreciseDotZero = evalTs(
          "export const X = 9007199254740993.0;\n",
          "9007199254740993.0"
        );
        assert.isFalse(impreciseDotZero.accepted);
        assert.isTrue(hasCode(impreciseDotZero, "unparseable-expression"));

        const impreciseSci = evalTs(
          "export const X = 9007199254740993e0;\n",
          "9007199254740993.0"
        );
        assert.isFalse(impreciseSci.accepted);
        assert.isTrue(hasCode(impreciseSci, "unparseable-expression"));

        const mutatedTable = evalTs(
          "export const X = { a: 2 };\nX.a = 3;\n",
          '{"a": 2}'
        );
        assert.isFalse(mutatedTable.accepted);
        assert.isTrue(hasCode(mutatedTable, "unparseable-expression"));

        const aliasedTable = evalTs(
          "export const X = { a: 2 };\nObject.assign(X, { a: 3 });\n",
          '{"a": 2}'
        );
        assert.isFalse(aliasedTable.accepted);
        assert.isTrue(hasCode(aliasedTable, "unparseable-expression"));

        const frozenTable = evalTs(
          "export const X = Object.freeze({ a: 2 });\nexport const Y = X.a;\n",
          '{"a": 2}'
        );
        assert.isTrue(frozenTable.accepted);

        const unaryPlusBig = evalTs("export const X = +2n;\n", "2");
        assert.isFalse(unaryPlusBig.accepted);
        assert.isTrue(hasCode(unaryPlusBig, "unparseable-expression"));

        const unaryMinusBig = evalTs("export const X = -2n;\n", "-2");
        assert.isTrue(unaryMinusBig.accepted);

        const strEnumPass = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "ts-str-enum",
            parityTable: [
              {
                symbolId: "mode",
                expected: {
                  kind: "enum",
                  variants: [
                    { name: "Fast", value: { kind: "string", value: "fast" } },
                    { name: "Slow", value: { kind: "string", value: "slow" } },
                  ],
                },
                bindings: [
                  { extractor: "ts:export", sourcePath: "a.ts", selector: "M" },
                  { extractor: "ts:export", sourcePath: "b.ts", selector: "M" },
                ],
              },
            ],
          },
          sources: [
            {
              path: "a.ts",
              content: 'export enum M { Fast = "fast", Slow = "slow" }\n',
            },
            {
              path: "b.ts",
              content: 'export enum M { Slow = "slow", Fast = "fast" }\n',
            },
          ],
        });
        assert.isTrue(strEnumPass.accepted);
        assert.isTrue(S.is(C.ConfigParityVerdict)(strEnumPass));

        const strVsIntEnum = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "ts-str-vs-int-enum",
            parityTable: [
              {
                symbolId: "mode",
                bindings: [
                  { extractor: "ts:export", sourcePath: "a.ts", selector: "M" },
                  {
                    extractor: "rust:enum",
                    sourcePath: "lib.rs",
                    selector: "M",
                  },
                ],
              },
            ],
          },
          sources: [
            { path: "a.ts", content: 'export enum M { Zero = "0" }\n' },
            { path: "lib.rs", content: "pub enum M { Zero = 0 }\n" },
          ],
        });
        assert.isFalse(strVsIntEnum.accepted);
        assert.isTrue(hasCode(strVsIntEnum, "type-mismatch"));
        assert.isTrue(S.is(C.ConfigParityVerdict)(strVsIntEnum));

        const longMember = Str.repeat(C.MAX_CONFIG_PARITY_SYMBOL_LENGTH + 1)(
          "B"
        );
        const tooLongTs = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "ts-enum-len",
            parityTable: [
              {
                symbolId: "e",
                bindings: [
                  { extractor: "ts:export", sourcePath: "a.ts", selector: "E" },
                  { extractor: "ts:export", sourcePath: "b.ts", selector: "E" },
                ],
              },
            ],
          },
          sources: [
            { path: "a.ts", content: `export enum E { ${longMember} = 0 }\n` },
            { path: "b.ts", content: `export enum E { ${longMember} = 0 }\n` },
          ],
        });
        assert.isFalse(tooLongTs.accepted);
        assert.isTrue(hasCode(tooLongTs, "unparseable-expression"));
        assert.isTrue(S.is(C.ConfigParityVerdict)(tooLongTs));
      })
  );

  it.effect(
    "canonicalizes duplicate expected keys/variants and forbidden JSON keys across permutations",
    () =>
      Effect.sync(() => {
        const enumA = C.decodeConfigParityInput({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "p2-1-enum",
          parityTable: [
            {
              symbolId: "e",
              expected: {
                kind: "enum",
                variants: [
                  { name: "Z", value: "1" },
                  { name: "A", value: "2" },
                  { name: "Z", value: "3" },
                  { name: "A", value: "4" },
                ],
              },
              bindings: [],
            },
          ],
        });
        const enumB = C.decodeConfigParityInput({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "p2-1-enum",
          parityTable: [
            {
              symbolId: "e",
              expected: {
                kind: "enum",
                variants: [
                  { name: "A", value: "4" },
                  { name: "Z", value: "3" },
                  { name: "A", value: "2" },
                  { name: "Z", value: "1" },
                ],
              },
              bindings: [],
            },
          ],
        });
        assert.isTrue(Result.isFailure(enumA));
        assert.isTrue(Result.isFailure(enumB));
        if (Result.isFailure(enumA) && Result.isFailure(enumB)) {
          assert.strictEqual(enumA.failure.message, enumB.failure.message);
          assert.include(enumA.failure.message, "A, Z");
        }

        const tblA = C.decodeConfigParityInput({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "p2-1-tbl",
          parityTable: [
            {
              symbolId: "t",
              expected: {
                kind: "table",
                entries: [
                  { key: "b", value: { kind: "int", value: "1" } },
                  { key: "a", value: { kind: "int", value: "2" } },
                  { key: "b", value: { kind: "int", value: "3" } },
                  { key: "a", value: { kind: "int", value: "4" } },
                ],
              },
              bindings: [],
            },
          ],
        });
        const tblB = C.decodeConfigParityInput({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "p2-1-tbl",
          parityTable: [
            {
              symbolId: "t",
              expected: {
                kind: "table",
                entries: [
                  { key: "a", value: { kind: "int", value: "4" } },
                  { key: "b", value: { kind: "int", value: "3" } },
                  { key: "a", value: { kind: "int", value: "2" } },
                  { key: "b", value: { kind: "int", value: "1" } },
                ],
              },
              bindings: [],
            },
          ],
        });
        assert.isTrue(Result.isFailure(tblA));
        assert.isTrue(Result.isFailure(tblB));
        if (Result.isFailure(tblA) && Result.isFailure(tblB)) {
          assert.strictEqual(tblA.failure.message, tblB.failure.message);
          assert.include(tblA.failure.message, "a, b");
        }

        const evalJson = (content: string) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "p2-2-json",
              parityTable: [
                {
                  symbolId: "x",
                  bindings: [
                    {
                      extractor: "json:jsonpath",
                      sourcePath: "a.json",
                      selector: "$.x",
                    },
                    {
                      extractor: "ts:export",
                      sourcePath: "a.ts",
                      selector: "X",
                    },
                  ],
                },
              ],
            },
            sources: [
              { path: "a.json", content },
              { path: "a.ts", content: "export const X = 1;\n" },
            ],
          });
        const jsonA = evalJson('{"constructor":1,"prototype":2,"x":1}');
        const jsonB = evalJson('{"prototype":2,"constructor":1,"x":1}');
        assert.isFalse(jsonA.accepted);
        assert.strictEqual(
          jsonA.violations[0]?.message,
          jsonB.violations[0]?.message
        );
        assert.include(
          jsonA.violations[0]?.message ?? "",
          "constructor, prototype"
        );
      })
  );
};
