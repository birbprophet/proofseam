import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { configParityOps, VALID_INPUT } from "./fixtures.fake.ts";

const { hasCode } = configParityOps;

export const registerSchemaAndLeanTests = (): void => {
  it.effect(
    "rejects prototype-pollution keys, excess properties, traversal paths, and preserves canonical schema diagnostics",
    () =>
      Effect.sync(() => {
        const protoJson = C.evaluateConfigParitySeamJson(
          '{"schemaVersion":"config-parity-seam/1","seamId":"p","parityTable":[],"__proto__":{"polluted":true}}'
        );
        assert.isFalse(protoJson.accepted);
        assert.include(
          protoJson.violations[0]?.message ?? "",
          "Forbidden prototype-pollution key"
        );

        const ctorJson = C.decodeConfigParityInput({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "p",
          parityTable: [],
          constructor: {},
        });
        assert.isTrue(Result.isFailure(ctorJson));

        const protoKeyInSource = C.decodeConfigParityInput({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "p",
          parityTable: [
            {
              symbolId: "prototype",
              bindings: [
                { extractor: "ts:export", sourcePath: "a.ts", selector: "X" },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "a.json",
                  selector: "$.x",
                },
              ],
            },
          ],
        });
        assert.isTrue(Result.isFailure(protoKeyInSource));

        const excess = C.evaluateConfigParitySeamJson(
          JSON.stringify({ ...VALID_INPUT, extraField: 123 })
        );
        assert.isFalse(excess.accepted);
        assert.isTrue(hasCode(excess, "invalid-input"));

        const traversal = C.evaluateConfigParitySeam({
          ...VALID_INPUT,
          parityTable: [
            {
              symbolId: "x",
              bindings: [
                {
                  extractor: "ts:export",
                  sourcePath: "../escape.ts",
                  selector: "X",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "a.json",
                  selector: "$.x",
                },
              ],
            },
          ],
        });
        assert.isFalse(traversal.accepted);
        assert.isTrue(hasCode(traversal, "invalid-input"));

        const badA = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "schema-order",
          parityTable: [
            { symbolId: " ", bindings: [] },
            { symbolId: "valid", bindings: [{ extra: true }] },
          ],
        });
        const badB = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "schema-order",
          parityTable: [
            { symbolId: "valid", bindings: [{ extra: true }] },
            { symbolId: " ", bindings: [] },
          ],
        });
        assert.isFalse(badA.accepted);
        assert.strictEqual(badA.verdictDigest, badB.verdictDigest);
        assert.deepStrictEqual(badA.violations, badB.violations);
      })
  );

  it.effect("exports config-parity source paths and helper API cleanly", () =>
    Effect.sync(() => {
      const paths = C.configParitySourcePaths(VALID_INPUT);
      assert.deepStrictEqual(paths, [
        "config/game.json",
        "lean/Game.lean",
        "packages/shared/constants.ts",
        "rust/src/constants.rs",
      ]);
      const ref = C.refuseConfigParitySeam("boom");
      assert.isFalse(ref.accepted);
      assert.strictEqual(ref.violations[0]?.code, "invalid-input");
      assert.isTrue(
        Result.isSuccess(
          C.decodeConfigParityInputJson(JSON.stringify(VALID_INPUT))
        )
      );
    })
  );

  it.effect(
    "enforces permutation-invariant duplicate sources, selector canonicalization, and source count cap",
    () =>
      Effect.sync(() => {
        const dupBase: Omit<C.ConfigParityInput, "sources"> = {
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "dup-source-perm",
          parityTable: [
            {
              symbolId: "x",
              bindings: [
                { extractor: "ts:export", sourcePath: "a.ts", selector: "X" },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "b.json",
                  selector: "$.x",
                },
              ],
            },
          ],
        };
        const v1 = C.evaluateConfigParitySeam({
          ...dupBase,
          sources: [
            { path: "a.ts", content: "export const X = 2;\n" },
            { path: "b.json", content: '{"x": 2}' },
            { path: "a.ts", content: "export const X = 3;\n" },
          ],
        });
        const v2 = C.evaluateConfigParitySeam({
          ...dupBase,
          sources: [
            { path: "a.ts", content: "export const X = 3;\n" },
            { path: "b.json", content: '{"x": 2}' },
            { path: "a.ts", content: "export const X = 2;\n" },
          ],
        });
        assert.isFalse(v1.accepted);
        assert.isFalse(v2.accepted);
        assert.isTrue(hasCode(v1, "duplicate-source-path"));
        assert.strictEqual(v1.sourcesDigest, v2.sourcesDigest);
        assert.strictEqual(v1.verdictDigest, v2.verdictDigest);
        assert.deepStrictEqual(v1.violations, v2.violations);
        assert.isTrue(S.is(C.ConfigParityVerdict)(v1));

        const equivSelectors = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "equiv-selectors",
            parityTable: [
              {
                symbolId: "jsonDup",
                bindings: [
                  {
                    id: "dot",
                    extractor: "json:jsonpath",
                    sourcePath: "cfg.json",
                    selector: "$.X",
                  },
                  {
                    id: "dq",
                    extractor: "json:jsonpath",
                    sourcePath: "cfg.json",
                    selector: '$["X"]',
                  },
                  {
                    id: "sq",
                    extractor: "json:jsonpath",
                    sourcePath: "cfg.json",
                    selector: "$['X']",
                  },
                ],
              },
              {
                symbolId: "rustDup",
                bindings: [
                  {
                    id: "bare",
                    extractor: "rust:const",
                    sourcePath: "lib.rs",
                    selector: "X",
                  },
                  {
                    id: "root",
                    extractor: "rust:const",
                    sourcePath: "lib.rs",
                    selector: "::X",
                  },
                ],
              },
              {
                symbolId: "leanDup",
                bindings: [
                  {
                    id: "tight",
                    extractor: "lean:Const",
                    sourcePath: "a.lean",
                    selector: "A.X",
                  },
                  {
                    id: "spaced",
                    extractor: "lean:Const",
                    sourcePath: "a.lean",
                    selector: "A . X",
                  },
                ],
              },
            ],
          },
          sources: [
            { path: "cfg.json", content: '{"X": 2}' },
            { path: "lib.rs", content: "pub const X: u32 = 2;\n" },
            {
              path: "a.lean",
              content: "namespace A\ndef X : Nat := 2\nend A\n",
            },
          ],
        });
        assert.isFalse(equivSelectors.accepted);
        assert.isTrue(hasCode(equivSelectors, "duplicate-binding"));
        assert.isTrue(hasCode(equivSelectors, "insufficient-bindings"));
        assert.isTrue(S.is(C.ConfigParityVerdict)(equivSelectors));

        const tooManySources = Array.from(
          { length: C.MAX_CONFIG_PARITY_SOURCES + 1 },
          (_, idx) => ({
            path: `s${String(idx)}.json`,
            content: '{"x": 1}',
          })
        );
        const capped = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "too-many-sources",
            parityTable: [
              {
                symbolId: "x",
                bindings: [
                  {
                    extractor: "json:jsonpath",
                    sourcePath: "s0.json",
                    selector: "$.x",
                  },
                  {
                    extractor: "json:jsonpath",
                    sourcePath: "s1.json",
                    selector: "$.x",
                  },
                ],
              },
            ],
          },
          sources: tooManySources,
        });
        assert.isFalse(capped.accepted);
        assert.isTrue(hasCode(capped, "invalid-input"));
        assert.isTrue(S.is(C.ConfigParityVerdict)(capped));
      })
  );

  it.effect(
    "hardens Lean namespace qualification, unnamed end with sections, and declared type bounds",
    () =>
      Effect.sync(() => {
        const evalLean = (src: string, selector: string) =>
          C.evaluateConfigParitySeamWithSources({
            input: {
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "lean-hardening",
              parityTable: [
                {
                  symbolId: "sym",
                  bindings: [
                    { extractor: "lean:Const", sourcePath: "a.lean", selector },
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
              { path: "a.lean", content: src },
              { path: "a.json", content: '{"x": 2}' },
            ],
          });

        const wrongQual = evalLean(
          "namespace A\ndef B.X : Nat := 2\nend A\n",
          "B.X"
        );
        assert.isFalse(wrongQual.accepted);
        assert.isTrue(hasCode(wrongQual, "unresolved-symbol"));

        const rightQual = evalLean(
          "namespace A\ndef B.X : Nat := 2\nend A\n",
          "A.B.X"
        );
        assert.isTrue(rightQual.accepted);

        const sectionDup = evalLean(
          "section\ndef X : Nat := 2\nend\ndef X : Nat := 3\n",
          "X"
        );
        assert.isFalse(sectionDup.accepted);
        assert.isTrue(hasCode(sectionDup, "ambiguous-definition"));

        const sectionInNsDup = evalLean(
          "namespace A\nsection S\ndef X : Nat := 2\nend\ndef X : Nat := 3\nend A\n",
          "A.X"
        );
        assert.isFalse(sectionInNsDup.accepted);
        assert.isTrue(hasCode(sectionInNsDup, "ambiguous-definition"));

        const setOptionAfterEnd = evalLean(
          "section\ndef X : Nat := 2\nend\nset_option autoImplicit false\ndef X : Nat := 3\n",
          "X"
        );
        assert.isFalse(setOptionAfterEnd.accepted);
        assert.isTrue(hasCode(setOptionAfterEnd, "ambiguous-definition"));

        const uint8Overflow = evalLean("def X : UInt8 := 258\n", "X");
        assert.isFalse(uint8Overflow.accepted);
        assert.isTrue(hasCode(uint8Overflow, "unparseable-expression"));

        const natNegative = evalLean("def X : Nat := -1\n", "X");
        assert.isFalse(natNegative.accepted);
        assert.isTrue(hasCode(natNegative, "unparseable-expression"));

        const customType = evalLean("def X : CustomUnit := 2\n", "X");
        assert.isFalse(customType.accepted);
        assert.isTrue(hasCode(customType, "unparseable-expression"));

        const int8Valid = C.evaluateConfigParitySeamWithSources({
          input: {
            schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
            seamId: "lean-int8",
            parityTable: [
              {
                symbolId: "x",
                bindings: [
                  {
                    extractor: "lean:Const",
                    sourcePath: "a.lean",
                    selector: "X",
                  },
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
            { path: "a.lean", content: "def X : Int8 := -128\n" },
            { path: "a.json", content: '{"x": -128}' },
          ],
        });
        assert.isTrue(int8Valid.accepted);
      })
  );
};
