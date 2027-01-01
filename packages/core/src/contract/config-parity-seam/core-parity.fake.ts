import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  configParityOps,
  VALID_INPUT,
  VALID_SOURCES,
  VALID_TABLE,
} from "./fixtures.fake.ts";

const { hasCode, permute, permuteExpected } = configParityOps;

export const registerCoreParityTests = (): void => {
  it.effect(
    "accepts cross-language constants, exact BigInt/decimal, enums, and tables with permutation-invariant digests",
    () =>
      Effect.gen(function* () {
        const baseline = C.evaluateConfigParitySeam(VALID_INPUT);
        assert.isTrue(baseline.accepted, JSON.stringify(baseline.violations));
        assert.strictEqual(baseline.violations.length, 0);
        assert.strictEqual(baseline.totals.symbols, VALID_TABLE.length);
        assert.strictEqual(baseline.totals.checkedSources, 4);
        assert.strictEqual(
          baseline.totals.bindings,
          baseline.totals.resolvedBindings
        );
        assert.strictEqual(baseline.accepted, baseline.violations.length === 0);
        assert.isTrue(
          Result.isSuccess(S.decodeResult(C.ConfigParityVerdict)(baseline))
        );
        assert.isTrue(
          Result.isFailure(
            S.decodeResult(C.ConfigParityVerdict)({
              ...baseline,
              accepted: false,
            })
          )
        );

        const roundtrip = C.evaluateConfigParitySeamJson(
          JSON.stringify(VALID_INPUT)
        );
        assert.deepStrictEqual(roundtrip, baseline);

        const verdict = yield* checkTape({
          seed: 0x5600_0001,
          runs: 40,
          gen: (t) => ({
            parityTable: Arr.map(
              permute(VALID_TABLE, (a, b) => t.int(a, b)),
              (sym) => {
                const expected = permuteExpected(sym.expected, (a, b) =>
                  t.int(a, b)
                );
                return {
                  ...sym,
                  bindings: permute(sym.bindings, (a, b) => t.int(a, b)),
                  ...(expected === undefined ? {} : { expected }),
                };
              }
            ),
            sources: permute(VALID_SOURCES, (a, b) => t.int(a, b)),
          }),
          prop: ({ parityTable, sources }) =>
            Effect.sync(() => {
              const permuted = C.evaluateConfigParitySeam({
                schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
                seamId: "clonkers-config-parity",
                parityTable,
                sources,
              });
              assert.isTrue(permuted.accepted);
              assert.strictEqual(permuted.inputDigest, baseline.inputDigest);
              assert.strictEqual(
                permuted.sourcesDigest,
                baseline.sourcesDigest
              );
              assert.strictEqual(
                permuted.verdictDigest,
                baseline.verdictDigest
              );
              assert.deepStrictEqual(permuted.bindings, baseline.bindings);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );

  it.effect(
    "detects Clonkers-style value, enum, table-order, pinned-expected, BigInt, and type drift with exact diffs",
    () =>
      Effect.sync(() => {
        const choicesDrift = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "choices-drift",
          parityTable: [
            {
              symbolId: "upgradeChoicesOffered",
              expected: { kind: "int", value: "2" },
              bindings: [
                {
                  extractor: "lean:Const",
                  sourcePath: "a.lean",
                  selector: "upgradeChoicesOffered",
                },
                {
                  extractor: "ts:export",
                  sourcePath: "a.ts",
                  selector: "upgradeChoicesOffered",
                },
              ],
            },
          ],
          sources: [
            {
              path: "a.lean",
              content: "def upgradeChoicesOffered : Nat := 2\n",
            },
            {
              path: "a.ts",
              content: "export const upgradeChoicesOffered = 3;\n",
            },
          ],
        });
        assert.isFalse(choicesDrift.accepted);
        assert.isTrue(hasCode(choicesDrift, "value-mismatch"));
        const v = choicesDrift.violations[0];
        assert.isDefined(v);
        assert.deepStrictEqual(v.expected, { kind: "int", value: "2" });
        assert.deepStrictEqual(v.actual, { kind: "int", value: "3" });

        const pinnedMismatch = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "pinned-mismatch",
          parityTable: [
            {
              symbolId: "upgradeChoicesOffered",
              expected: { kind: "int", value: "2" },
              bindings: [
                {
                  extractor: "lean:Const",
                  sourcePath: "a.lean",
                  selector: "upgradeChoicesOffered",
                },
                {
                  extractor: "ts:export",
                  sourcePath: "a.ts",
                  selector: "upgradeChoicesOffered",
                },
              ],
            },
          ],
          sources: [
            {
              path: "a.lean",
              content: "def upgradeChoicesOffered : Nat := 3\n",
            },
            {
              path: "a.ts",
              content: "export const upgradeChoicesOffered = 3;\n",
            },
          ],
        });
        assert.isFalse(pinnedMismatch.accepted);
        assert.strictEqual(pinnedMismatch.violations.length, 2);

        const bigIntDrift = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "bigint-drift",
          parityTable: [
            {
              symbolId: "bigId",
              bindings: [
                {
                  extractor: "rust:const",
                  sourcePath: "a.rs",
                  selector: "BIG_ID",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "a.json",
                  selector: "$.bigId",
                },
              ],
            },
          ],
          sources: [
            {
              path: "a.rs",
              content: "pub const BIG_ID: u64 = 9007199254740992;\n",
            },
            { path: "a.json", content: '{"bigId": 9007199254740993}' },
          ],
        });
        assert.isFalse(bigIntDrift.accepted);
        assert.isTrue(hasCode(bigIntDrift, "value-mismatch"));

        const typeStringVsInt = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "type-str-int",
          parityTable: [
            {
              symbolId: "x",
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
          sources: [
            { path: "a.ts", content: 'export const X = "2";\n' },
            { path: "a.json", content: '{"x": 2}' },
          ],
        });
        assert.isFalse(typeStringVsInt.accepted);
        assert.isTrue(hasCode(typeStringVsInt, "type-mismatch"));

        const typeIntVsDecimal = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "type-int-dec",
          parityTable: [
            {
              symbolId: "rate",
              bindings: [
                {
                  extractor: "rust:const",
                  sourcePath: "a.rs",
                  selector: "RATE",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "a.json",
                  selector: "$.rate",
                },
              ],
            },
          ],
          sources: [
            { path: "a.rs", content: "pub const RATE: u32 = 2;\n" },
            { path: "a.json", content: '{"rate": 2.0}' },
          ],
        });
        assert.isFalse(typeIntVsDecimal.accepted);
        assert.isTrue(hasCode(typeIntVsDecimal, "type-mismatch"));

        const typeBoolVsInt = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "type-bool-int",
          parityTable: [
            {
              symbolId: "flag",
              bindings: [
                {
                  extractor: "ts:export",
                  sourcePath: "a.ts",
                  selector: "FLAG",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "a.json",
                  selector: "$.flag",
                },
              ],
            },
          ],
          sources: [
            { path: "a.ts", content: "export const FLAG = true;\n" },
            { path: "a.json", content: '{"flag": 1}' },
          ],
        });
        assert.isFalse(typeBoolVsInt.accepted);
        assert.isTrue(hasCode(typeBoolVsInt, "type-mismatch"));

        const enumDrift = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "enum-drift",
          parityTable: [
            {
              symbolId: "outcome",
              bindings: [
                {
                  extractor: "rust:enum",
                  sourcePath: "a.rs",
                  selector: "Outcome",
                },
                {
                  extractor: "ts:export",
                  sourcePath: "a.ts",
                  selector: "Outcome",
                },
              ],
            },
          ],
          sources: [
            {
              path: "a.rs",
              content: "pub enum Outcome { Win = 1, Loss = 0 }\n",
            },
            {
              path: "a.ts",
              content: "export enum Outcome { Win = 2, Draw = 3 }\n",
            },
          ],
        });
        assert.isFalse(enumDrift.accepted);
        assert.isTrue(hasCode(enumDrift, "value-mismatch"));
        const enumMsg = enumDrift.violations[0]?.message ?? "";
        assert.include(enumMsg, "extra variant Draw=3");
        assert.include(enumMsg, "missing variant Loss=0");
        assert.include(enumMsg, "variant Win: expected 1, got 2");

        const orderedTableDrift = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "ordered-table",
          parityTable: [
            {
              symbolId: "rules",
              ordered: true,
              bindings: [
                {
                  extractor: "ts:export",
                  sourcePath: "a.ts",
                  selector: "RULES",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "a.json",
                  selector: "$.rules",
                },
              ],
            },
          ],
          sources: [
            { path: "a.ts", content: "export const RULES = { a: 1, b: 2 };\n" },
            { path: "a.json", content: '{"rules": {"b": 2, "a": 1}}' },
          ],
        });
        assert.isFalse(orderedTableDrift.accepted);
        assert.isTrue(hasCode(orderedTableDrift, "value-mismatch"));
        assert.include(
          orderedTableDrift.violations[0]?.message ?? "",
          "Table key order mismatch"
        );

        const unorderedTableSame = C.evaluateConfigParitySeam({
          schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
          seamId: "unordered-table",
          parityTable: [
            {
              symbolId: "rules",
              ordered: false,
              bindings: [
                {
                  extractor: "ts:export",
                  sourcePath: "a.ts",
                  selector: "RULES",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: "a.json",
                  selector: "$.rules",
                },
              ],
            },
          ],
          sources: [
            { path: "a.ts", content: "export const RULES = { a: 1, b: 2 };\n" },
            { path: "a.json", content: '{"rules": {"b": 2, "a": 1}}' },
          ],
        });
        assert.isTrue(unorderedTableSame.accepted);
      })
  );
};
