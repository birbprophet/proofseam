import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const permute = <T>(
  xs: ReadonlyArray<T>,
  nextInt: (min: number, max: number) => number
): ReadonlyArray<T> => {
  const out = [...xs];
  for (let i = out.length - 1; i > 0; i -= 1) {
    const j = nextInt(0, i);
    const tmp = out[i];
    const swap = out[j];
    if (tmp !== undefined && swap !== undefined) {
      out[i] = swap;
      out[j] = tmp;
    }
  }
  return out;
};

const permuteExpected = (
  expected: C.ParityValue | undefined,
  nextInt: (min: number, max: number) => number
): C.ParityValue | undefined => {
  if (expected === undefined) return undefined;
  if (expected.kind === "enum") {
    const variants = permute(expected.variants, nextInt);
    if (Arr.isReadonlyArrayNonEmpty(variants)) {
      return { ...expected, variants };
    }
  }
  if (expected.kind === "table") {
    return {
      ...expected,
      entries: permute(expected.entries, nextInt),
    };
  }
  return expected;
};

const VALID_LEAN = `
/-
  def upgradeChoicesOffered : Nat := 999
  /- nested comment with def matchOutcome := 123 -/
-/
-- def maxRetries : Nat := 888
def decoyDoc : String := "def upgradeChoicesOffered := 777"
def primeIdent' : Nat := 1
def charLiteral : Char := '\\''

namespace Game
  abbrev upgradeChoicesOffered : Nat := (2)
  private def maxCoins : Nat := 1_000
  def hexMask : Nat := 0xff
  def binFlag : Nat := 0b1010
  def octMode : Nat := 0o17
  def negDelta : Int := (-42)
  def critRate : Float := 1.50
  def enabled : Bool := true
  def label : String := "ok"
  def rewardTable : List (String × Nat) := [("win", 10), ("loss", 0)]
end Game
`;

const VALID_RUST = `
// const UPGRADE_CHOICES_OFFERED: u32 = 999;
/*
  const UPGRADE_CHOICES_OFFERED: u32 = 888;
  /* nested comment const MAX_COINS: u32 = 777; */
*/
const DECOY_STR: &str = r#"const UPGRADE_CHOICES_OFFERED: u32 = 666;"#;
const DECOY_BYTE: &[u8] = br#"const MAX_COINS: u32 = 555;"#;
const DECOY_CHAR: char = '\\'';
const DECOY_BCHAR: u8 = b'\\'';

pub const UPGRADE_CHOICES_OFFERED: u32 = 2;
pub const MAX_COINS: u64 = 1_000_u64;
pub const HEX_MASK: u32 = 0xff_u32;
pub const BIN_FLAG: u8 = 0b1010;
pub const OCT_MODE: u16 = 0o17;
pub const NEG_DELTA: i64 = -42i64;
pub const BIG_ID: u128 = 9007199254740993;
pub const CRIT_RATE: f64 = 1.50;
pub const WHOLE_RATE: f64 = 2f64;
pub const ENABLED: bool = true;
pub const LABEL: &str = r#"ok"#;

pub mod nested {
    pub const INNER_LIMIT: u32 = 7;
}

pub enum MatchOutcome {
    #[allow(dead_code)]
    Loss = 0,
    Draw = 1,
    Win = 2,
    Bonus = 0x10,
    Penalty = -1,
}

pub struct Borrowed<'a> {
    pub text: &'a str,
}
`;

const VALID_TS = `
export const upgradeChoicesOffered = 2 as const;
export const maxCoins: number = 1_000;
export const hexMask = 0xff;
export const binFlag = 0b1010;
export const octMode = 0o17;
export const negDelta = (-42) satisfies number;
export const bigId = 9007199254740993n;
export const critRate = 1.50;
export const enabled = true;
export const label = \`ok\`;
export const innerLimit = 7;
export const rewardTable = Object.freeze({
  loss: 0,
  win: 10,
} as const);
export enum MatchOutcome {
  Loss = 0,
  Draw,
  Win = 2,
  Bonus = 0x10,
  Penalty = -1,
}
`;

const VALID_JSON = `{
  "game": {
    "upgradeChoicesOffered": 2,
    "maxCoins": 1000,
    "hexMask": 255,
    "binFlag": 10,
    "octMode": 15,
    "negDelta": -42,
    "bigId": 9007199254740993,
    "critRate": 1.50,
    "wholeRate": 2.0,
    "enabled": true,
    "label": "ok",
    "items": [
      { "weight": 7 }
    ],
    "reward-table": {
      "win": 10,
      "loss": 0
    }
  }
}`;

const VALID_SOURCES: ReadonlyArray<C.ConfigParityInlineSource> = [
  { path: "lean/Game.lean", content: VALID_LEAN },
  { path: "rust/src/constants.rs", content: VALID_RUST },
  { path: "packages/shared/constants.ts", content: VALID_TS },
  { path: "config/game.json", content: VALID_JSON },
];

const VALID_TABLE: ReadonlyArray<C.ConfigParitySymbol> = [
  {
    symbolId: "upgradeChoicesOffered",
    expected: { kind: "int", value: "2" },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "Game.upgradeChoicesOffered",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "UPGRADE_CHOICES_OFFERED",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "upgradeChoicesOffered",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.upgradeChoicesOffered",
      },
    ],
  },
  {
    symbolId: "maxCoins",
    expected: { kind: "int", value: "1000" },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "Game.maxCoins",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "MAX_COINS",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "maxCoins",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "game.maxCoins",
      },
    ],
  },
  {
    symbolId: "hexMask",
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "hexMask",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "HEX_MASK",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "hexMask",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.hexMask",
      },
    ],
  },
  {
    symbolId: "binFlag",
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "binFlag",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "BIN_FLAG",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "binFlag",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.binFlag",
      },
    ],
  },
  {
    symbolId: "octMode",
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "octMode",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "OCT_MODE",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "octMode",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.octMode",
      },
    ],
  },
  {
    symbolId: "negDelta",
    expected: { kind: "int", value: "-42" },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "negDelta",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "NEG_DELTA",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "negDelta",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.negDelta",
      },
    ],
  },
  {
    symbolId: "bigId",
    expected: { kind: "int", value: "9007199254740993" },
    bindings: [
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "BIG_ID",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "bigId",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.bigId",
      },
    ],
  },
  {
    symbolId: "critRate",
    expected: { kind: "decimal", value: "1.5" },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "critRate",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "CRIT_RATE",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "critRate",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.critRate",
      },
    ],
  },
  {
    symbolId: "wholeRate",
    expected: { kind: "decimal", value: "2.0" },
    bindings: [
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "WHOLE_RATE",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.wholeRate",
      },
    ],
  },
  {
    symbolId: "enabled",
    expected: { kind: "bool", value: true },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "enabled",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "ENABLED",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "enabled",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.enabled",
      },
    ],
  },
  {
    symbolId: "label",
    expected: { kind: "string", value: "ok" },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "label",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "LABEL",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "label",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.label",
      },
    ],
  },
  {
    symbolId: "innerLimit",
    bindings: [
      {
        extractor: "rust:const",
        sourcePath: "rust/src/constants.rs",
        selector: "nested::INNER_LIMIT",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "innerLimit",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.items[0].weight",
      },
    ],
  },
  {
    symbolId: "matchOutcome",
    expected: {
      kind: "enum",
      variants: [
        { name: "Bonus", value: "16" },
        { name: "Draw", value: "1" },
        { name: "Loss", value: "0" },
        { name: "Penalty", value: "-1" },
        { name: "Win", value: "2" },
      ],
    },
    bindings: [
      {
        extractor: "rust:enum",
        sourcePath: "rust/src/constants.rs",
        selector: "MatchOutcome",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "MatchOutcome",
      },
    ],
  },
  {
    symbolId: "rewardTable",
    expected: {
      kind: "table",
      entries: [
        { key: "win", value: { kind: "int", value: "10" } },
        { key: "loss", value: { kind: "int", value: "0" } },
      ],
    },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "Game.rewardTable",
      },
      {
        extractor: "ts:export",
        sourcePath: "packages/shared/constants.ts",
        selector: "rewardTable",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: '$["game"]["reward-table"]',
      },
    ],
  },
];

const VALID_INPUT: C.ConfigParityInput = {
  schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
  seamId: "clonkers-config-parity",
  parityTable: VALID_TABLE,
  sources: VALID_SOURCES,
};

const hasCode = (
  verdict: C.ConfigParityVerdict,
  code: C.ConfigParityViolationCode
): boolean => Arr.some(verdict.violations, (v) => v.code === code);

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
            assert.strictEqual(permuted.sourcesDigest, baseline.sourcesDigest);
            assert.strictEqual(permuted.verdictDigest, baseline.verdictDigest);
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
          { path: "a.lean", content: "def upgradeChoicesOffered : Nat := 2\n" },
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
          { path: "a.lean", content: "def upgradeChoicesOffered : Nat := 3\n" },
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
              { extractor: "rust:const", sourcePath: "a.rs", selector: "RATE" },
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
              { extractor: "ts:export", sourcePath: "a.ts", selector: "FLAG" },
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
          { path: "a.rs", content: "pub enum Outcome { Win = 1, Loss = 0 }\n" },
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
              { extractor: "ts:export", sourcePath: "a.ts", selector: "RULES" },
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
              { extractor: "ts:export", sourcePath: "a.ts", selector: "RULES" },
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
          src: "pub const X: u32 = 2;\nmod m { pub const X: u32 = 2; }\n",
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
                { extractor: "ts:export", sourcePath: "big.ts", selector: "X" },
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
