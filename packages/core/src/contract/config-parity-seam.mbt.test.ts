import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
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
        selector: "Game.hexMask",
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
        selector: "Game.binFlag",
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
        selector: "Game.octMode",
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
        selector: "Game.negDelta",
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
        selector: "Game.critRate",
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
        selector: "Game.enabled",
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
        selector: "Game.label",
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
          { path: "a.lean", content: "namespace A\ndef X : Nat := 2\nend A\n" },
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

it.effect(
  "hardens Rust scope nesting, cfg fail-closed, duplicate discriminants, radix f32 literals, and enum ident bounds",
  () =>
    Effect.sync(() => {
      const evalRustConst = (src: string, selector: string, jsonVal: string) =>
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

      const hexF32 = evalRustConst("pub const X: u32 = 0xf32;\n", "X", "3890");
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
                  { extractor: "ts:export", sourcePath: "a.ts", selector: "X" },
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

      const longMember = Str.repeat(C.MAX_CONFIG_PARITY_SYMBOL_LENGTH + 1)("B");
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
            content: "pub const X: u32 = 2;\nmod f { pub const X: u32 = 9; }\n",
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
          { path: "a.lean", content: "namespace A\ndef X : Nat := 2\nend A\n" },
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
        { src: "pub const X: f32 = 16777217.0;\n", json: '{"s": 16777217.0}' },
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
                  { extractor: "ts:export", sourcePath: "a.ts", selector: "E" },
                  { extractor: "ts:export", sourcePath: "b.ts", selector: "E" },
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

interface WireSource {
  readonly path: string;
  readonly content: string;
}

const wireInput = (sources: ReadonlyArray<WireSource>) => ({
  schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
  seamId: "wire",
  parityTable: [
    {
      symbolId: "E",
      wireEnum: true,
      bindings: Arr.map(sources, ({ path }) =>
        Str.endsWith(".json")(path)
          ? {
              id: path,
              extractor: "json:jsonpath",
              sourcePath: path,
              selector: "$.e",
            }
          : {
              id: path,
              extractor: "ts:export",
              sourcePath: path,
              selector: "E",
            }
      ),
    },
  ],
  sources,
});

const encodedLiteral = S.encodeSync(S.Literal("x"));

const schemaExport = (call: string) =>
  `import * as S from "effect/Schema"; export const E = S.${call};`;

it.effect(
  "models every wire enum pair under permutations and single source changes",
  () =>
    Effect.gen(function* () {
      const result = yield* checkTape({
        seed: 0x665_0001,
        runs: 36,
        gen: (t) => ({
          width: t.int(2, 6),
          prefix: t.int(0, 1000),
          fault: t.int(-1, 4),
          order: permute([0, 1, 2, 3, 4], (a, b) => t.int(a, b)),
        }),
        prop: ({ width, prefix, fault, order }) =>
          Effect.sync(() => {
            const model = Arr.map(order, (i) => {
              const values = Arr.makeBy(
                width,
                (j) =>
                  `v${String(prefix)}_${String(j)}${i === fault && j === 0 ? "x" : ""}`
              );
              const names = Arr.makeBy(width, (j) => `K${String(j)}`);
              const pairs = Arr.map(
                names,
                (name, j) => [name, values[j]] as const
              );
              const serialized = JSON.stringify(values);
              const labels = Arr.map(values, (v) => JSON.stringify(v));
              const named = i === 0 || i === 1;
              const path = String(i) + (i === 0 || i === 2 ? ".json" : ".ts");
              let content: string;
              if (i === 0)
                content = JSON.stringify({ e: Rec.fromEntries(pairs) });
              else if (i === 1)
                content = `export enum E {${Arr.join(
                  Arr.map(pairs, ([k, v]) => k + "=" + JSON.stringify(v)),
                  ","
                )}}`;
              else if (i === 2) content = JSON.stringify({ e: values });
              else if (i === 3)
                content = "export type E=" + Arr.join(labels, "|");
              else {
                content = schemaExport(`Literals(${serialized})`);
                const encode = S.encodeSync(S.Literals(values));
                for (const value of values)
                  assert.strictEqual(encode(value), value);
              }
              return { path, content, values, named, pairs };
            });
            const evaluate = (rows: typeof model) =>
              C.evaluateConfigParitySeam(
                wireInput(
                  Arr.map(rows, ({ path, content }) => ({ path, content }))
                )
              );
            const all = evaluate(model);
            assert.deepStrictEqual(all, evaluate(Arr.reverse(model)));
            assert.isTrue(S.is(C.ConfigParityVerdict)(all));
            let count = 0;
            for (const left of model)
              for (const right of model) {
                if (left.path >= right.path) continue;
                const agrees =
                  left.named && right.named
                    ? JSON.stringify(left.pairs) === JSON.stringify(right.pairs)
                    : Arr.every(left.values, (value) =>
                        Arr.contains(right.values, value)
                      );
                const pair = evaluate([left, right]);
                assert.strictEqual(
                  pair.accepted,
                  agrees,
                  JSON.stringify(pair.violations)
                );
                if (!agrees) {
                  count += 1;
                  assert.strictEqual(pair.violations.length, 1);
                  assert.strictEqual(
                    pair.violations[0]?.code,
                    "value-mismatch"
                  );
                  for (const finding of pair.violations)
                    assert.deepInclude(all.violations, finding);
                }
              }
            assert.strictEqual(all.violations.length, count);
            assert.strictEqual(all.accepted, count === 0);
          }),
      });
      assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
    })
);

it.effect(
  "preserves member associations through value only wire enum sources",
  () =>
    Effect.sync(() => {
      const list = { path: "a.json", content: '{"e":["y","x"]}' };
      const first = { path: "b.ts", content: 'export enum E {A="x",B="y"}' };
      const swapped = { path: "c.ts", content: 'export enum E {A="y",B="x"}' };
      const pair = C.evaluateConfigParitySeam(wireInput([list, first]));
      assert.isTrue(pair.accepted);
      assert.deepStrictEqual(
        Arr.map(pair.bindings, (b) => b.memberNames),
        ["unavailable", "not-compared"]
      );
      for (const other of [
        swapped,
        { path: "c.json", content: '{"e":{"A":"y","B":"x"}}' },
      ]) {
        const drift = C.evaluateConfigParitySeam(
          wireInput([list, first, other])
        );
        assert.isFalse(drift.accepted);
        assert.strictEqual(drift.violations.length, 1);
        assert.strictEqual(drift.violations[0]?.code, "value-mismatch");
        assert.strictEqual(
          Arr.filter(
            drift.bindings,
            (b) => !b.ok && b.memberNames === "compared"
          ).length,
          2
        );
      }
      const input = wireInput([list, first]);
      const duplicate = C.evaluateConfigParitySeam({
        ...input,
        parityTable: [
          {
            symbolId: "E",
            wireEnum: true,
            bindings: [
              input.parityTable[0]?.bindings[0],
              {
                extractor: "json:jsonpath",
                sourcePath: list.path,
                selector: '$["e"]',
              },
            ],
          },
        ],
      });
      assert.include(
        Arr.map(duplicate.violations, (v) => v.code),
        "duplicate-binding"
      );
      assert.strictEqual(duplicate.bindings.length, 1);
    })
);

it.effect(
  "checks Effect literal arity and refuses unresolved wire enum declarations",
  () =>
    Effect.sync(() => {
      const literal = schemaExport('Literal("x")');
      const list = {
        path: "a.json",
        content: JSON.stringify({ e: [encodedLiteral("x")] }),
      };
      const check = (content: string) =>
        C.evaluateConfigParitySeam(
          wireInput([list, { path: "b.ts", content }])
        );
      assert.isTrue(check(literal).accepted);
      const object = 'export const E = {A:"x", "B":"y"} as const;';
      const namedInput = (content: string) =>
        wireInput([
          { ...list, content: '{"e":{"A":"x","B":"y"}}' },
          { path: "b.ts", content },
        ]);
      const patched = C.evaluateConfigParitySeam(
        namedInput(
          'export const E={A:"x",B:"y"} as const, patch=Object.assign(E,{A:"z"});'
        )
      );
      assert.isFalse(patched.accepted);
      assert.strictEqual(patched.violations[0]?.sourcePath, "b.ts");
      assert.strictEqual(patched.violations[0]?.code, "unparseable-expression");
      const wire = namedInput(object);
      const legacy = C.evaluateConfigParitySeam({
        ...wire,
        parityTable: Arr.map(wire.parityTable, ({ symbolId, bindings }) => ({
          symbolId,
          bindings,
        })),
      });
      assert.isTrue(legacy.accepted);
      assert.notStrictEqual(
        C.evaluateConfigParitySeam(wire).inputDigest,
        legacy.inputDigest
      );
      const literals = schemaExport('Literals(["x","y"])');
      const companion = "export type E = typeof E.Type;";
      for (const content of [
        object,
        literals + companion,
        schemaExport('Literals(["x","y"] as const)'),
        '"use strict"; export enum E {A="x", B="y"}',
      ]) {
        const verdict = C.evaluateConfigParitySeam(namedInput(content));
        assert.isTrue(verdict.accepted, content);
        assert.strictEqual(
          verdict.bindings[0]?.memberNames,
          content === object || Str.startsWith('"use strict"')(content)
            ? "compared"
            : "not-compared"
        );
      }
      for (const source of [
        Str.replace("import *", "import typeof *")(literal),
        Str.replace("* as S", "S")(literal),
        Str.replace("const E", "let E")(literal),
        Str.replace("const E", "declare const E")(literal),
        Str.replace("const E", "const E: unknown")(literal),
        Str.replace("S.Literal", "S[Literal]")(literal),
        schemaExport('Literal<"x">("x")'),
        schemaExport('Literals(["x"] as any)'),
        literal + companion + "E.reset();",
        literal + "export type E = typeof Other.Type;",
        object + "E.A = 'z';",
        object + "Object.assign(E, {});",
        Str.replace("as const", "as any")(object),
        Str.replace("A:", '["A"]:')(object),
        'export {E} from "./other";',
        'export declare type E="x";',
        'export declare enum E {A="x"}',
        'export const enum E {A="x"}',
        'export enum E {A="x","A"="y"}',
        'export enum E {A="x",B="x"}',
        schemaExport('Literal("x","y")'),
        schemaExport('Literals(["x","x"])'),
        schemaExport("Literals([...xs])"),
        schemaExport('Literal("x").pipe(S.decodeTo(S.String))'),
        Str.replace("effect/Schema", "local")(literal),
        Str.replace("S.Literal", "T.Literal")(literal),
        Str.replace("import *", "import type *")(literal),
        'const S={Literal:()=>0};export const E=S.Literal("x");',
        literal + "Object.assign(E,{});",
        'export enum E { A="x" } E.A="y";',
        'export type E<T>="x"',
        "export enum E {A=1}",
        'export type E="x"|',
        "export type E=" +
          Str.repeat(25_000)("(") +
          '"x"' +
          Str.repeat(25_000)(")"),
      ]) {
        const verdict = check(source);
        assert.isFalse(verdict.accepted);
        assert.strictEqual(verdict.violations[0]?.sourcePath, "b.ts");
        assert.strictEqual(
          verdict.violations[0]?.code,
          "unparseable-expression"
        );
      }
      for (const content of [
        '{"e":[]}',
        '{"e":["x","x"]}',
        '{"e":[1]}',
        '{"e":{"A":"x","A":"y"}}',
        '{"e":["x"]',
        '{"e":' + Str.repeat(5000)("[") + Str.repeat(5000)("]") + "}",
      ]) {
        const verdict = C.evaluateConfigParitySeam(
          wireInput([
            { ...list, content },
            { path: "b.ts", content: literal },
          ])
        );
        assert.isFalse(verdict.accepted);
        assert.strictEqual(verdict.violations[0]?.sourcePath, list.path);
      }
      const depth = C.MAX_CONFIG_PARITY_VALUE_DEPTH;
      const deep = C.evaluateConfigParitySeam(
        wireInput([
          {
            ...list,
            content:
              '{"e":' +
              Str.repeat(depth)("[") +
              '"x"' +
              Str.repeat(depth)("]") +
              "}",
          },
          { path: "b.ts", content: literal },
        ])
      );
      assert.strictEqual(
        deep.violations[0]?.message,
        "JSON nesting depth exceeded"
      );
    })
);

it.effect(
  "checks wire symbol options and distinguishes Unicode spellings",
  () =>
    Effect.sync(() => {
      const input = wireInput([
        { path: "a.json", content: '{"e":["e\u0301"]}' },
        { path: "b.ts", content: 'export enum E { A="\u00e9" }' },
      ]);
      for (const [text, code] of [
        ["e\u0301", "U+0301"],
        ["[U+00E9]", "U+005B"],
        ["😀", "U+1F600"],
      ] as const) {
        const verdict = C.evaluateConfigParitySeam(
          wireInput([
            { path: "a.json", content: JSON.stringify({ e: [text] }) },
            { path: "b.ts", content: 'export enum E { A="\u00e9" }' },
          ])
        );
        for (const cp of ["U+00E9", code])
          assert.include(verdict.violations[0]?.message ?? "", cp);
      }
      const bindings = input.parityTable[0]?.bindings ?? [];
      for (const options of [
        { ordered: false },
        { ordered: true },
        { expected: { kind: "bool", value: true } },
      ]) {
        for (const selected of [bindings, [], Arr.take(bindings, 1)]) {
          const result = C.evaluateConfigParitySeam({
            ...input,
            sources: selected.length === 1 ? [] : input.sources,
            parityTable: [
              { symbolId: "E", wireEnum: true, bindings: selected, ...options },
            ],
          });
          assert.deepStrictEqual(result.violations, [
            {
              code: "invalid-input",
              symbolId: "E",
              message: "Wire enums do not support expected or ordered",
            },
          ]);
        }
      }
      for (const extractor of ["rust:enum", "rust:const", "lean:Const"]) {
        const result = C.evaluateConfigParitySeam({
          ...input,
          parityTable: [
            {
              symbolId: "E",
              wireEnum: true,
              bindings: Arr.map(bindings, (b) => ({ ...b, extractor })),
            },
          ],
        });
        assert.strictEqual(
          result.violations[0]?.message,
          "Unsupported wire enum extractor"
        );
      }
    })
);
