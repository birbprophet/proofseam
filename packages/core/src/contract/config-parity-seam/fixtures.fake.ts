import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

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

export const VALID_LEAN = `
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

export const VALID_SOURCES: ReadonlyArray<C.ConfigParityInlineSource> = [
  { path: "lean/Game.lean", content: VALID_LEAN },
  { path: "rust/src/constants.rs", content: VALID_RUST },
  { path: "packages/shared/constants.ts", content: VALID_TS },
  { path: "config/game.json", content: VALID_JSON },
];

export const VALID_TABLE: ReadonlyArray<C.ConfigParitySymbol> = [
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

export const VALID_INPUT: C.ConfigParityInput = {
  schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
  seamId: "clonkers-config-parity",
  parityTable: VALID_TABLE,
  sources: VALID_SOURCES,
};

const hasCode = (
  verdict: C.ConfigParityVerdict,
  code: C.ConfigParityViolationCode
): boolean => Arr.some(verdict.violations, (v) => v.code === code);

export const configParityOps = { hasCode, permute, permuteExpected };
