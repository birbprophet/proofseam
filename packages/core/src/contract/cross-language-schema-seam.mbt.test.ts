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

const toBase64 = (bytes: ReadonlyArray<number>): string =>
  Buffer.from(bytes).toString("base64");

const toRustByteLit = (bytes: ReadonlyArray<number>): string =>
  `[${Arr.join(
    Arr.map(bytes, (b) => String(b)),
    ", "
  )}]`;

const toTsByteLit = (bytes: ReadonlyArray<number>): string =>
  `new Uint8Array([${Arr.join(
    Arr.map(bytes, (b) => String(b)),
    ", "
  )}])`;

const at = <T>(xs: ReadonlyArray<T>, idx: number): T => {
  const v = xs[idx];
  if (v === undefined) throw new Error(`missing fixture at ${String(idx)}`);
  return v;
};

const hasCode = (
  verdict: C.CrossLanguageSchemaVerdict,
  code: C.CrossLanguageViolationCode
): boolean => Arr.some(verdict.violations, (v) => v.code === code);

const codesForItem = (
  verdict: C.CrossLanguageSchemaVerdict,
  itemId: string
): ReadonlyArray<C.CrossLanguageViolationCode> =>
  Arr.dedupe(
    Arr.map(
      Arr.filter(verdict.violations, (v) => v.itemId === itemId),
      (v) => v.code
    )
  );

const BASE_RUST = `
pub const MAX_ITEMS: u32 = 42;
pub const BIG_ID: u64 = 9007199254740993;
pub const SMALL_U64: u64 = 100;
pub const RATIO: f64 = 1.5;
pub const ENABLED: bool = true;
pub const LABEL: &str = "alpha";
pub const MAGIC: [u8; 4] = [1, 2, 250, 255];

#[repr(u8)]
pub enum Status {
    Pending = 0,
    Active = 1 as u8,
    Closed = 2,
    Wrapped = -1i8 as u8,
}

#[serde(rename_all = "snake_case")]
pub enum Mode {
    FastTrack,
    #[serde(rename = "safe_mode")]
    Safe,
}

#[serde(tag = "kind")]
pub enum Event {
    Ping { seq: u32 },
    Pong,
}

#[serde(tag = "t", content = "c")]
pub enum Framed {
    Data { len: u32 },
    Done,
}

#[serde(untagged)]
pub enum RawMsg {
    Text(String),
    Num(u32),
}

#[serde(rename_all = "camelCase")]
pub struct Meta {
    pub retry_count: u32,
    pub tag_label: String,
}

#[serde(rename_all = "camelCase")]
pub struct Envelope {
    pub req_id: u32,
    pub title: String,
    pub note: Option<String>,
    #[serde(default)]
    pub flag: bool,
    pub payload: Vec<u8>,
    pub tags: Vec<String>,
    pub meta: Meta,
}
`;

const BASE_TS = `
import * as S from "effect/Schema";

export const maxItems = 42;
export const bigId = 9007199254740993n;
export const smallU64: number = 100;
export const ratio = 1.5;
export const enabled = true;
export const label = "alpha";
export const magic = new Uint8Array([1, 2, 250, 255]);

export enum Status {
  Pending = 0,
  Active = 1,
  Closed,
  Wrapped = 255,
}

export const StatusObj = {
  Pending: 0,
  Active: 1,
  Closed: 2,
  Wrapped: 255,
} as const;

export type ModeUnion = "fast_track" | "safe_mode";
export const ModeEffect = S.Literals(["fast_track", "safe_mode"]);
export const ModeLiteral = S.Literal("fast_track", "safe_mode");

export type EventUnion =
  | { kind: "Ping"; seq: number }
  | { kind: "Pong" };

export interface Meta {
  retryCount: number;
  tagLabel: string;
}

export interface Envelope {
  reqId: number;
  title: string;
  note: string | null;
  flag?: boolean;
  payload: Uint8Array;
  tags: string[];
  meta: Meta;
}

export const EnvelopeEffect = S.Struct({
  reqId: S.Number,
  title: S.String,
  note: S.NullOr(S.String),
  flag: S.optional(S.Boolean),
  payload: S.Uint8Array,
  tags: S.Array(S.String),
  meta: S.Struct({
    retryCount: S.Number,
    tagLabel: S.String,
  }),
});
`;

const BASE_JSON = `{
  "maxItems": 42,
  "bigId": 9007199254740993,
  "smallU64": 100,
  "ratio": 1.5,
  "enabled": true,
  "label": "alpha",
  "magic": { "$bytes": "${toBase64([1, 2, 250, 255])}" },
  "statusMap": {
    "Pending": 0,
    "Active": 1,
    "Closed": 2,
    "Wrapped": 255
  },
  "modeList": ["fast_track", "safe_mode"],
  "envelope": {
    "type": "object",
    "required": ["reqId", "title", "note", "payload", "tags", "meta"],
    "properties": {
      "reqId": { "type": "u32" },
      "title": { "type": "string" },
      "note": { "type": ["string", "null"] },
      "flag": { "type": "boolean" },
      "payload": { "type": "bytes" },
      "tags": { "type": "array", "items": { "type": "string" } },
      "meta": {
        "type": "object",
        "required": ["retryCount", "tagLabel"],
        "properties": {
          "retryCount": { "type": "u32" },
          "tagLabel": { "type": "string" }
        }
      }
    }
  }
}`;

const BASE_YAML = `
maxItems: 42
bigId: 9007199254740993
smallU64: 100
ratio: 1.5
enabled: true
label: "alpha"
magic: !!binary ${toBase64([1, 2, 250, 255])}
statusMap:
  Pending: 0
  Active: 1
  Closed: 2
  Wrapped: 255
modeList:
  - fast_track
  - safe_mode
envelope:
  type: object
  required:
    - reqId
    - title
    - note
    - payload
    - tags
    - meta
  properties:
    reqId:
      type: u32
    title:
      type: string
    note:
      type: string
      nullable: true
    flag:
      type: boolean
    payload:
      type: bytes
    tags:
      type: array
      items:
        type: string
    meta:
      type: object
      required:
        - retryCount
        - tagLabel
      properties:
        retryCount:
          type: u32
        tagLabel:
          type: string
`;

const BASE_ITEMS: ReadonlyArray<C.CrossLanguageSchemaItem> = [
  {
    itemId: "maxItems",
    kind: "constant",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "MAX_ITEMS" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "maxItems",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.maxItems",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.maxItems",
      },
    ],
  },
  {
    itemId: "bigId",
    kind: "constant",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "BIG_ID" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "bigId",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.bigId",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.bigId",
      },
    ],
  },
  {
    itemId: "smallU64",
    kind: "constant",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "SMALL_U64" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "smallU64",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.smallU64",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.smallU64",
      },
    ],
  },
  {
    itemId: "ratio",
    kind: "constant",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "RATIO" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "ratio",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.ratio",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.ratio",
      },
    ],
  },
  {
    itemId: "enabled",
    kind: "constant",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "ENABLED" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "enabled",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.enabled",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.enabled",
      },
    ],
  },
  {
    itemId: "label",
    kind: "constant",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "LABEL" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "label",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.label",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.label",
      },
    ],
  },
  {
    itemId: "magic",
    kind: "constant",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "MAGIC" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "magic",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.magic",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.magic",
      },
    ],
  },
  {
    itemId: "status",
    kind: "enum",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "Status" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "Status",
      },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "StatusObj",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.statusMap",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.statusMap",
      },
    ],
  },
  {
    itemId: "mode",
    kind: "enum",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "Mode" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "ModeUnion",
      },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "ModeEffect",
      },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "ModeLiteral",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.modeList",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.modeList",
      },
    ],
  },
  {
    itemId: "event",
    kind: "enum",
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "Event" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "EventUnion",
      },
    ],
  },
  {
    itemId: "envelope",
    kind: "schema",
    ordered: true,
    bindings: [
      { language: "rust", sourcePath: "src/schema.rs", selector: "Envelope" },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "Envelope",
      },
      {
        language: "typescript",
        sourcePath: "src/schema.ts",
        selector: "EnvelopeEffect",
      },
      {
        language: "json",
        sourcePath: "config/schema.json",
        selector: "$.envelope",
      },
      {
        language: "yaml",
        sourcePath: "config/schema.yaml",
        selector: "$.envelope",
      },
    ],
  },
];

const BASE_SOURCES: ReadonlyArray<C.CrossLanguageInlineSource> = [
  { path: "src/schema.rs", content: BASE_RUST },
  { path: "src/schema.ts", content: BASE_TS },
  { path: "config/schema.json", content: BASE_JSON },
  { path: "config/schema.yaml", content: BASE_YAML },
];

const BASE_CONTROLS: ReadonlyArray<C.CrossLanguagePlantedControl> = [
  {
    id: "ctrl-const-value",
    rule: "constant-value-mismatch",
    itemId: "maxItems",
    sourceOverrides: [
      {
        path: "config/schema.json",
        content: Str.replace('"maxItems": 42', '"maxItems": 43')(BASE_JSON),
      },
    ],
  },
  {
    id: "ctrl-const-type",
    rule: "constant-type-mismatch",
    itemId: "bigId",
    sourceOverrides: [
      {
        path: "src/schema.ts",
        content: Str.replace(
          "export const bigId = 9007199254740993n;",
          "export const bigId = 9007199254740992;"
        )(BASE_TS),
      },
    ],
  },
  {
    id: "ctrl-enum-missing",
    rule: "enum-missing-variant",
    itemId: "mode",
    sourceOverrides: [
      {
        path: "config/schema.yaml",
        content: Str.replace(
          "modeList:\n  - fast_track\n  - safe_mode",
          "modeList:\n  - fast_track"
        )(BASE_YAML),
      },
    ],
  },
  {
    id: "ctrl-enum-extra",
    rule: "enum-extra-variant",
    itemId: "mode",
    sourceOverrides: [
      {
        path: "config/schema.yaml",
        content: Str.replace(
          "modeList:\n  - fast_track\n  - safe_mode",
          "modeList:\n  - fast_track\n  - safe_mode\n  - turbo"
        )(BASE_YAML),
      },
    ],
  },
  {
    id: "ctrl-enum-renamed",
    rule: "enum-renamed-variant",
    itemId: "status",
    sourceOverrides: [
      {
        path: "config/schema.json",
        content: Str.replace('"Active": 1,', '"Running": 1,')(BASE_JSON),
      },
    ],
  },
  {
    id: "ctrl-enum-renumbered",
    rule: "enum-renumbered-variant",
    itemId: "status",
    sourceOverrides: [
      {
        path: "config/schema.json",
        content: Str.replace('"Active": 1,', '"Active": 9,')(BASE_JSON),
      },
    ],
  },
  {
    id: "ctrl-enum-duplicate",
    rule: "enum-duplicate-variant",
    itemId: "mode",
    sourceOverrides: [
      {
        path: "config/schema.json",
        content: Str.replace(
          '"modeList": ["fast_track", "safe_mode"]',
          '"modeList": ["fast_track", "safe_mode", "fast_track"]'
        )(BASE_JSON),
      },
    ],
  },
  {
    id: "ctrl-enum-tagging",
    rule: "enum-tagging-mismatch",
    itemId: "event",
    sourceOverrides: [
      {
        path: "src/schema.rs",
        content: Str.replace(
          '#[serde(tag = "kind")]',
          '#[serde(tag = "type")]'
        )(BASE_RUST),
      },
    ],
  },
  {
    id: "ctrl-schema-missing",
    rule: "schema-missing-field",
    itemId: "envelope",
    sourceOverrides: [
      {
        path: "src/schema.ts",
        content: Str.replace("  title: string;\n", "")(BASE_TS),
      },
    ],
  },
  {
    id: "ctrl-schema-extra",
    rule: "schema-extra-field",
    itemId: "envelope",
    sourceOverrides: [
      {
        path: "src/schema.ts",
        content: Str.replace(
          "  meta: Meta;\n}",
          "  meta: Meta;\n  extraField: string;\n}"
        )(BASE_TS),
      },
    ],
  },
  {
    id: "ctrl-schema-order",
    rule: "schema-field-order-mismatch",
    itemId: "envelope",
    sourceOverrides: [
      {
        path: "src/schema.ts",
        content: Str.replace(
          "  reqId: number;\n  title: string;",
          "  title: string;\n  reqId: number;"
        )(BASE_TS),
      },
    ],
  },
  {
    id: "ctrl-schema-type",
    rule: "schema-field-type-mismatch",
    itemId: "envelope",
    sourceOverrides: [
      {
        path: "src/schema.ts",
        content: Str.replace("  title: string;", "  title: boolean;")(BASE_TS),
      },
    ],
  },
  {
    id: "ctrl-schema-opt-null",
    rule: "schema-optional-nullable-mismatch",
    itemId: "envelope",
    sourceOverrides: [
      {
        path: "src/schema.ts",
        content: Str.replace(
          "  note: string | null;",
          "  note?: string;"
        )(BASE_TS),
      },
    ],
  },
  {
    id: "ctrl-schema-default",
    rule: "schema-default-mismatch",
    itemId: "envelope",
    sourceOverrides: [
      {
        path: "config/schema.json",
        content: Str.replace(
          '"flag": { "type": "boolean" }',
          '"flag": { "type": "boolean", "default": true }'
        )(BASE_JSON),
      },
    ],
  },
  {
    id: "ctrl-strict-format",
    rule: "strict-format-violation",
    itemId: "enabled",
    sourceOverrides: [
      {
        path: "config/schema.yaml",
        content: Str.replace("enabled: true", "enabled: no")(BASE_YAML),
      },
    ],
  },
  {
    id: "ctrl-unevaluable",
    rule: "unevaluable-source",
    itemId: "maxItems",
    sourceOverrides: [
      {
        path: "src/schema.rs",
        content: Str.replace(
          "pub const MAX_ITEMS: u32 = 42;",
          '#[cfg(feature = "alt")]\npub const MAX_ITEMS: u32 = 42;'
        )(BASE_RUST),
      },
    ],
  },
];

const ensureParser = Effect.promise(async () => {
  const ready = await C.prepareCrossLanguageSchemaParser();
  assert.isTrue(
    Result.isSuccess(ready),
    Result.isFailure(ready) ? ready.failure : ""
  );
});

it.effect(
  "accepts matching Rust, TypeScript, Effect Schema, JSON, and YAML declarations with all planted controls and permutation-invariant digests",
  () =>
    Effect.gen(function* () {
      yield* ensureParser;
      const baseInput: C.CrossLanguageSchemaInput = {
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "cross-lang-base",
        items: BASE_ITEMS,
        controls: BASE_CONTROLS,
        sources: BASE_SOURCES,
      };
      const baseVerdict = C.evaluateCrossLanguageSchemaSeam(baseInput);
      assert.isTrue(
        baseVerdict.accepted,
        JSON.stringify(baseVerdict.violations)
      );
      assert.strictEqual(baseVerdict.totals.items, BASE_ITEMS.length);
      assert.strictEqual(baseVerdict.totals.checkedItems, BASE_ITEMS.length);
      assert.strictEqual(baseVerdict.totals.uncheckedItems, 0);
      assert.strictEqual(baseVerdict.totals.constants, 7);
      assert.strictEqual(baseVerdict.totals.enums, 3);
      assert.strictEqual(baseVerdict.totals.schemas, 1);
      assert.strictEqual(baseVerdict.totals.controls, BASE_CONTROLS.length);
      assert.strictEqual(
        baseVerdict.totals.passedControls,
        BASE_CONTROLS.length
      );
      assert.strictEqual(baseVerdict.totals.checkedSources, 4);
      assert.isTrue(S.is(C.CrossLanguageSchemaVerdict)(baseVerdict));

      const jsonRes = C.evaluateCrossLanguageSchemaSeamJson(
        JSON.stringify(baseInput)
      );
      assert.isTrue(jsonRes.accepted);
      assert.strictEqual(jsonRes.verdictDigest, baseVerdict.verdictDigest);

      const extRes = C.evaluateCrossLanguageSchemaSeamWithSources({
        input: {
          schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
          seamId: "cross-lang-base",
          items: BASE_ITEMS,
          controls: BASE_CONTROLS,
        },
        sources: BASE_SOURCES,
      });
      assert.isTrue(extRes.accepted);
      assert.strictEqual(extRes.sourcesDigest, baseVerdict.sourcesDigest);

      const permVerdict = yield* checkTape({
        seed: 66501,
        runs: 16,
        gen: (t) => ({
          items: Arr.map(
            permute(BASE_ITEMS, (a, b) => t.int(a, b)),
            (item) => ({
              ...item,
              bindings: permute(item.bindings, (a, b) => t.int(a, b)),
            })
          ),
          controls: permute(BASE_CONTROLS, (a, b) => t.int(a, b)),
          sources: permute(BASE_SOURCES, (a, b) => t.int(a, b)),
        }),
        prop: ({ items, controls, sources }) =>
          Effect.sync(() => {
            const v = C.evaluateCrossLanguageSchemaSeam({
              ...baseInput,
              items,
              controls,
              sources,
            });
            assert.isTrue(v.accepted, JSON.stringify(v.violations));
            assert.strictEqual(v.inputDigest, baseVerdict.inputDigest);
            assert.strictEqual(v.sourcesDigest, baseVerdict.sourcesDigest);
            assert.strictEqual(v.verdictDigest, baseVerdict.verdictDigest);
            assert.strictEqual(v.totals.checkedItems, BASE_ITEMS.length);
          }),
      });
      assert.strictEqual(
        permVerdict._tag,
        "Passed",
        JSON.stringify(permVerdict)
      );
    })
);

it.effect(
  "generated abstract schemas agree across Rust, TypeScript, JSON, and YAML and each single mutation matches the reference oracle finding",
  () =>
    Effect.gen(function* () {
      yield* ensureParser;
      const SERDE_CASES = [
        "snake_case",
        "camelCase",
        "kebab-case",
        "SCREAMING_SNAKE_CASE",
      ] as const;
      const wireOf = (
        words: ReadonlyArray<string>,
        rule: (typeof SERDE_CASES)[number]
      ): string => {
        switch (rule) {
          case "snake_case":
            return Arr.join(words, "_");
          case "SCREAMING_SNAKE_CASE":
            return Arr.join(Arr.map(words, Str.toUpperCase), "_");
          case "kebab-case":
            return Arr.join(words, "-");
          case "camelCase":
            return Arr.join(
              Arr.map(words, (w, idx) =>
                idx === 0
                  ? w
                  : `${Str.toUpperCase(Str.slice(0, 1)(w))}${Str.slice(1)(w)}`
              ),
              ""
            );
        }
      };
      const pascalOf = (words: ReadonlyArray<string>): string =>
        Arr.join(
          Arr.map(
            words,
            (w) => `${Str.toUpperCase(Str.slice(0, 1)(w))}${Str.slice(1)(w)}`
          ),
          ""
        );

      const genVerdict = yield* checkTape({
        seed: 66502,
        runs: 12,
        gen: (t) => ({
          wideOffset: t.int(0, 5000),
          safeVal: t.int(1, 500),
          floatWhole: t.int(1, 50),
          boolVal: t.int(0, 1) === 1,
          bytes: [t.int(0, 255), t.int(0, 255), t.int(0, 255)] as const,
          serdeIdx: t.int(0, SERDE_CASES.length - 1),
          d1: t.int(0, 10),
          dGap: t.int(1, 10),
        }),
        prop: ({
          wideOffset,
          safeVal,
          floatWhole,
          boolVal,
          bytes,
          serdeIdx,
          d1,
          dGap,
        }) =>
          Effect.sync(() => {
            const wideVal = (9007199254740993n + BigInt(wideOffset)).toString(
              10
            );
            const floatStr = `${String(floatWhole)}.5`;
            const serdeCase = SERDE_CASES[serdeIdx] ?? "snake_case";
            const v1Words = ["first", "item"];
            const v2Words = ["second", "item"];
            const v1Wire = wireOf(v1Words, serdeCase);
            const v2Wire = wireOf(v2Words, serdeCase);
            const d2 = d1 + dGap;
            const rs = `
pub const SAFE_N: u32 = ${String(safeVal)};
pub const WIDE_N: u64 = ${wideVal};
pub const SCALE_F: f64 = ${floatStr};
pub const FLAG_B: bool = ${String(boolVal)};
pub const RAW_BYTES: [u8; 3] = ${toRustByteLit(bytes)};

#[repr(u8)]
pub enum Code {
    Alpha = ${String(d1)} as u8,
    Beta = ${String(d2)},
}

#[serde(rename_all = "${serdeCase}")]
pub enum Kind {
    ${pascalOf(v1Words)},
    ${pascalOf(v2Words)},
}

#[serde(rename_all = "camelCase")]
pub struct Msg {
    pub seq_num: u32,
    pub note_text: Option<String>,
    #[serde(default)]
    pub opt_val: bool,
    pub blob_data: Vec<u8>,
}
`;
            const ts = `
import * as S from "effect/Schema";

export const safeN = ${String(safeVal)};
export const wideN = ${wideVal}n;
export const scaleF = ${floatStr};
export const flagB = ${String(boolVal)};
export const rawBytes = ${toTsByteLit(bytes)};

export enum Code {
  Alpha = ${String(d1)},
  Beta = ${String(d2)},
}

export type Kind = "${v1Wire}" | "${v2Wire}";
export const KindSchema = S.Literals(["${v1Wire}", "${v2Wire}"]);

export const MsgSchema = S.Struct({
  seqNum: S.Number,
  noteText: S.NullOr(S.String),
  optVal: S.optional(S.Boolean),
  blobData: S.Uint8Array,
});
`;
            const jsonDoc = Str.replace(
              '"PLACEHOLDER_WIDE"',
              wideVal
            )(
              JSON.stringify({
                safeN: safeVal,
                wideN: "PLACEHOLDER_WIDE",
                scaleF: Number(floatStr),
                flagB: boolVal,
                rawBytes: { $bytes: toBase64(bytes) },
                code: { Alpha: d1, Beta: d2 },
                kind: [v1Wire, v2Wire],
                msg: {
                  type: "object",
                  required: ["seqNum", "noteText", "blobData"],
                  properties: {
                    seqNum: { type: "u32" },
                    noteText: { type: ["string", "null"] },
                    optVal: { type: "boolean" },
                    blobData: { type: "bytes" },
                  },
                },
              })
            );
            const yamlDoc = `
safeN: ${String(safeVal)}
wideN: ${wideVal}
scaleF: ${floatStr}
flagB: ${String(boolVal)}
rawBytes: !!binary ${toBase64(bytes)}
code:
  Alpha: ${String(d1)}
  Beta: ${String(d2)}
kind:
  - "${v1Wire}"
  - "${v2Wire}"
msg:
  type: object
  required:
    - seqNum
    - noteText
    - blobData
  properties:
    seqNum:
      type: u32
    noteText:
      type:
        - string
        - "null"
    optVal:
      type: boolean
    blobData:
      type: bytes
`;
            const genItems: ReadonlyArray<C.CrossLanguageSchemaItem> = [
              {
                itemId: "safeN",
                kind: "constant",
                bindings: [
                  { language: "rust", sourcePath: "g.rs", selector: "SAFE_N" },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "safeN",
                  },
                  {
                    language: "json",
                    sourcePath: "g.json",
                    selector: "$.safeN",
                  },
                  {
                    language: "yaml",
                    sourcePath: "g.yaml",
                    selector: "$.safeN",
                  },
                ],
              },
              {
                itemId: "wideN",
                kind: "constant",
                bindings: [
                  { language: "rust", sourcePath: "g.rs", selector: "WIDE_N" },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "wideN",
                  },
                  {
                    language: "json",
                    sourcePath: "g.json",
                    selector: "$.wideN",
                  },
                  {
                    language: "yaml",
                    sourcePath: "g.yaml",
                    selector: "$.wideN",
                  },
                ],
              },
              {
                itemId: "scaleF",
                kind: "constant",
                bindings: [
                  { language: "rust", sourcePath: "g.rs", selector: "SCALE_F" },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "scaleF",
                  },
                  {
                    language: "json",
                    sourcePath: "g.json",
                    selector: "$.scaleF",
                  },
                  {
                    language: "yaml",
                    sourcePath: "g.yaml",
                    selector: "$.scaleF",
                  },
                ],
              },
              {
                itemId: "flagB",
                kind: "constant",
                bindings: [
                  { language: "rust", sourcePath: "g.rs", selector: "FLAG_B" },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "flagB",
                  },
                  {
                    language: "json",
                    sourcePath: "g.json",
                    selector: "$.flagB",
                  },
                  {
                    language: "yaml",
                    sourcePath: "g.yaml",
                    selector: "$.flagB",
                  },
                ],
              },
              {
                itemId: "rawBytes",
                kind: "constant",
                bindings: [
                  {
                    language: "rust",
                    sourcePath: "g.rs",
                    selector: "RAW_BYTES",
                  },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "rawBytes",
                  },
                  {
                    language: "json",
                    sourcePath: "g.json",
                    selector: "$.rawBytes",
                  },
                  {
                    language: "yaml",
                    sourcePath: "g.yaml",
                    selector: "$.rawBytes",
                  },
                ],
              },
              {
                itemId: "code",
                kind: "enum",
                bindings: [
                  { language: "rust", sourcePath: "g.rs", selector: "Code" },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "Code",
                  },
                  {
                    language: "json",
                    sourcePath: "g.json",
                    selector: "$.code",
                  },
                  {
                    language: "yaml",
                    sourcePath: "g.yaml",
                    selector: "$.code",
                  },
                ],
              },
              {
                itemId: "kind",
                kind: "enum",
                bindings: [
                  { language: "rust", sourcePath: "g.rs", selector: "Kind" },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "Kind",
                  },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "KindSchema",
                  },
                  {
                    language: "json",
                    sourcePath: "g.json",
                    selector: "$.kind",
                  },
                  {
                    language: "yaml",
                    sourcePath: "g.yaml",
                    selector: "$.kind",
                  },
                ],
              },
              {
                itemId: "msg",
                kind: "schema",
                ordered: true,
                bindings: [
                  { language: "rust", sourcePath: "g.rs", selector: "Msg" },
                  {
                    language: "typescript",
                    sourcePath: "g.ts",
                    selector: "MsgSchema",
                  },
                  { language: "json", sourcePath: "g.json", selector: "$.msg" },
                  { language: "yaml", sourcePath: "g.yaml", selector: "$.msg" },
                ],
              },
            ];
            const genControls: ReadonlyArray<C.CrossLanguagePlantedControl> = [
              {
                id: "g-cv",
                rule: "constant-value-mismatch",
                itemId: "safeN",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      `safeN: ${String(safeVal)}`,
                      `safeN: ${String(safeVal + 1)}`
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-ct",
                rule: "constant-type-mismatch",
                itemId: "wideN",
                sourceOverrides: [
                  {
                    path: "g.ts",
                    content: Str.replace(
                      `export const wideN = ${wideVal}n;`,
                      "export const wideN = 9007199254740992;"
                    )(ts),
                  },
                ],
              },
              {
                id: "g-em",
                rule: "enum-missing-variant",
                itemId: "kind",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      `  - "${v1Wire}"\n  - "${v2Wire}"`,
                      `  - "${v1Wire}"`
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-ee",
                rule: "enum-extra-variant",
                itemId: "kind",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      `  - "${v1Wire}"\n  - "${v2Wire}"`,
                      `  - "${v1Wire}"\n  - "${v2Wire}"\n  - "extra"`
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-er",
                rule: "enum-renamed-variant",
                itemId: "code",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace("  Beta:", "  Gamma:")(yamlDoc),
                  },
                ],
              },
              {
                id: "g-en",
                rule: "enum-renumbered-variant",
                itemId: "code",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      `  Beta: ${String(d2)}`,
                      `  Beta: ${String(d2 + 1)}`
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-ed",
                rule: "enum-duplicate-variant",
                itemId: "kind",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      `  - "${v1Wire}"\n  - "${v2Wire}"`,
                      `  - "${v1Wire}"\n  - "${v2Wire}"\n  - "${v1Wire}"`
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-et",
                rule: "enum-tagging-mismatch",
                itemId: "code",
                sourceOverrides: [
                  {
                    path: "g.rs",
                    content: Str.replace(
                      "#[repr(u8)]",
                      "#[serde(untagged)]"
                    )(rs),
                  },
                ],
              },
              {
                id: "g-sm",
                rule: "schema-missing-field",
                itemId: "msg",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      "    blobData:\n      type: bytes\n",
                      ""
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-se",
                rule: "schema-extra-field",
                itemId: "msg",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      "    blobData:\n      type: bytes\n",
                      "    blobData:\n      type: bytes\n    extra:\n      type: string\n"
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-so",
                rule: "schema-field-order-mismatch",
                itemId: "msg",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      '    seqNum:\n      type: u32\n    noteText:\n      type:\n        - string\n        - "null"',
                      '    noteText:\n      type:\n        - string\n        - "null"\n    seqNum:\n      type: u32'
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-st",
                rule: "schema-field-type-mismatch",
                itemId: "msg",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      "    seqNum:\n      type: u32",
                      "    seqNum:\n      type: string"
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-sn",
                rule: "schema-optional-nullable-mismatch",
                itemId: "msg",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      '      type:\n        - string\n        - "null"',
                      "      type: string"
                    )(yamlDoc),
                  },
                ],
              },
              {
                id: "g-sd",
                rule: "schema-default-mismatch",
                itemId: "msg",
                sourceOverrides: [
                  {
                    path: "g.yaml",
                    content: Str.replace(
                      "    optVal:\n      type: boolean",
                      "    optVal:\n      type: boolean\n      default: false"
                    )(yamlDoc),
                  },
                ],
              },
            ];
            const baseSrcs = [
              { path: "g.rs", content: rs },
              { path: "g.ts", content: ts },
              { path: "g.json", content: jsonDoc },
              { path: "g.yaml", content: yamlDoc },
            ];
            const v = C.evaluateCrossLanguageSchemaSeam({
              schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
              seamId: "generated",
              items: genItems,
              controls: genControls,
              sources: baseSrcs,
            });
            assert.isTrue(v.accepted, JSON.stringify(v.violations));
            assert.strictEqual(v.totals.checkedItems, genItems.length);
            assert.strictEqual(v.totals.uncheckedItems, 0);

            const oracleCases: ReadonlyArray<{
              readonly itemId: string;
              readonly expectedCode: C.CrossLanguageViolationCode;
              readonly overridePath: string;
              readonly overrideContent: string;
            }> = [
              {
                itemId: "rawBytes",
                expectedCode: "constant-value-mismatch",
                overridePath: "g.ts",
                overrideContent: Str.replace(
                  toTsByteLit(bytes),
                  toTsByteLit([bytes[0] ^ 1, bytes[1], bytes[2]])
                )(ts),
              },
              {
                itemId: "wideN",
                expectedCode: "constant-type-mismatch",
                overridePath: "g.ts",
                overrideContent: Str.replace(
                  `export const wideN = ${wideVal}n;`,
                  `export const wideN = ${wideVal};`
                )(ts),
              },
              {
                itemId: "code",
                expectedCode: "enum-renumbered-variant",
                overridePath: "g.rs",
                overrideContent: Str.replace(
                  `Beta = ${String(d2)},`,
                  `Beta = ${String(d2 + 2)},`
                )(rs),
              },
              {
                itemId: "kind",
                expectedCode: "enum-extra-variant",
                overridePath: "g.yaml",
                overrideContent: Str.replace(
                  `  - "${v1Wire}"\n  - "${v2Wire}"`,
                  `  - "${v1Wire}"\n  - "${v2Wire}"\n  - "bonus"`
                )(yamlDoc),
              },
              {
                itemId: "msg",
                expectedCode: "schema-optional-nullable-mismatch",
                overridePath: "g.ts",
                overrideContent: Str.replace(
                  "noteText: S.NullOr(S.String),",
                  "noteText: S.optional(S.String),"
                )(ts),
              },
            ];
            for (const oc of oracleCases) {
              const mv = C.evaluateCrossLanguageSchemaSeam({
                schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
                seamId: "generated-mut",
                items: genItems,
                controls: genControls,
                sources: Arr.map(baseSrcs, (src) =>
                  src.path === oc.overridePath
                    ? { ...src, content: oc.overrideContent }
                    : src
                ),
              });
              assert.isFalse(mv.accepted, oc.expectedCode);
              const itemCodes = Arr.filter(
                codesForItem(mv, oc.itemId),
                (c) => c !== "control-wrong-rule" && c !== "unnoticed-control"
              );
              assert.deepStrictEqual(itemCodes, [oc.expectedCode]);
            }
          }),
      });
      assert.strictEqual(genVerdict._tag, "Passed", JSON.stringify(genVerdict));
    })
);

it.effect(
  "refuses strict YAML and JSON violations including duplicate keys, aliases, implicit booleans, unknown tags, and int-vs-float drift",
  () =>
    Effect.gen(function* () {
      yield* ensureParser;
      const evalYaml = (yaml: string, itemId = "enabled") =>
        C.evaluateCrossLanguageSchemaSeam({
          schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
          seamId: "yaml-strict",
          items: [at(BASE_ITEMS, itemId === "maxItems" ? 0 : 4)],
          controls: [at(BASE_CONTROLS, 0), at(BASE_CONTROLS, 1)],
          sources: Arr.map(BASE_SOURCES, (s) =>
            s.path === "config/schema.yaml" ? { ...s, content: yaml } : s
          ),
        });

      const badYamls: ReadonlyArray<readonly [string, string]> = [
        ["duplicate key", "enabled: true\nenabled: false\n"],
        ["anchor", "a: &ref true\nenabled: *ref\n"],
        ["alias", "enabled: *missing\n"],
        ["merge key", "<<: { a: 1 }\nenabled: true\n"],
        ["tab indent", "root:\n\tenabled: true\n"],
        ["multi doc", "---\nenabled: true\n---\nenabled: false\n"],
        ["implicit no", "enabled: no\n"],
        ["implicit yes", "enabled: yes\n"],
        ["implicit on", "enabled: on\n"],
        ["unknown tag", "enabled: !custom true\n"],
        ["unknown double tag", "enabled: !!foobar true\n"],
        ["leading zero", "enabled: 010\n"],
        ["hex plain", "enabled: 0x10\n"],
        ["inf float", "enabled: .inf\n"],
        ["nan float", "enabled: .nan\n"],
        ["sexagesimal", "enabled: 1:30\n"],
      ];
      for (const [label, doc] of badYamls) {
        const res = evalYaml(doc);
        assert.isFalse(res.accepted, label);
        assert.isTrue(hasCode(res, "strict-format-violation"), label);
        assert.isTrue(res.totals.uncheckedItems > 0, label);
      }

      const floatVsInt = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "float-vs-int",
        items: [at(BASE_ITEMS, 0)],
        controls: [at(BASE_CONTROLS, 0), at(BASE_CONTROLS, 1)],
        sources: Arr.map(BASE_SOURCES, (s) =>
          s.path === "config/schema.yaml"
            ? {
                ...s,
                content: Str.replace(
                  "maxItems: 42",
                  "maxItems: 42.0"
                )(BASE_YAML),
              }
            : s
        ),
      });
      assert.isFalse(floatVsInt.accepted);
      assert.isTrue(hasCode(floatVsInt, "constant-type-mismatch"));

      const dupJson = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "dup-json",
        items: [at(BASE_ITEMS, 0)],
        controls: [at(BASE_CONTROLS, 0), at(BASE_CONTROLS, 1)],
        sources: Arr.map(BASE_SOURCES, (s) =>
          s.path === "config/schema.json"
            ? { ...s, content: '{"maxItems": 42, "maxItems": 42}' }
            : s
        ),
      });
      assert.isFalse(dupJson.accepted);
      assert.isTrue(hasCode(dupJson, "strict-format-violation"));
    })
);

it.effect(
  "refuses unevaluable Rust and TypeScript constructs with file and reason instead of reporting a match",
  () =>
    Effect.gen(function* () {
      yield* ensureParser;
      const evalRust = (
        rs: string,
        kind: "constant" | "enum" | "schema",
        selector: string
      ) => {
        const item: C.CrossLanguageSchemaItem = {
          itemId: "target",
          kind,
          bindings: [
            { language: "rust", sourcePath: "bad.rs", selector },
            { language: "json", sourcePath: "ok.json", selector: "$.target" },
          ],
        };
        const res = C.evaluateCrossLanguageSchemaSeam({
          schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
          seamId: "uneval-rs",
          items: [item],
          controls: [],
          sources: [
            { path: "bad.rs", content: rs },
            {
              path: "ok.json",
              content: {
                constant: '{"target": 1}',
                enum: '{"target": ["a"]}',
                schema:
                  '{"target": {"type": "object", "properties": {"a": {"type": "u32"}}}}',
              }[kind],
            },
          ],
        });
        assert.isFalse(res.accepted, rs);
        assert.isTrue(hasCode(res, "unevaluable-source"), rs);
        assert.isTrue(
          Arr.some(res.violations, (v) => Str.includes("bad.rs")(v.message)),
          rs
        );
        assert.strictEqual(res.totals.uncheckedItems, 1, rs);
      };

      evalRust("pub const X: u32 = 1 + 2;", "constant", "X");
      evalRust("pub const X: u32 = my_macro!(1);", "constant", "X");
      evalRust("#[cfg(unix)]\npub const X: u32 = 1;", "constant", "X");
      evalRust("pub struct S { #[cfg(unix)] pub a: u32 }", "schema", "S");
      evalRust("pub enum E { #[cfg(unix)] A }", "enum", "E");
      evalRust("pub use other::X;", "constant", "X");
      evalRust("pub enum E<T> { A(T) }", "enum", "E");
      evalRust("#[serde(unknown_attr)]\npub enum E { A }", "enum", "E");
      evalRust("pub enum E { #[serde(skip)] A }", "enum", "E");
      evalRust("pub struct S<T> { pub a: T }", "schema", "S");
      evalRust(
        'pub struct S { #[serde(default = "mk_a")] pub a: u32 }',
        "schema",
        "S"
      );
      evalRust("pub struct S { #[serde(flatten)] pub a: u32 }", "schema", "S");
      evalRust("pub struct S { pub a: u32", "schema", "S");
      evalRust(
        'pub enum E { #[serde(rename(serialize = "a", deserialize = "b"))] A }',
        "enum",
        "E"
      );

      const evalTs = (
        ts: string,
        kind: "constant" | "enum" | "schema",
        selector: string
      ) => {
        const res = C.evaluateCrossLanguageSchemaSeam({
          schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
          seamId: "uneval-ts",
          items: [
            {
              itemId: "target",
              kind,
              bindings: [
                { language: "typescript", sourcePath: "bad.ts", selector },
                {
                  language: "json",
                  sourcePath: "ok.json",
                  selector: "$.target",
                },
              ],
            },
          ],
          controls: [],
          sources: [
            { path: "bad.ts", content: ts },
            {
              path: "ok.json",
              content: {
                constant: '{"target": 1}',
                enum: '{"target": ["a"]}',
                schema:
                  '{"target": {"type": "object", "properties": {"a": {"type": "u32"}}}}',
              }[kind],
            },
          ],
        });
        assert.isFalse(res.accepted, ts);
        assert.isTrue(hasCode(res, "unevaluable-source"), ts);
        assert.isTrue(
          Arr.some(res.violations, (v) => Str.includes("bad.ts")(v.message)),
          ts
        );
      };

      evalTs("export const x = 1 + 2;", "constant", "x");
      evalTs("export declare const x: number;", "constant", "x");
      evalTs('export { x } from "./other";', "constant", "x");
      evalTs("export interface S<T> { a: T; }", "schema", "S");
      evalTs("export type S = Record<string, unknown>;", "schema", "S");
      evalTs(
        'import * as S from "effect/Schema"; export const M = S.Struct({ a: S.withDecodingDefault(S.Number, { default: () => { return 1; } }) });',
        "schema",
        "M"
      );
      evalTs("export const x = ;", "constant", "x");
    })
);

it.effect(
  "refuses empty declarations, zero checked items, unreadable sources, and missing, duplicate, no-op, unnoticed, or wrong-rule controls",
  () =>
    Effect.gen(function* () {
      yield* ensureParser;

      const empty = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "empty",
        items: [],
        controls: [],
        sources: BASE_SOURCES,
      });
      assert.isFalse(empty.accepted);
      assert.isTrue(hasCode(empty, "empty-declaration"));

      const unreadable = C.evaluateCrossLanguageSchemaSeamWithSources({
        input: {
          schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
          seamId: "unreadable",
          items: [at(BASE_ITEMS, 0)],
          controls: [at(BASE_CONTROLS, 0), at(BASE_CONTROLS, 1)],
        },
        sources: [{ path: "src/schema.rs", content: null }],
      });
      assert.isFalse(unreadable.accepted);
      assert.isTrue(hasCode(unreadable, "unresolved-source"));
      assert.isTrue(hasCode(unreadable, "zero-checked-items"));

      const missingCtrl = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "missing-ctrl",
        items: BASE_ITEMS,
        controls: Arr.filter(BASE_CONTROLS, (c) => c.id !== "ctrl-const-value"),
        sources: BASE_SOURCES,
      });
      assert.isFalse(missingCtrl.accepted);
      assert.isTrue(hasCode(missingCtrl, "missing-control"));

      const dupId = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "dup-id",
        items: BASE_ITEMS,
        controls: [...BASE_CONTROLS, at(BASE_CONTROLS, 0)],
        sources: BASE_SOURCES,
      });
      assert.isFalse(dupId.accepted);
      assert.isTrue(hasCode(dupId, "duplicate-control"));

      const dupMut = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "dup-mut",
        items: BASE_ITEMS,
        controls: [
          ...BASE_CONTROLS,
          { ...at(BASE_CONTROLS, 0), id: "ctrl-const-value-copy" },
        ],
        sources: BASE_SOURCES,
      });
      assert.isFalse(dupMut.accepted);
      assert.isTrue(hasCode(dupMut, "duplicate-control"));

      const noop = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "noop",
        items: BASE_ITEMS,
        controls: [
          ...BASE_CONTROLS,
          {
            id: "ctrl-noop",
            rule: "constant-value-mismatch",
            itemId: "maxItems",
            sourceOverrides: [
              { path: "config/schema.json", content: BASE_JSON },
            ],
          },
        ],
        sources: BASE_SOURCES,
      });
      assert.isFalse(noop.accepted);
      assert.isTrue(hasCode(noop, "noop-control"));

      const unnoticed = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "unnoticed",
        items: BASE_ITEMS,
        controls: [
          ...BASE_CONTROLS,
          {
            id: "ctrl-unnoticed",
            rule: "constant-value-mismatch",
            itemId: "maxItems",
            sourceOverrides: [
              {
                path: "config/schema.json",
                content: Str.replace(
                  '"maxItems": 42',
                  '"maxItems":   42'
                )(BASE_JSON),
              },
            ],
          },
        ],
        sources: BASE_SOURCES,
      });
      assert.isFalse(unnoticed.accepted);
      assert.isTrue(hasCode(unnoticed, "unnoticed-control"));

      const wrongRule = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "wrong-rule",
        items: BASE_ITEMS,
        controls: [
          ...BASE_CONTROLS,
          {
            id: "ctrl-wrong",
            rule: "enum-missing-variant",
            itemId: "mode",
            sourceOverrides: [
              {
                path: "config/schema.yaml",
                content: Str.replace(
                  "modeList:\n  - fast_track\n  - safe_mode",
                  "modeList:\n  - fast_track\n  - safe_mode\n  - extra"
                )(BASE_YAML),
              },
            ],
          },
        ],
        sources: BASE_SOURCES,
      });
      assert.isFalse(wrongRule.accepted);
      assert.isTrue(hasCode(wrongRule, "unnoticed-control"));
      assert.isTrue(hasCode(wrongRule, "control-wrong-rule"));

      const badProto = C.evaluateCrossLanguageSchemaSeamJson(
        '{"schemaVersion":"cross-language-schema-seam/1","seamId":"p","items":[],"controls":[],"__proto__":{"x":1}}'
      );
      assert.isFalse(badProto.accepted);
      assert.isTrue(hasCode(badProto, "invalid-input"));

      const dupItem = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "dup-item",
        items: [at(BASE_ITEMS, 0), at(BASE_ITEMS, 0)],
        controls: [at(BASE_CONTROLS, 0), at(BASE_CONTROLS, 1)],
        sources: BASE_SOURCES,
      });
      assert.isFalse(dupItem.accepted);
      assert.isTrue(hasCode(dupItem, "duplicate-item"));

      const dupSource = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "dup-source",
        items: [at(BASE_ITEMS, 0)],
        controls: [at(BASE_CONTROLS, 0), at(BASE_CONTROLS, 1)],
        sources: [...BASE_SOURCES, at(BASE_SOURCES, 0)],
      });
      assert.isFalse(dupSource.accepted);
      assert.isTrue(hasCode(dupSource, "duplicate-source-path"));

      const bothSources = C.evaluateCrossLanguageSchemaSeamWithSources({
        input: {
          schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
          seamId: "both",
          items: [at(BASE_ITEMS, 0)],
          controls: [at(BASE_CONTROLS, 0), at(BASE_CONTROLS, 1)],
          sources: BASE_SOURCES,
        },
        sources: BASE_SOURCES,
      });
      assert.isFalse(bothSources.accepted);
      assert.isTrue(hasCode(bothSources, "invalid-input"));

      const refused = C.refuseCrossLanguageSchemaSeam("manual refusal");
      assert.isFalse(refused.accepted);
      assert.isTrue(hasCode(refused, "invalid-input"));
      assert.isTrue(
        C.crossLanguageSchemaSourcePaths({
          schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
          seamId: "paths",
          items: [at(BASE_ITEMS, 0)],
          controls: [at(BASE_CONTROLS, 0)],
        }).includes("src/schema.rs")
      );
      assert.isTrue(
        Result.isSuccess(
          C.decodeCrossLanguageSchemaInputJson(
            JSON.stringify({
              schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
              seamId: "decode",
              items: [at(BASE_ITEMS, 0)],
              controls: [at(BASE_CONTROLS, 0)],
            })
          )
        )
      );
    })
);

it.effect(
  "enforces strictTypeWidth, serde adjacent and untagged enums, Effect literal defaults, and explicit YAML tags",
  () =>
    Effect.gen(function* () {
      yield* ensureParser;

      const strictWidth = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "strict-width",
        items: [
          {
            itemId: "smallU64",
            kind: "constant",
            strictTypeWidth: true,
            bindings: [
              { language: "rust", sourcePath: "a.rs", selector: "A" },
              { language: "rust", sourcePath: "b.rs", selector: "B" },
            ],
          },
        ],
        controls: [
          {
            id: "sw-val",
            rule: "constant-value-mismatch",
            itemId: "smallU64",
            sourceOverrides: [
              { path: "b.rs", content: "pub const B: u64 = 11;" },
            ],
          },
          {
            id: "sw-typ",
            rule: "constant-type-mismatch",
            itemId: "smallU64",
            sourceOverrides: [
              { path: "b.rs", content: "pub const B: u32 = 10;" },
            ],
          },
        ],
        sources: [
          { path: "a.rs", content: "pub const A: u64 = 10;" },
          { path: "b.rs", content: "pub const B: u64 = 10;" },
        ],
      });
      assert.isTrue(
        strictWidth.accepted,
        JSON.stringify(strictWidth.violations)
      );

      const widthMismatch = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "strict-width-fail",
        items: [
          {
            itemId: "w",
            kind: "constant",
            strictTypeWidth: true,
            bindings: [
              { language: "rust", sourcePath: "a.rs", selector: "A" },
              { language: "rust", sourcePath: "b.rs", selector: "B" },
            ],
          },
        ],
        controls: [],
        sources: [
          { path: "a.rs", content: "pub const A: u64 = 10;" },
          { path: "b.rs", content: "pub const B: u32 = 10;" },
        ],
      });
      assert.isFalse(widthMismatch.accepted);
      assert.isTrue(hasCode(widthMismatch, "constant-type-mismatch"));

      const taggedOk = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "serde-tagging",
        items: [
          {
            itemId: "framed",
            kind: "enum",
            bindings: [
              { language: "rust", sourcePath: "a.rs", selector: "Framed" },
              { language: "rust", sourcePath: "b.rs", selector: "Framed" },
            ],
          },
          {
            itemId: "raw",
            kind: "enum",
            bindings: [
              { language: "rust", sourcePath: "a.rs", selector: "RawMsg" },
              { language: "rust", sourcePath: "b.rs", selector: "RawMsg" },
            ],
          },
        ],
        controls: [],
        sources: [
          { path: "a.rs", content: BASE_RUST },
          { path: "b.rs", content: BASE_RUST },
        ],
      });
      assert.isFalse(taggedOk.accepted);
      assert.strictEqual(taggedOk.totals.checkedItems, 2);
      assert.isTrue(hasCode(taggedOk, "missing-control"));

      const effectDef = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "effect-default",
        items: [
          {
            itemId: "cfg",
            kind: "schema",
            bindings: [
              { language: "typescript", sourcePath: "a.ts", selector: "Cfg" },
              { language: "json", sourcePath: "a.json", selector: "$.cfg" },
              { language: "yaml", sourcePath: "a.yaml", selector: "$.cfg" },
            ],
          },
        ],
        controls: [],
        sources: [
          {
            path: "a.ts",
            content:
              'import * as S from "effect/Schema"; export const Cfg = S.Struct({ retries: S.withDecodingDefault(S.Number, { default: 3 }), name: S.String });',
          },
          {
            path: "a.json",
            content:
              '{"cfg": {"type": "object", "required": ["name"], "properties": {"retries": {"type": "number", "default": 3}, "name": {"type": "string"}}}}',
          },
          {
            path: "a.yaml",
            content:
              "cfg:\n  type: object\n  required:\n    - name\n  properties:\n    retries:\n      type: number\n      default: !!int 3\n    name:\n      type: !!str string\n",
          },
        ],
      });
      assert.strictEqual(effectDef.totals.checkedItems, 1);
      assert.isFalse(
        Arr.some(effectDef.violations, (v) => v.itemId === "cfg"),
        JSON.stringify(effectDef.violations)
      );

      const quotedYaml = C.evaluateCrossLanguageSchemaSeam({
        schemaVersion: C.CROSS_LANGUAGE_SCHEMA_VERSION,
        seamId: "quoted-yaml",
        items: [
          {
            itemId: "noStr",
            kind: "constant",
            bindings: [
              { language: "rust", sourcePath: "a.rs", selector: "NO_STR" },
              { language: "yaml", sourcePath: "a.yaml", selector: "$.noStr" },
            ],
          },
          {
            itemId: "oneStr",
            kind: "constant",
            bindings: [
              { language: "rust", sourcePath: "a.rs", selector: "ONE_STR" },
              { language: "yaml", sourcePath: "a.yaml", selector: "$.oneStr" },
            ],
          },
        ],
        controls: [],
        sources: [
          {
            path: "a.rs",
            content:
              'pub const NO_STR: &str = "no";\npub const ONE_STR: &str = "1.0";\n',
          },
          {
            path: "a.yaml",
            content: 'noStr: "no"\noneStr: "1.0"\n',
          },
        ],
      });
      assert.strictEqual(quotedYaml.totals.checkedItems, 2);
      assert.isFalse(
        Arr.some(
          quotedYaml.violations,
          (v) => v.itemId === "noStr" || v.itemId === "oneStr"
        ),
        JSON.stringify(quotedYaml.violations)
      );
    })
);
