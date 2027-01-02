import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";

import {
  encodeTraceJson,
  evaluateArchSeamsWithSources,
  sha256Digest,
} from "../index.ts";

const CLEAN_SPOCK = `struct State {
  balance: Int,
  locked: Bool,
}

impl State {
  action init() -> State
    ensures result.balance == 0 && !result.locked
  {
    State { balance: 0, locked: false }
  }

  action deposit(self, amount: Int) -> State
    requires !self.locked && amount > 0
    ensures result.balance == self.balance + amount
    guarantees result.balance >= 0
  {
    State { balance: self.balance + amount, locked: self.locked }
  }
}

model ledger {
  init = State::init;
  expect = ok;
}
`;

const CLEAN_CODE = `export function deposit(balance: number, amount: number): number {
  return balance + amount;
}
export const LEDGER_VERSION = 1;
`;

const CLEAN_CODE_SHA = sha256Digest(CLEAN_CODE);
const CLEAN_COMMIT = "0123456789abcdef0123456789abcdef01234567";

const CLEAN_TWIN_TEST = `import { it, describe } from "@effect/vitest";
describe("ledger suite", () => {
  it.effect("refines ledger deposits against Spock", () => {});
});
`;

const CLEAN_TRACE = [
  JSON.stringify({
    action: "State::init",
    state: { balance: 0, locked: false },
  }),
  JSON.stringify({
    action: "State::deposit",
    args: [5],
    state: { balance: 5, locked: false },
  }),
].join("\n");

const SPEC_TWIN_TOML = `[[spec-code-twin]]
name = "ledger_twin"
spec = "formal/ledger.spock"
model = "ledger"
code = "src/ledger.ts"
symbols = ["deposit", "LEDGER_VERSION"]
synced_sha256 = "${CLEAN_CODE_SHA}"
synced_commit = "${CLEAN_COMMIT}"
twin_test_path = "src/ledger.mbt.test.ts"
twin_test_name = "refines ledger deposits against Spock"
trace = "formal/ledger.jsonl"
require_contracts = ["requires", "ensures", "guarantees"]
`;

export const registerSpecAndCrossLangTests = () => {
  it.live(
    "spec-code-twin seam enforces Spock 0.21.0 contracts, code sync, non-skipped twinTestRef, and trace refinement fail-closed",
    () =>
      E.gen(function* () {
        const faults = [
          { id: "clean", expectedCode: undefined },
          { id: "bad-sha", expectedCode: "sync-digest-mismatch" },
          { id: "bad-commit", expectedCode: "sync-commit-mismatch" },
          { id: "missing-symbol", expectedCode: "missing-code-symbol" },
          { id: "missing-twin", expectedCode: "missing-twin-test" },
          { id: "dup-twin", expectedCode: "ambiguous-twin-test" },
          { id: "skipped-twin", expectedCode: "skipped-twin-test" },
          { id: "skipped-describe", expectedCode: "skipped-twin-test" },
          { id: "failed-receipt", expectedCode: "twin-receipt-failed" },
          { id: "missing-model", expectedCode: "missing-spock-model" },
          { id: "missing-contract", expectedCode: "missing-spock-contract" },
          { id: "trivial-contract", expectedCode: "trivial-spock-contract" },
          { id: "unknown-action", expectedCode: "trace-unknown-action" },
          { id: "missing-field", expectedCode: "trace-missing-state-field" },
          { id: "violated-requires", expectedCode: "trace-contract-violation" },
          { id: "violated-ensures", expectedCode: "trace-contract-violation" },
          {
            id: "violated-guarantees",
            expectedCode: "trace-contract-violation",
          },
          { id: "spock-trace-refused", expectedCode: "spock-trace-refused" },
        ] as const;

        const result = yield* exhaustive({
          axes: { f: faults },
          prop: ({ f }) =>
            E.sync(() => {
              let spec = CLEAN_SPOCK;
              let code = CLEAN_CODE;
              let twin = CLEAN_TWIN_TEST;
              let trace = CLEAN_TRACE;
              let commit = CLEAN_COMMIT;
              let receipts:
                | ReadonlyArray<{
                    readonly path: string;
                    readonly test: string;
                    readonly status:
                      | "passed"
                      | "failed"
                      | "skipped"
                      | "missing"
                      | "ambiguous";
                    readonly matches: number;
                  }>
                | undefined;
              let spockTraces:
                | ReadonlyArray<{
                    readonly seamName: string;
                    readonly ok: boolean;
                    readonly message?: string;
                  }>
                | undefined;

              if (f.id === "bad-sha")
                code = CLEAN_CODE + "\nexport const X = 2;\n";
              if (f.id === "bad-commit")
                commit = "ffffffffffffffffffffffffffffffffffffffff";
              if (f.id === "missing-symbol") {
                code = "export const LEDGER_VERSION = 1;\n";
              }
              if (f.id === "missing-twin") {
                twin =
                  'import { it } from "@effect/vitest";\nit("other", () => {});\n';
              }
              if (f.id === "dup-twin") {
                twin = `${CLEAN_TWIN_TEST}\nit("refines ledger deposits against Spock", () => {});\n`;
              }
              if (f.id === "skipped-twin") {
                twin =
                  'import { it } from "@effect/vitest";\nit.skip("refines ledger deposits against Spock", () => {});\n';
              }
              if (f.id === "skipped-describe") {
                twin =
                  'import { it, describe } from "@effect/vitest";\ndescribe.skip("s", () => { it("refines ledger deposits against Spock", () => {}); });\n';
              }
              if (f.id === "failed-receipt") {
                receipts = [
                  {
                    path: "src/ledger.mbt.test.ts",
                    test: "refines ledger deposits against Spock",
                    status: "skipped",
                    matches: 1,
                  },
                ];
              }
              if (f.id === "missing-model") {
                spec = CLEAN_SPOCK.replace("model ledger", "model other_model");
              }
              if (f.id === "missing-contract") {
                spec = CLEAN_SPOCK.replace(
                  "    guarantees result.balance >= 0\n",
                  ""
                );
              }
              if (f.id === "trivial-contract") {
                spec = CLEAN_SPOCK.replace(
                  "requires !self.locked && amount > 0",
                  "requires true"
                );
              }
              if (f.id === "unknown-action") {
                trace = `${CLEAN_TRACE}\n${JSON.stringify({
                  action: "State::teleport",
                  state: { balance: 99, locked: false },
                })}`;
              }
              if (f.id === "missing-field") {
                trace = JSON.stringify({
                  action: "State::init",
                  state: { balance: 0 },
                });
              }
              if (f.id === "violated-requires") {
                trace = [
                  JSON.stringify({
                    action: "State::init",
                    state: { balance: 0, locked: false },
                  }),
                  JSON.stringify({
                    action: "State::deposit",
                    args: [0],
                    state: { balance: 0, locked: false },
                  }),
                ].join("\n");
              }
              if (f.id === "violated-ensures") {
                trace = [
                  JSON.stringify({
                    action: "State::init",
                    state: { balance: 0, locked: false },
                  }),
                  JSON.stringify({
                    action: "State::deposit",
                    args: [5],
                    state: { balance: 99, locked: false },
                  }),
                ].join("\n");
              }
              if (f.id === "violated-guarantees") {
                trace = [
                  JSON.stringify({
                    action: "State::init",
                    state: { balance: -10, locked: false },
                  }),
                  JSON.stringify({
                    action: "State::deposit",
                    args: [2],
                    state: { balance: -8, locked: false },
                  }),
                ].join("\n");
              }
              if (f.id === "spock-trace-refused") {
                spockTraces = [
                  {
                    seamName: "ledger_twin",
                    ok: false,
                    message: "Spock trace check failed",
                  },
                ];
              }

              const toml =
                f.id === "missing-symbol"
                  ? SPEC_TWIN_TOML.replace(CLEAN_CODE_SHA, sha256Digest(code))
                  : SPEC_TWIN_TOML;

              const verdict = evaluateArchSeamsWithSources({
                toml,
                sources: [
                  { path: "formal/ledger.spock", content: spec },
                  { path: "src/ledger.ts", content: code },
                  { path: "src/ledger.mbt.test.ts", content: twin },
                  { path: "formal/ledger.jsonl", content: trace },
                ],
                observedCommits: { "src/ledger.ts": commit },
                twinReceipts: receipts,
                spockTraces,
              });

              if (f.expectedCode === undefined) {
                assert.isTrue(verdict.accepted, encodeTraceJson(verdict));
                assert.strictEqual(verdict.totals.passedSeams, 1);
              } else {
                assert.isFalse(verdict.accepted, f.id);
                assert.isTrue(
                  Arr.some(
                    verdict.violations,
                    (v) => v.code === f.expectedCode
                  ),
                  `${f.id}: expected ${f.expectedCode}, got ${encodeTraceJson(verdict.violations)}`
                );
              }
            }),
        });
        assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
      })
  );

  it.live(
    "cross-lang-schema seam verifies Rust, TypeScript, JSON, and YAML constants, enums, and wire schemas fail-closed",
    () =>
      E.gen(function* () {
        const toml = `[[cross-lang-schema]]
name = "max_frame"
kind = "constant"
bindings = [
  { lang = "rust", path = "rust/protocol.rs", symbol = "MAX_FRAME" },
  { lang = "ts", path = "src/protocol.ts", symbol = "MAX_FRAME" },
  { lang = "json", path = "schema/protocol.json", selector = "$.limits.maxFrame" },
  { lang = "yaml", path = "config/protocol.yaml", selector = "$.limits.maxFrame" },
]

[[cross-lang-schema]]
name = "packet_kind"
kind = "enum"
bindings = [
  { lang = "rust", path = "rust/protocol.rs", symbol = "PacketKind" },
  { lang = "ts", path = "src/protocol.ts", symbol = "PacketKind" },
]

[[cross-lang-schema]]
name = "frame_wire"
kind = "wire-schema"
bindings = [
  { lang = "rust", path = "rust/protocol.rs", symbol = "FrameHeader" },
  { lang = "ts", path = "src/protocol.ts", symbol = "FrameHeader" },
  { lang = "json", path = "schema/protocol.json", selector = "$.schemas.FrameHeader" },
  { lang = "yaml", path = "config/protocol.yaml", selector = "$.schemas.FrameHeader" },
]
`;

        const baseRust = `pub const MAX_FRAME: u32 = 4096;
pub enum PacketKind {
  Ping = 1,
  Pong = 2,
}
pub struct FrameHeader {
  pub seq: u64,
  pub tag: String,
  pub note: Option<String>,
}
`;
        const baseTs = `export const MAX_FRAME = 4096;
export enum PacketKind {
  Ping = 1,
  Pong = 2,
}
export interface FrameHeader {
  seq: number;
  tag: string;
  note?: string;
}
`;
        const baseJson = JSON.stringify({
          limits: { maxFrame: 4096 },
          schemas: {
            FrameHeader: {
              type: "object",
              required: ["seq", "tag"],
              properties: {
                seq: { type: "integer" },
                tag: { type: "string" },
                note: { type: "string" },
              },
            },
          },
        });
        const baseYaml = `limits:
  maxFrame: 4096
schemas:
  FrameHeader:
    type: object
    required:
      - seq
      - tag
    properties:
      seq:
        type: integer
      tag:
        type: string
      note:
        type: string
`;

        const cases = [
          { id: "clean", expectedCode: undefined },
          { id: "wire-extends-clean", expectedCode: undefined },
          { id: "yaml-const-drift", expectedCode: "cross-lang-value-mismatch" },
          { id: "enum-drift", expectedCode: "cross-lang-value-mismatch" },
          {
            id: "wire-field-missing",
            expectedCode: "cross-lang-schema-field-mismatch",
          },
          {
            id: "wire-extends-missing-in-peer",
            expectedCode: "cross-lang-schema-field-mismatch",
          },
          {
            id: "wire-extends-transitive-missing",
            expectedCode: "cross-lang-schema-field-mismatch",
          },
          {
            id: "wire-extends-unresolved",
            expectedCode: "cross-lang-extraction-error",
          },
          {
            id: "wire-extends-cycle",
            expectedCode: "cross-lang-extraction-error",
          },
          {
            id: "wire-extends-generic",
            expectedCode: "cross-lang-extraction-error",
          },
          {
            id: "wire-optional-drift",
            expectedCode: "cross-lang-schema-field-mismatch",
          },
          { id: "wire-type-drift", expectedCode: "cross-lang-type-mismatch" },
          { id: "yaml-dup-key", expectedCode: "cross-lang-extraction-error" },
          { id: "rust-cfg", expectedCode: "cross-lang-extraction-error" },
        ] as const;

        const result = yield* exhaustive({
          axes: { c: cases },
          prop: ({ c }) =>
            E.sync(() => {
              let rust = baseRust;
              let ts = baseTs;
              const json = baseJson;
              let yaml = baseYaml;

              if (c.id === "wire-extends-clean") {
                ts = `export const MAX_FRAME = 4096;
export enum PacketKind {
  Ping = 1,
  Pong = 2,
}
interface BaseHeader {
  seq: number;
}
export interface FrameHeader extends BaseHeader {
  tag: string;
  note?: string;
}
`;
              }
              if (c.id === "wire-extends-missing-in-peer") {
                ts = `export const MAX_FRAME = 4096;
export enum PacketKind {
  Ping = 1,
  Pong = 2,
}
interface ExtraBase {
  extra: string;
}
export interface FrameHeader extends ExtraBase {
  seq: number;
  tag: string;
  note?: string;
}
`;
              }
              if (c.id === "wire-extends-transitive-missing") {
                ts = `export const MAX_FRAME = 4096;
export enum PacketKind {
  Ping = 1,
  Pong = 2,
}
interface RootBase {
  rootId: string;
}
interface MidBase extends RootBase {
  seq: number;
}
export interface FrameHeader extends MidBase {
  tag: string;
  note?: string;
}
`;
              }
              if (c.id === "wire-extends-unresolved") {
                ts = `export const MAX_FRAME = 4096;
export enum PacketKind {
  Ping = 1,
  Pong = 2,
}
export interface FrameHeader extends ExternalBase {
  seq: number;
  tag: string;
  note?: string;
}
`;
              }
              if (c.id === "wire-extends-cycle") {
                ts = `export const MAX_FRAME = 4096;
export enum PacketKind {
  Ping = 1,
  Pong = 2,
}
interface CycleBase extends FrameHeader {
  extra: string;
}
export interface FrameHeader extends CycleBase {
  seq: number;
  tag: string;
  note?: string;
}
`;
              }
              if (c.id === "wire-extends-generic") {
                ts = `export const MAX_FRAME = 4096;
export enum PacketKind {
  Ping = 1,
  Pong = 2,
}
interface BaseHeader {
  seq: number;
}
export interface FrameHeader extends BaseHeader<string> {
  tag: string;
  note?: string;
}
`;
              }
              if (c.id === "yaml-const-drift")
                yaml = yaml.replace("maxFrame: 4096", "maxFrame: 8192");
              if (c.id === "enum-drift")
                ts = ts.replace("Pong = 2", "Pong = 3");
              if (c.id === "wire-field-missing")
                ts = ts.replace("  note?: string;\n", "");
              if (c.id === "wire-optional-drift")
                ts = ts.replace("note?: string;", "note: string;");
              if (c.id === "wire-type-drift")
                ts = ts.replace("tag: string;", "tag: boolean;");
              if (c.id === "yaml-dup-key")
                yaml = "limits:\n  maxFrame: 4096\n  maxFrame: 4096\n";
              if (c.id === "rust-cfg")
                rust = rust.replace(
                  "pub seq: u64,",
                  '#[cfg(feature = "x")]\n  pub seq: u64,'
                );

              const v1 = evaluateArchSeamsWithSources({
                toml,
                sources: [
                  { path: "rust/protocol.rs", content: rust },
                  { path: "src/protocol.ts", content: ts },
                  { path: "schema/protocol.json", content: json },
                  { path: "config/protocol.yaml", content: yaml },
                ],
              });
              const v2 = evaluateArchSeamsWithSources({
                toml,
                sources: [
                  { path: "config/protocol.yaml", content: yaml },
                  { path: "schema/protocol.json", content: json },
                  { path: "src/protocol.ts", content: ts },
                  { path: "rust/protocol.rs", content: rust },
                ],
              });
              assert.strictEqual(v1.verdictDigest, v2.verdictDigest, c.id);

              if (c.expectedCode === undefined) {
                assert.isTrue(v1.accepted, encodeTraceJson(v1));
                assert.strictEqual(v1.totals.passedSeams, 3);
              } else {
                assert.isFalse(v1.accepted, c.id);
                assert.isTrue(
                  Arr.some(v1.violations, (v) => v.code === c.expectedCode),
                  `${c.id}: expected ${c.expectedCode}, got ${encodeTraceJson(v1.violations)}`
                );
              }
            }),
        });
        assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
      })
  );
};
