import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  analyzeRustStdSource,
  collectDiagnostics,
  collectRustStdDiagnostics,
  tokenizeRustSource,
} from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  COMMENT_AND_LITERAL_WRAPPERS,
  HAZARD_SNIPPETS,
  TIMEOUT,
} from "./shared.fake.ts";

it.effect(
  "ignores hazards inside comments and string/raw-string/char literals and fails closed on unclosed constructs",
  () =>
    Effect.gen(function* () {
      const ignored = yield* exhaustive({
        axes: {
          hazard: HAZARD_SNIPPETS,
          wrapper: COMMENT_AND_LITERAL_WRAPPERS,
        },
        prop: ({ hazard, wrapper }) =>
          Effect.sync(() => {
            const source = wrapper.wrap(hazard.snippet);
            const findings = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(
              findings,
              [],
              `${wrapper.name} / ${hazard.name}: ${source}`
            );
          }),
      });
      assert.strictEqual(ignored._tag, "Passed", JSON.stringify(ignored));

      const lineAccuracy = yield* checkTape({
        seed: 0x564_1e4e,
        runs: 60,
        gen: (t) => ({
          pad: t.int(0, 20),
          crlf: t.int(0, 1) === 1,
          idx: t.int(0, HAZARD_SNIPPETS.length - 1),
          withCharNoise: t.int(0, 1) === 1,
        }),
        prop: ({ pad, crlf, idx, withCharNoise }) =>
          Effect.sync(() => {
            const nl = crlf ? "\r\n" : "\n";
            const hazard = HAZARD_SNIPPETS[idx];
            assert.isDefined(hazard, String(idx));
            const noise = withCharNoise
              ? `const Q: char = '"'; const E: char = '\\''; const U: char = '🦀'; const B: u8 = b'"'; fn id<'a>(v: &'a u64) -> &'a u64 { v }${nl}`
              : "";
            const prefix = `${Str.repeat(pad)(`const PAD: u64 = 1;${nl}`)}${noise}`;
            const expectedLine = pad + (withCharNoise ? 1 : 0) + 1;
            const source = `${prefix}${hazard.snippet}${nl}`;
            const findings = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            assert.isAbove(findings.length, 0, source);
            assert.strictEqual(findings[0]?.line, expectedLine, source);
            assert.strictEqual(findings[0]?.kind, hazard.kind, source);
            assert.strictEqual(findings[0]?.code, hazard.code, source);
          }),
      });
      assert.strictEqual(
        lineAccuracy._tag,
        "Passed",
        JSON.stringify(lineAccuracy)
      );

      const unclosedCases = [
        { name: "block-comment", text: "/* unclosed comment" },
        { name: "nested-block-comment", text: "/* outer /* inner */ still" },
        { name: "string", text: 'let s = "unclosed;' },
        { name: "raw-string", text: 'let s = r##"unclosed"#;' },
        { name: "byte-char", text: "let b = b'a;" },
        { name: "char-escape", text: "let c = '\\n;" },
      ] as const;
      const unclosed = yield* exhaustive({
        axes: {
          pad: [0, 3, 7] as const,
          item: unclosedCases,
        },
        prop: ({ pad, item }) =>
          Effect.sync(() => {
            const source = `${Str.repeat(pad)("const OK: u64 = 1;\n")}${item.text}`;
            const lex = tokenizeRustSource(source);
            assert.isFalse(lex.closed, item.name);
            assert.strictEqual(lex.unclosedLine, pad + 1, item.name);
            const findings = analyzeRustStdSource({
              source,
              filename: "src/bad.rs",
            });
            assert.strictEqual(findings.length, 1, item.name);
            assert.strictEqual(
              findings[0]?.code,
              "PROOFSEAM_ANALYZER_REFUSAL",
              item.name
            );
            assert.strictEqual(
              findings[0]?.kind,
              "unclosed-rust-token",
              item.name
            );
            assert.strictEqual(findings[0]?.line, pad + 1, item.name);
          }),
      });
      assert.strictEqual(unclosed._tag, "Passed", JSON.stringify(unclosed));
    }),
  TIMEOUT
);

it.effect(
  "produces deterministic canonical findings and gates collectDiagnostics on lang rust or auto",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x564_cafe,
        runs: 40,
        gen: (t) => {
          const count = t.int(1, 5);
          return Arr.makeBy(count, () => t.int(0, HAZARD_SNIPPETS.length - 1));
        },
        prop: (indices) =>
          Effect.sync(() => {
            const lines = Arr.map(
              indices,
              (idx) =>
                (HAZARD_SNIPPETS[idx] ?? HAZARD_SNIPPETS[0])?.snippet ?? ""
            );
            const source = `${Arr.join(lines, "\n")}\n`;
            const first = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            const second = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(first, second);
            const sortedLines = Arr.sort(
              Arr.map(first, (f) => f.line),
              Order.Number
            );
            assert.deepStrictEqual(
              Arr.map(first, (f) => f.line),
              sortedLines
            );
            const asDefault = collectDiagnostics({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(asDefault, []);
            const asRust = collectDiagnostics({
              source,
              filename: "src/lib.rs",
              lang: "rust",
            });
            const asAuto = collectDiagnostics({
              source,
              filename: "src/lib.rs",
              lang: "auto",
            });
            const direct = collectRustStdDiagnostics({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(asRust, direct);
            assert.deepStrictEqual(asAuto, direct);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
