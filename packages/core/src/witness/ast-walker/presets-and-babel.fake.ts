import { parse } from "@babel/parser";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";
import { type Language, Parser } from "web-tree-sitter";

import {
  asJsNode,
  type AstWalkerPreset,
  classifyAstNodeKind,
  classifyWithPreset,
  jsKind,
  type JsNode,
  RUST_WALKER_PRESET,
  type RustTreeNode,
  TS_JS_WALKER_PRESET,
  walkAst,
} from "../ast-walker.ts";
import { JS_SYNTAX, TIMEOUT } from "./fixtures.fake.ts";

export const registerPresetsAndBabel = (getRust: () => Language): void => {
  it.effect(
    "exhaustively walks real Babel and ESTree parses of adversarial TS/JS syntax and fails closed on unknown or omitted kinds",
    () =>
      Effect.gen(function* () {
        const parseBabel = (source: string, estree: boolean): JsNode => {
          const file = parse(source, {
            sourceType: "module",
            createParenthesizedExpressions: true,
            plugins: [
              ...(estree ? (["estree"] as const) : []),
              "decorators-legacy",
              "typescript",
              ...(Str.includes("</")(source) ? (["jsx"] as const) : []),
            ],
          });
          return asJsNode({ ...(estree ? file.program : file) });
        };
        const adversarialCases: ReadonlyArray<{
          readonly expected: ReadonlyArray<number>;
          readonly label: string;
          readonly source: string;
        }> = [
          {
            label: "default-param-destructuring",
            source:
              "/* lead */ function fee(/* inner */ { rate = /* def */ 999 }) { return rate; } // trail",
            expected: [999],
          },
          {
            label: "computed-keys-object-pattern-class-interface",
            source:
              "const o = { [101]: 102 }; function f({ [103]: x }: { [104]: number }) { return x; } class C { [105]() { return 106; } [107] = 108; } interface I { [109]: number; [110](): void; }",
            expected: [101, 102, 103, 104, 105, 106, 107, 108, 109, 110],
          },
          {
            label: "decorators-every-target",
            source:
              "@dec(201) class C { @field(202) x = 203; @method(204) m(@param(205) a = 206) { return a; } }",
            expected: [201, 202, 203, 204, 205, 206],
          },
          {
            label: "satisfies-and-as-const",
            source:
              "const x = (301 as const) satisfies number; const y = { k: 302 } as const satisfies Record<string, number>;",
            expected: [301, 302],
          },
          {
            label: "class-static-block",
            source: "class C { static { const fee = 401; this.v = 402; } }",
            expected: [401, 402],
          },
          {
            label: "type-arguments-and-instantiation",
            source:
              "const a = scale<501>(amount); const b = scale<502>; type T = Box<503>;",
            expected: [501, 502, 503],
          },
          {
            label: "nested-destructuring-patterns",
            source:
              "function g({ a: [{ [601]: b = 602 }, ...rest] = [603] } = { a: [604] }) { return [b, rest]; }",
            expected: [601, 602, 603, 604],
          },
        ];

        const classification = classifyWithPreset({
          handled: ["NumericLiteral", "Literal"],
          preset: TS_JS_WALKER_PRESET,
        });

        const verdict = yield* exhaustive({
          axes: {
            estree: [false, true] as const,
            item: adversarialCases,
          },
          prop: ({ estree, item }) =>
            Effect.sync(() => {
              const found: Array<number> = [];
              const res = walkAst({
                adapter: TS_JS_WALKER_PRESET.adapter,
                classification,
                onHandled: (node) => {
                  const v = node["value"];
                  if (typeof v === "number") found.push(v);
                },
                root: parseBabel(item.source, estree),
              });
              assert.isTrue(
                res.ok,
                `${item.label} (estree=${String(estree)}): ${JSON.stringify(res.unhandled)}`
              );
              assert.deepStrictEqual(
                Arr.sort(found, Order.Number),
                Arr.sort(item.expected, Order.Number),
                `${item.label} (estree=${String(estree)})`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const syntaxVerdict = yield* exhaustive({
          axes: {
            estree: [false, true] as const,
            source: JS_SYNTAX,
          },
          prop: ({ estree, source }) =>
            Effect.sync(() => {
              const res = walkAst({
                adapter: TS_JS_WALKER_PRESET.adapter,
                classification: classifyWithPreset({
                  preset: TS_JS_WALKER_PRESET,
                }),
                root: parseBabel(source, estree),
              });
              assert.isTrue(
                res.ok,
                `estree=${String(estree)} ${source}: ${JSON.stringify(res.unhandled)}`
              );
            }),
        });
        assert.strictEqual(
          syntaxVerdict._tag,
          "Passed",
          JSON.stringify(syntaxVerdict)
        );

        const alienVerdict = yield* exhaustive({
          axes: {
            alien: [
              { type: "DoExpression", body: { type: "BlockStatement" } },
              { type: "TSFutureType", target: { type: "Identifier" } },
              { type: "WithStatement", object: { type: "Identifier" } },
              { value: 999 },
            ] as const,
          },
          prop: ({ alien }) =>
            Effect.sync(() => {
              const root: JsNode = {
                type: "Program",
                body: [
                  {
                    type: "FunctionDeclaration",
                    id: { type: "Identifier", name: "fee" },
                    params: [
                      {
                        type: "AssignmentPattern",
                        left: { type: "Identifier", name: "rate" },
                        right: alien,
                      },
                    ],
                    body: { type: "BlockStatement", body: [] },
                  },
                ],
              };
              const res = walkAst({
                adapter: TS_JS_WALKER_PRESET.adapter,
                classification: classifyWithPreset({
                  preset: TS_JS_WALKER_PRESET,
                }),
                root,
              });
              assert.isFalse(res.ok);
              assert.strictEqual(res.unhandled.length, 1);
              assert.strictEqual(res.unhandled[0]?._tag, "UnhandledAstNode");
              assert.strictEqual(res.unhandled[0]?.kind, jsKind(alien));
              assert.strictEqual(res.unhandled[0]?.reason, "unclassified");
              assert.deepStrictEqual(res.unhandled[0]?.path, [
                "body[0]",
                "params[0]",
                "right",
              ]);
            }),
        });
        assert.strictEqual(
          alienVerdict._tag,
          "Passed",
          JSON.stringify(alienVerdict)
        );

        const omittedRes = walkAst({
          adapter: TS_JS_WALKER_PRESET.adapter,
          classification: classifyWithPreset({
            excludeKinds: ["AssignmentPattern"],
            preset: TS_JS_WALKER_PRESET,
          }),
          root: parseBabel(
            "function fee({ rate = 999 }) { return rate; }",
            false
          ),
        });
        assert.isFalse(omittedRes.ok);
        assert.strictEqual(omittedRes.unhandled[0]?.kind, "AssignmentPattern");
      }),
    TIMEOUT
  );

  it.effect(
    "keeps TS/JS and Rust presets strictly disjoint, covers every tree-sitter-rust node kind, and fails closed on unknown Rust nodes",
    () =>
      Effect.gen(function* () {
        const rust = getRust();
        const checkPresetDisjoint = <N>(preset: AstWalkerPreset<N>): void => {
          assert.isTrue(Str.isNonEmpty(preset.name));
          const table = classifyWithPreset({ preset });
          for (const kind of preset.provenInert) {
            assert.isFalse(
              preset.traverseChildren.has(kind),
              `${preset.name} overlap: ${kind}`
            );
            assert.deepStrictEqual(classifyAstNodeKind({ kind, table }), {
              _tag: "Classified",
              classification: "ProvenInert",
            });
          }
          for (const kind of preset.traverseChildren) {
            assert.deepStrictEqual(classifyAstNodeKind({ kind, table }), {
              _tag: "Classified",
              classification: "TraverseChildren",
            });
          }
        };
        checkPresetDisjoint(TS_JS_WALKER_PRESET);
        checkPresetDisjoint(RUST_WALKER_PRESET);

        const rustKinds = Arr.dedupe(
          Arr.filter(
            Arr.makeBy(rust.nodeTypeCount, (id) =>
              rust.nodeTypeIsNamed(id) && rust.nodeTypeIsVisible(id)
                ? (rust.nodeTypeForId(id) ?? "")
                : ""
            ),
            Str.isNonEmpty
          )
        );
        const rustTable = classifyWithPreset({
          extraProvenInert: [],
          extraTraverseChildren: [],
          handled: ["integer_literal", "float_literal"],
          preset: RUST_WALKER_PRESET,
        });
        const grammarVerdict = yield* exhaustive({
          axes: {
            kind: rustKinds,
            alien: [false, true] as const,
          },
          prop: ({ kind, alien }) =>
            Effect.sync(() => {
              const name = alien ? `future_${kind}` : kind;
              const out = classifyAstNodeKind({ kind: name, table: rustTable });
              assert.strictEqual(out._tag === "Unclassified", alien, name);
            }),
        });
        assert.strictEqual(
          grammarVerdict._tag,
          "Passed",
          JSON.stringify(grammarVerdict)
        );

        const parser = new Parser();
        parser.setLanguage(rust);
        const rustCases: ReadonlyArray<{
          readonly expected: ReadonlyArray<string>;
          readonly source: string;
        }> = [
          {
            source:
              "/* lead */ fn f(amount: u64) -> u64 { scale::<10000>(amount) } // trail",
            expected: ["10000"],
          },
          {
            source:
              "fn f(amount: u64) -> u64 { scale::<{ 10000 + 25 }>(amount) }",
            expected: ["10000", "25"],
          },
          {
            source: "#[fee(999)] fn f(amount: u64) -> u64 { amount + 7 }",
            expected: ["999", "7"],
          },
          {
            source: "struct S<const N: usize = 777>([u8; 888]);",
            expected: ["777", "888"],
          },
        ];

        const parseVerdict = yield* exhaustive({
          axes: { item: rustCases },
          prop: ({ item }) =>
            Effect.sync(() => {
              const tree = parser.parse(item.source);
              assert.isNotNull(tree);
              const literals: Array<string> = [];
              const res = walkAst<RustTreeNode>({
                adapter: RUST_WALKER_PRESET.adapter,
                classification: rustTable,
                onHandled: (node) => {
                  const text =
                    "text" in node && typeof node.text === "string"
                      ? node.text
                      : "";
                  literals.push(text);
                },
                root: tree.rootNode,
              });
              assert.isTrue(res.ok, JSON.stringify(res.unhandled));
              assert.deepStrictEqual(literals, [...item.expected]);
              tree.delete();
            }),
        });
        parser.delete();
        assert.strictEqual(
          parseVerdict._tag,
          "Passed",
          JSON.stringify(parseVerdict)
        );

        const syntheticRust: RustTreeNode = {
          type: "source_file",
          startIndex: 0,
          endIndex: 20,
          startPosition: { row: 0, column: 0 },
          namedChildren: [
            null,
            {
              type: "type_arguments",
              startIndex: 8,
              endIndex: 18,
              startPosition: { row: 0, column: 8 },
              namedChildren: [
                {
                  type: "future_const_generic_expr",
                  startIndex: 10,
                  endIndex: 15,
                  startPosition: { row: 0, column: 10 },
                  namedChildren: [],
                },
              ],
            },
          ],
        };
        const syntheticRes = walkAst({
          adapter: RUST_WALKER_PRESET.adapter,
          classification: rustTable,
          root: syntheticRust,
        });
        assert.isFalse(syntheticRes.ok);
        assert.strictEqual(syntheticRes.unhandled.length, 1);
        assert.strictEqual(
          syntheticRes.unhandled[0]?.kind,
          "future_const_generic_expr"
        );
        assert.strictEqual(syntheticRes.unhandled[0]?.line, 1);
        assert.strictEqual(syntheticRes.unhandled[0]?.column, 10);
        assert.deepStrictEqual(syntheticRes.unhandled[0]?.path, [
          "namedChildren[1]",
          "namedChildren[0]",
        ]);
      }),
    TIMEOUT
  );
};
