import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";
import { type Language, Parser } from "web-tree-sitter";

import {
  auditSyntax,
  JS_GRAMMAR,
  jsKind,
  type JsNode,
  jsPatternParts,
  RUST_GRAMMAR,
  rustGenericRole,
  rustRole,
} from "../ast-walker.ts";
import {
  ancestors,
  astWalkerOps,
  JS_SYNTAX,
  MODEL_ROLES,
  type ModelNode,
  parseJs,
  SITES,
  TIMEOUT,
  TS_FILE,
} from "./fixtures.fake.ts";

const { gate } = astWalkerOps;

export const registerGrammarAndSites = (getRust: () => Language): void => {
  it.effect(
    "agrees with an ancestor oracle on which nodes are unhandled or unreached",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x299_0001,
          runs: 400,
          gen: (t) =>
            Arr.makeBy(14, () => ({
              parent: t.pick([0, 1, 2, 3, 4, 5, 6, 7]) ?? 0,
              role: t.pick(MODEL_ROLES) ?? "value",
              settled: t.pick([false, false, false, true]) ?? false,
            })),
          prop: (rows) =>
            Effect.sync(() => {
              const root: ModelNode = {
                id: 0,
                role: "structural",
                parent: undefined,
                children: [],
              };
              const nodes = [root];
              const settled = new Set<unknown>();
              for (const row of rows) {
                const parent = nodes[row.parent % nodes.length] ?? root;
                const node: ModelNode = {
                  id: nodes.length,
                  role: row.role,
                  parent,
                  children: [],
                };
                parent.children.push(node);
                nodes.push(node);
                if (row.settled) settled.add(node.id);
              }
              const seen: Array<string> = [];
              auditSyntax<ModelNode>({
                grammar: {
                  childrenOf: (node) => node.children,
                  idOf: (node) => node.id,
                  roleOf: (node) => node.role,
                },
                root,
                settled,
                unhandled: (node) => seen.push(`unhandled:${String(node.id)}`),
                unreached: (node) => seen.push(`unreached:${String(node.id)}`),
              });
              const expected = Arr.flatMap(nodes, (node) => {
                const above = ancestors(node);
                if (Arr.some(above, (a) => a.role !== "structural")) return [];
                if (node.role === "unhandled")
                  return [`unhandled:${String(node.id)}`];
                return node.role === "value" &&
                  !Arr.some([...above, node], (a) => settled.has(a.id))
                  ? [`unreached:${String(node.id)}`]
                  : [];
              });
              assert.deepStrictEqual(new Set(seen), new Set(expected));
              assert.strictEqual(seen.length, expected.length);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "classifies every named node kind of the pinned Rust grammar",
    () =>
      Effect.gen(function* () {
        const rust = getRust();
        const kinds = Arr.dedupe(
          Arr.filter(
            Arr.makeBy(rust.nodeTypeCount, (id) =>
              rust.nodeTypeIsNamed(id) && rust.nodeTypeIsVisible(id)
                ? (rust.nodeTypeForId(id) ?? "")
                : ""
            ),
            Str.isNonEmpty
          )
        );
        assert.isAbove(kinds.length, 150);
        const verdict = yield* exhaustive({
          axes: { kind: kinds, alien: [false, true] as const },
          prop: ({ kind, alien }) =>
            Effect.sync(() => {
              const name = alien ? `future_${kind}` : kind;
              assert.strictEqual(rustRole(name) === "unhandled", alien, name);
              if (alien) assert.strictEqual(rustGenericRole(name), "unhandled");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const generic = yield* exhaustive({
          axes: {
            row: [
              ["block", "constant"],
              ["integer_literal", "constant"],
              ["negative_literal", "constant"],
              ["type_arguments", "type"],
              ["array_type", "type"],
              ["type_identifier", "type"],
              ["lifetime", "inert"],
              ["primitive_type", "inert"],
              ["macro_invocation", "unhandled"],
            ] as const,
          },
          prop: ({ row: [kind, role] }) =>
            Effect.sync(() => {
              assert.strictEqual(rustGenericRole(kind), role, kind);
            }),
        });
        assert.strictEqual(generic._tag, "Passed", JSON.stringify(generic));
      }),
    TIMEOUT
  );

  it.effect(
    "handles every JavaScript, TypeScript, and JSX form and refuses unknown kinds anywhere",
    () =>
      Effect.gen(function* () {
        const unhandled = (root: JsNode): ReadonlyArray<string> => {
          const out: Array<string> = [];
          auditSyntax({
            grammar: JS_GRAMMAR,
            root,
            settled: new Set(),
            unhandled: (node) => out.push(jsKind(node)),
            unreached: () => undefined,
          });
          return out;
        };
        const verdict = yield* exhaustive({
          axes: {
            source: JS_SYNTAX,
            alien: [
              undefined,
              { type: "DoExpression" },
              { type: "TSFutureType" },
              { value: 5 },
            ] as const,
          },
          prop: ({ source, alien }) =>
            Effect.sync(() => {
              const program = parseJs(source);
              const root: JsNode = {
                type: "Program",
                __proto__: { inherited: { type: "DoExpression" } },
                body: [
                  program,
                  { type: "ExpressionStatement", expression: alien },
                ],
              };
              assert.deepStrictEqual(
                unhandled(root),
                alien === undefined ? [] : [jsKind(alien)],
                source
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "visits every default, key, decorator, and target of nested binding patterns",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x299_0002,
          runs: 300,
          gen: (t) =>
            Arr.makeBy(
              6,
              () =>
                t.pick([
                  "array",
                  "default",
                  "key",
                  "nested",
                  "rest",
                ] as const) ?? "default"
            ),
          prop: (layers) =>
            Effect.sync(() => {
              const planted: Array<string> = [];
              let pattern = "leaf";
              for (const [i, layer] of layers.entries()) {
                const literal = String(1000 + i);
                if (layer === "array") pattern = `[, ${pattern}]`;
                else if (layer === "nested") pattern = `{ n: ${pattern} }`;
                else if (layer === "rest") pattern = `[...${pattern}]`;
                else {
                  planted.push(literal);
                  pattern =
                    layer === "key"
                      ? `{ [${literal}]: ${pattern} }`
                      : `{ d: ${pattern} = ${literal} }`;
                }
              }
              pattern = Str.replaceAll(/\} = (\d+) = \d+/gu, "} = $1")(pattern);
              for (const [source, count] of [
                [`function f(${pattern}) {}`, planted.length],
                [`const ${pattern} = input;`, planted.length],
                [`(${pattern} = input);`, planted.length],
                [`try {} catch (${pattern}) {}`, planted.length],
                [`for (const ${pattern} of input) {}`, planted.length],
              ] as const) {
                if (Str.includes("(leaf = input)")(source)) continue;
                const { violations } = gate(TS_FILE, source);
                assert.deepStrictEqual(
                  Arr.dedupe(Arr.map(violations, (v) => v.expression)).length,
                  count,
                  `${source}: ${JSON.stringify(violations)}`
                );
                assert.isTrue(
                  Arr.every(
                    violations,
                    (v) => v.code === "hardcoded-magic-constant"
                  ),
                  source
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const name = {
          type: "Identifier",
          decorators: [{ type: "Decorator" }],
        };
        const parts = jsPatternParts({
          type: "TSParameterProperty",
          parameter: {
            type: "ArrayPattern",
            elements: [
              null,
              { type: "AssignmentPattern", left: name, right: name },
              { type: "RestElement", argument: { type: "MemberExpression" } },
              {
                type: "ObjectPattern",
                properties: [
                  { type: "Property", value: { type: "FuturePattern" } },
                ],
              },
            ],
          },
        });
        const events = Arr.map(
          parts,
          ({ node, part }) => `${part}:${jsKind(node)}`
        );
        assert.deepStrictEqual(events, [
          "expression:Decorator",
          "initializer:AssignmentPattern",
          "expression:MemberExpression",
          "key:Property",
          "expression:FuturePattern",
        ]);
      }),
    TIMEOUT
  );

  it.effect(
    "keeps comments out of Rust children and separates literals",
    () =>
      Effect.gen(function* () {
        const rust = getRust();
        const parser = new Parser();
        parser.setLanguage(rust);
        const comments = ["", "/* a */ ", "// b\n", "/// c\n"] as const;
        const verdict = yield* exhaustive({
          axes: {
            before: comments,
            after: comments,
            literal: ["5", "1.5", "0x2710", "x"] as const,
          },
          prop: ({ before, after, literal }) =>
            Effect.sync(() => {
              const tree = parser.parse(
                `fn f() { g(${before}${literal}, ${after}7); }`
              );
              assert.isNotNull(tree);
              const values: Array<string> = [];
              auditSyntax({
                grammar: RUST_GRAMMAR,
                root: tree.rootNode,
                settled: new Set(),
                unhandled: (node) => values.push(node.type),
                unreached: (node) => values.push(node.text),
              });
              assert.deepStrictEqual(
                values,
                literal === "x" ? ["7"] : [literal, "7"]
              );
              const call = tree.rootNode.descendantsOfType("arguments")[0];
              assert.isDefined(call);
              assert.strictEqual(RUST_GRAMMAR.childrenOf(call).length, 2);
              tree.delete();
            }),
        });
        parser.delete();
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "accepts a literal at any inspected site exactly when it is trivial and refuses opaque syntax",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            site: SITES,
            literal: ["1", "5", "10000", "0x2710"] as const,
            comment: ["", "/* c */", "/* c */ /* 7 */ "] as const,
          },
          prop: ({ site, literal, comment }) =>
            Effect.sync(() => {
              const source = site.render(`${comment}${literal}`);
              const { accepted, violations } = gate(site.file, source);
              assert.strictEqual(
                accepted,
                literal === "1" && !site.opaque,
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );
};
