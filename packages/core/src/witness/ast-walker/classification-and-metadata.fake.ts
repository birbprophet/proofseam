import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  type AstChildEntry,
  type AstNodeClassification,
  type AstNodeClassificationTable,
  type AstNodeLocation,
  type AstWalkContext,
  type AstWalkControl,
  type AstWalkerAdapter,
  type AstWalkInput,
  type AstWalkResult,
  type ClassificationOutcome,
  classifyAstNodeKind,
  JS_AST_METADATA_KEYS,
  jsChildEntries,
  type JsNode,
  type UnhandledAstNode,
  walkAst,
} from "../ast-walker.ts";
import { iterableOf, TIMEOUT } from "./fixtures.fake.ts";

export const registerClassificationAndMetadata = (): void => {
  it.effect(
    "matches a reference oracle for Handled, TraverseChildren, ProvenInert, Unclassified, and Ambiguous nodes",
    () =>
      Effect.gen(function* () {
        interface SynthNode {
          readonly id: number;
          readonly kind: string;
          readonly stop: boolean;
          readonly parent: SynthNode | undefined;
          readonly edge: string;
          readonly children: Array<SynthNode>;
        }
        const synthKinds = [
          "HandledKind",
          "TraverseKind",
          "TraverseKind",
          "InertKind",
          "UnknownKind",
          "AmbiguousKind",
        ] as const;
        const table: AstNodeClassificationTable = {
          handled: new Set(["HandledKind", "AmbiguousKind"]),
          traverseChildren: new Set(["RootKind", "TraverseKind"]),
          provenInert: new Set(["InertKind", "AmbiguousKind"]),
        };
        const adapter: AstWalkerAdapter<SynthNode> = {
          childrenOf: (node): ReadonlyArray<AstChildEntry<SynthNode>> =>
            Arr.map(node.children, (child) => ({
              edge: child.edge,
              node: child,
            })),
          kindOf: (node) => node.kind,
          locationOf: (node): AstNodeLocation => ({
            column: node.id,
            end: node.id + 1,
            line: node.id + 1,
            start: node.id,
          }),
        };
        const adapters: ReadonlyArray<AstWalkInput<SynthNode>["adapter"]> = [
          adapter,
          {
            ...adapter,
            childrenOf: (node) => iterableOf(adapter.childrenOf(node)),
          },
        ];
        const both = (
          check: (input: AstWalkInput<SynthNode>["adapter"]) => void
        ) =>
          Effect.sync(() => {
            for (const input of adapters) check(input);
          });
        const synthAncestors = (node: SynthNode): ReadonlyArray<SynthNode> =>
          node.parent === undefined
            ? []
            : [...synthAncestors(node.parent), node.parent];
        const synthPath = (node: SynthNode): ReadonlyArray<string> =>
          node.parent === undefined
            ? []
            : [...synthPath(node.parent), node.edge];

        const verdict = yield* checkTape({
          seed: 0x299_0010,
          runs: 350,
          gen: (t) =>
            Arr.makeBy(12, (idx) => ({
              parent: t.pick([0, 1, 2, 3, 4, 5, 6]) ?? 0,
              kind: t.pick(synthKinds) ?? "TraverseKind",
              stop: t.pick([false, false, true]) ?? false,
              edge: `child_${String(idx)}`,
            })),
          prop: (rows) =>
            both((input) => {
              const root: SynthNode = {
                id: 0,
                kind: "RootKind",
                stop: false,
                parent: undefined,
                edge: "",
                children: [],
              };
              const nodes: Array<SynthNode> = [root];
              for (const row of rows) {
                const parent = nodes[row.parent % nodes.length] ?? root;
                const node: SynthNode = {
                  id: nodes.length,
                  kind: row.kind,
                  stop: row.stop,
                  parent,
                  edge: row.edge,
                  children: [],
                };
                parent.children.push(node);
                nodes.push(node);
              }
              const visitedEvents: Array<string> = [];
              const handledIds: Array<number> = [];
              const walkInput: AstWalkInput<SynthNode> = {
                adapter: input,
                classification: table,
                handlers: {
                  HandledKind: (
                    node,
                    ctx: AstWalkContext<SynthNode>
                  ): AstWalkControl => {
                    handledIds.push(node.id);
                    assert.strictEqual(ctx.kind, node.kind);
                    assert.deepStrictEqual(ctx.path, synthPath(node));
                    assert.strictEqual(ctx.depth, synthAncestors(node).length);
                    return node.stop ? "stop" : "continue";
                  },
                },
                onVisit: (
                  node,
                  classification: AstNodeClassification,
                  ctx: AstWalkContext<SynthNode>
                ) => {
                  visitedEvents.push(`${classification}:${String(node.id)}`);
                  assert.strictEqual(ctx.ancestors.length, ctx.depth);
                },
                root,
              };
              const result: AstWalkResult<SynthNode> = walkAst(walkInput);
              const blocksDescent = (node: SynthNode): boolean => {
                const out: ClassificationOutcome = classifyAstNodeKind({
                  kind: node.kind,
                  table,
                });
                if (out._tag === "Unclassified") return true;
                if (out.classification === "ProvenInert") return true;
                return out.classification === "Handled" && node.stop;
              };
              const expectedVisited: Array<string> = [];
              const expectedHandled: Array<number> = [];
              const expectedUnhandled: Array<string> = [];
              for (const node of nodes) {
                const above = synthAncestors(node);
                if (Arr.some(above, blocksDescent)) continue;
                const out = classifyAstNodeKind({ kind: node.kind, table });
                if (out._tag === "Unclassified") {
                  expectedUnhandled.push(
                    `${out.reason}:${node.kind}:${Arr.join(synthPath(node), ".")}`
                  );
                } else {
                  expectedVisited.push(
                    `${out.classification}:${String(node.id)}`
                  );
                  if (out.classification === "Handled")
                    expectedHandled.push(node.id);
                }
              }
              const actualUnhandled = Arr.map(
                result.unhandled,
                (u: UnhandledAstNode<SynthNode>) => {
                  assert.strictEqual(u._tag, "UnhandledAstNode");
                  assert.strictEqual(u.line, u.node.id + 1);
                  return `${u.reason}:${u.kind}:${Arr.join(u.path, ".")}`;
                }
              );
              assert.deepStrictEqual(
                new Set(visitedEvents),
                new Set(expectedVisited)
              );
              assert.strictEqual(
                Arr.length(visitedEvents),
                Arr.length(expectedVisited)
              );
              assert.deepStrictEqual(
                new Set(handledIds),
                new Set(expectedHandled)
              );
              assert.strictEqual(
                Arr.length(handledIds),
                Arr.length(expectedHandled)
              );
              assert.deepStrictEqual(
                new Set(actualUnhandled),
                new Set(expectedUnhandled)
              );
              assert.strictEqual(
                actualUnhandled.length,
                expectedUnhandled.length
              );
              assert.strictEqual(result.ok, expectedUnhandled.length === 0);
              assert.strictEqual(
                result.visitedCount,
                result.handledCount + result.traversedCount + result.inertCount
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const cyclic: SynthNode = {
          id: 99,
          kind: "TraverseKind",
          stop: false,
          parent: undefined,
          edge: "self",
          children: [],
        };
        cyclic.children.push(cyclic);
        for (const input of adapters) {
          const cyclicResult = walkAst<SynthNode>({
            adapter: input,
            classification: table,
            root: cyclic,
          });
          assert.isTrue(cyclicResult.ok);
          assert.strictEqual(cyclicResult.visitedCount, 2);
        }
      }),
    TIMEOUT
  );

  it.effect(
    "excludes explicit metadata keys and prototype properties while walking every own AST child",
    () =>
      Effect.gen(function* () {
        const requiredMeta = [
          "loc",
          "start",
          "end",
          "range",
          "extra",
          "leadingComments",
          "trailingComments",
          "innerComments",
          "type",
        ] as const;
        for (const key of requiredMeta)
          assert.isTrue(JS_AST_METADATA_KEYS.has(key), key);

        const verdict = yield* exhaustive({
          axes: {
            metaKey: requiredMeta,
            shape: ["single", "array"] as const,
          },
          prop: ({ metaKey, shape }) =>
            Effect.sync(() => {
              const sentinel = { type: "PoisonCommentOrMeta" };
              const metaValue = shape === "array" ? [sentinel] : sentinel;
              const realChild = { type: "NumericLiteral", value: 999 };
              const realListItem = { type: "NumericLiteral", value: 1000 };
              const base: JsNode = {
                type: "AssignmentPattern",
                __proto__: { inherited: { type: "PoisonProto" } },
                left: { type: "Identifier", name: "rate" },
                right: realChild,
                decorators: [null, realListItem],
                [metaKey]: metaKey === "type" ? "AssignmentPattern" : metaValue,
              };
              const entries = jsChildEntries(base);
              const edges = Arr.map(entries, (e) => e.edge);
              assert.deepStrictEqual(edges, ["left", "right", "decorators[1]"]);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const regexEntries = jsChildEntries({
          type: "Literal",
          regex: { pattern: "abc", flags: "g" },
          value: /abc/g,
        });
        assert.deepStrictEqual(regexEntries, []);
        const tplEntries = jsChildEntries({
          type: "TemplateElement",
          value: { raw: "x", cooked: "x" },
        });
        assert.deepStrictEqual(tplEntries, []);
      }),
    TIMEOUT
  );
};
