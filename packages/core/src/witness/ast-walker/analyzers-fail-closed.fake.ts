import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { jsKind, type JsNode, type JsVal } from "../ast-walker.ts";
import { scanJsProgram } from "../dx.ts";
import {
  classifyTsProfile,
  classifyTsProgram,
  extractJsModule,
  parseJsSync,
} from "../js-parse.ts";
import {
  analyzeNondeterminism,
  nondeterminismOffsets,
} from "../nondeterminism.ts";
import {
  canTriggerObligation,
  collectExportedFunctions,
} from "../obligation-helpers.ts";
import {
  findUnhandledObligationNodes,
  hasObligationTrigger,
} from "../obligation-syntax.ts";
import {
  analyzeObligations,
  detectTautologicalObligations,
} from "../obligation-tautology.ts";
import { JS_SYNTAX, parseJs, TIMEOUT } from "./fixtures.fake.ts";

export const registerAnalyzersFailClosed = (): void => {
  it.effect(
    "fails closed on unhandled AST nodes in js-parse module and profile analyzers while preserving valid profile findings",
    () =>
      Effect.gen(function* () {
        const aliens: ReadonlyArray<{
          readonly column: number;
          readonly line: number;
          readonly node: JsNode;
          readonly start: number;
        }> = [
          {
            start: 19,
            line: 2,
            column: 4,
            node: {
              type: "DoExpression",
              start: 19,
              end: 27,
              loc: { start: { line: 2, column: 4 } },
              body: { type: "BlockStatement", body: [] },
            },
          },
          {
            start: 33,
            line: 3,
            column: 6,
            node: {
              type: "TSFutureType",
              start: 33,
              end: 41,
              loc: { start: { line: 3, column: 6 } },
              target: { type: "Identifier", name: "x" },
            },
          },
          {
            start: 51,
            line: 4,
            column: 2,
            node: {
              value: 42,
              start: 51,
              end: 53,
              loc: { start: { line: 4, column: 2 } },
            },
          },
        ];
        const placements: ReadonlyArray<(alien: JsNode) => JsNode> = [
          (alien) => ({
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
          }),
          (alien) => ({
            type: "Program",
            body: [
              {
                type: "ExpressionStatement",
                expression: {
                  type: "ObjectExpression",
                  properties: [
                    {
                      type: "Property",
                      computed: true,
                      key: alien,
                      value: { type: "Literal", value: 1 },
                    },
                  ],
                },
              },
            ],
          }),
        ];

        const verdict = yield* exhaustive({
          axes: { alien: aliens, place: placements },
          prop: ({ alien, place }) =>
            Effect.sync(() => {
              const program = place(alien.node);
              const mod = extractJsModule({
                program,
                source: 'import("./lazy.ts")',
              });
              assert.deepStrictEqual(mod.dynamicImports, [
                { start: alien.start },
              ]);
              const diags = classifyTsProgram({
                program,
                filePath: "src/app.ts",
              });
              assert.strictEqual(diags.length, 1);
              assert.strictEqual(diags[0]?.profileRow, "typescript.syntax");
              assert.strictEqual(
                diags[0]?.construct,
                `unhandled AST node (${jsKind(alien.node)})`
              );
              assert.strictEqual(diags[0]?.line, alien.line);
              assert.strictEqual(diags[0]?.column, alien.column + 1);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const withMod = parseJsSync({
          filename: "src/case.cjs",
          source: 'with (x) { f(); }\nconst s = "import(";\n',
        }).module;
        assert.isAbove(withMod.dynamicImports.length, 0);

        const profileDiags = classifyTsProfile(
          "with (x) { eval(y); delete o.k; import('./a'); }",
          "src/case.cjs"
        );
        const constructs = new Set(Arr.map(profileDiags, (d) => d.construct));
        assert.isTrue(constructs.has("with"));
        assert.isTrue(constructs.has("eval"));
        assert.isTrue(constructs.has("delete"));
        assert.isTrue(constructs.has("import()"));
        assert.isFalse(
          Arr.some(profileDiags, (d) =>
            Str.startsWith("unhandled AST node")(d.construct)
          )
        );
      }),
    TIMEOUT
  );

  it.effect(
    "fails closed on unhandled AST nodes in nondeterminism and dx analyzers without weakening existing findings",
    () =>
      Effect.gen(function* () {
        const aliens: ReadonlyArray<JsNode> = [
          {
            type: "DoExpression",
            start: 14,
            loc: { start: { line: 2, column: 2 } },
            body: { type: "BlockStatement", body: [] },
          },
          {
            type: "TSFutureType",
            start: 28,
            loc: { start: { line: 3, column: 0 } },
          },
          {
            type: "WithStatement",
            start: 42,
            loc: { start: { line: 4, column: 0 } },
            object: { type: "Identifier", name: "x" },
            body: { type: "BlockStatement", body: [] },
          },
          {
            value: 7,
            start: 56,
            loc: { start: { line: 5, column: 1 } },
          },
        ];

        const verdict = yield* exhaustive({
          axes: { alien: aliens },
          prop: ({ alien }) =>
            Effect.sync(() => {
              const expectedStart =
                typeof alien["start"] === "number" ? alien["start"] : 0;
              const program: JsNode = {
                type: "Program",
                body: [
                  {
                    type: "FunctionDeclaration",
                    id: { type: "Identifier", name: "f" },
                    params: [
                      {
                        type: "AssignmentPattern",
                        left: { type: "Identifier", name: "x" },
                        right: alien,
                      },
                    ],
                    body: { type: "BlockStatement", body: [] },
                  },
                ],
              };
              const ndAnalysis = analyzeNondeterminism(program);
              assert.strictEqual(ndAnalysis.unhandled.length, 1);
              assert.strictEqual(ndAnalysis.unhandled[0]?.kind, jsKind(alien));
              assert.deepStrictEqual(ndAnalysis.offsets, [expectedStart]);
              assert.deepStrictEqual(nondeterminismOffsets(program), [
                expectedStart,
              ]);

              const scan = scanJsProgram(program);
              assert.strictEqual(scan.unhandled.length, 1);
              assert.strictEqual(scan.unhandled[0]?.kind, jsKind(alien));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const withDiags = W.collectDiagnostics({
          filename: "src/case.cjs",
          source: "with (x) { f(); }\n",
        });
        assert.isTrue(
          Arr.some(
            withDiags,
            (d) =>
              d.code === "PROOFSEAM_ANALYZER_REFUSAL" &&
              Str.includes("WithStatement")(d.message)
          ),
          JSON.stringify(withDiags)
        );

        const validDiags = W.collectDiagnostics({
          filename: "src/case.ts",
          source:
            'import { randomUUID } from "node:crypto";\nexport const id = () => randomUUID();\nexport const run = (s: string) => eval(s);\n',
        });
        const codes = new Set(Arr.map(validDiags, (d) => d.code));
        assert.isTrue(codes.has("PROOFSEAM_NONDETERMINISM"));
        assert.isTrue(codes.has("PROOFSEAM_UNSAFE_CODE"));
        assert.isFalse(codes.has("PROOFSEAM_ANALYZER_REFUSAL"));

        const declareAnalysis = analyzeNondeterminism(
          parseJs("declare const Date: { now(): number };")
        );
        assert.deepStrictEqual(declareAnalysis.offsets, []);
        assert.deepStrictEqual(declareAnalysis.unhandled, []);
      }),
    TIMEOUT
  );

  it.effect(
    "fails closed on unhandled AST nodes across obligation analyzers and helper traversals",
    () =>
      Effect.gen(function* () {
        const aliens: ReadonlyArray<JsNode> = [
          { type: "DoExpression", start: 11, body: { type: "BlockStatement" } },
          { type: "TSFutureType", start: 23 },
          {
            type: "WithStatement",
            start: 37,
            object: { type: "Identifier", name: "x" },
            body: { type: "BlockStatement", body: [] },
          },
          { value: 9, start: 49 },
        ];

        const verdict = yield* exhaustive({
          axes: { alien: aliens },
          prop: ({ alien }) =>
            Effect.sync(() => {
              const expectedStart =
                typeof alien["start"] === "number" ? alien["start"] : 0;
              const runtimeBody: ReadonlyArray<JsVal> = [
                {
                  type: "ExportNamedDeclaration",
                  declaration: {
                    type: "FunctionDeclaration",
                    id: { type: "Identifier", name: "exportedFn" },
                    params: [
                      {
                        type: "AssignmentPattern",
                        left: { type: "Identifier", name: "x" },
                        right: alien,
                      },
                    ],
                    body: { type: "BlockStatement", body: [] },
                  },
                },
              ];
              const runtimeProgram: JsNode = {
                type: "Program",
                body: runtimeBody,
              };
              const unhandled = findUnhandledObligationNodes(runtimeProgram);
              assert.strictEqual(unhandled.length, 1);
              assert.strictEqual(unhandled[0]?.kind, jsKind(alien));
              assert.isTrue(hasObligationTrigger(runtimeProgram));
              assert.isTrue(canTriggerObligation(runtimeProgram));
              assert.strictEqual(
                collectExportedFunctions(runtimeProgram).size,
                0
              );

              const syntheticParsed: ReturnType<typeof parseJsSync> = {
                errors: [],
                module: {
                  dynamicImports: [],
                  staticExports: [],
                  staticImports: [],
                },
                program: {
                  type: "Program",
                  body: runtimeBody,
                },
              };
              assert.deepStrictEqual(
                analyzeObligations({ parsed: syntheticParsed, source: "" }),
                [{ kind: "unresolved", offset: expectedStart }]
              );

              const siblingAlienProgram: JsNode = {
                type: "Program",
                body: [
                  {
                    type: "ExportNamedDeclaration",
                    declaration: {
                      type: "FunctionDeclaration",
                      id: { type: "Identifier", name: "cleanFn" },
                      params: [],
                      body: { type: "BlockStatement", body: [] },
                    },
                  },
                  alien,
                ],
              };
              assert.strictEqual(
                collectExportedFunctions(siblingAlienProgram).size,
                0
              );

              const typeOnlyBody: ReadonlyArray<JsVal> = [
                {
                  type: "VariableDeclaration",
                  kind: "const",
                  declarations: [
                    {
                      type: "VariableDeclarator",
                      id: {
                        type: "Identifier",
                        name: "v",
                        typeAnnotation: {
                          type: "TSTypeAnnotation",
                          typeAnnotation: alien,
                        },
                      },
                      init: { type: "Literal", value: 1 },
                    },
                  ],
                },
              ];
              const typeOnlyAlienProgram: JsNode = {
                type: "Program",
                body: typeOnlyBody,
              };
              assert.isTrue(canTriggerObligation(typeOnlyAlienProgram));
              assert.strictEqual(
                findUnhandledObligationNodes(typeOnlyAlienProgram).length,
                1
              );
              assert.deepStrictEqual(
                analyzeObligations({
                  parsed: {
                    errors: [],
                    module: {
                      dynamicImports: [],
                      staticExports: [],
                      staticImports: [],
                    },
                    program: {
                      type: "Program",
                      body: typeOnlyBody,
                    },
                  },
                  source: "",
                }),
                [{ kind: "unresolved", offset: expectedStart }]
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        assert.deepStrictEqual(
          detectTautologicalObligations({
            filename: "src/case.cjs",
            source: "with (x) { const a = 1; }\n",
          }),
          [{ kind: "unresolved", offset: 0 }]
        );

        const cleanSyntaxVerdict = yield* exhaustive({
          axes: { source: JS_SYNTAX },
          prop: ({ source }) =>
            Effect.sync(() => {
              assert.deepStrictEqual(
                findUnhandledObligationNodes(parseJs(source)),
                []
              );
            }),
        });
        assert.strictEqual(
          cleanSyntaxVerdict._tag,
          "Passed",
          JSON.stringify(cleanSyntaxVerdict)
        );
      }),
    TIMEOUT
  );
};
