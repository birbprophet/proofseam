import { mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  type BuildEnvironment,
  type ChangedSeamsInput,
  type ImportEdge,
  type ImportGraphSnapshot,
  prepareChangedSeams,
  readChangedSeamsFromDisk,
  type SeamDefinition,
  selectChangedSeams,
  type SourceFileSnapshot,
} from "./changed-seams.ts";

interface ModelSymbol {
  readonly id: string;
  readonly name: string;
  readonly file: string;
  readonly kind: "value" | "const" | "type";
  readonly body: string;
  readonly deps: ReadonlyArray<string>;
}

interface ModelProgram {
  readonly symbols: ReadonlyArray<ModelSymbol>;
  readonly env: BuildEnvironment;
}

const encodeUnknownJson = S.encodeSync(S.fromJsonString(S.Unknown));

const renderTsProgram = (
  prog: ModelProgram,
  options?: {
    readonly reformat?: boolean;
    readonly extraComment?: string;
    readonly singleQuotes?: boolean;
    readonly injectDynamicIn?: string;
    readonly dropSymbol?: string;
    readonly duplicateSymbol?: string;
    readonly syntaxErrorIn?: string;
    readonly extraUnrelatedIn?: string;
  }
): {
  readonly files: ReadonlyArray<SourceFileSnapshot>;
  readonly graph: ImportGraphSnapshot;
} => {
  const byFile = new Map<string, Array<ModelSymbol>>();
  for (const sym of prog.symbols) {
    if (sym.name === options?.dropSymbol) continue;
    const list = byFile.get(sym.file) ?? [];
    list.push(sym);
    byFile.set(sym.file, list);
  }
  const symToFile = new Map<string, string>();
  for (const sym of prog.symbols) {
    if (sym.name !== options?.dropSymbol) {
      symToFile.set(sym.name, sym.file);
    }
  }
  const sep = options?.reformat ? "\n\n" : "\n";
  const quote = options?.singleQuotes ? "'" : '"';
  const files: Array<SourceFileSnapshot> = [];
  const edges: Array<ImportEdge> = [];

  for (const [filePath, syms] of byFile) {
    const importsBySource = new Map<string, Array<string>>();
    for (const sym of syms) {
      for (const dep of sym.deps) {
        const depFile = symToFile.get(dep);
        if (depFile !== undefined && depFile !== filePath) {
          const list = importsBySource.get(depFile) ?? [];
          if (!Arr.contains(list, dep)) list.push(dep);
          importsBySource.set(depFile, list);
        }
      }
    }
    const lines: Array<string> = [];
    for (const [depFile, names] of importsBySource) {
      const spec = `./${Str.replace(/\.ts$/u, "")(depFile)}`;
      lines.push(
        `import { ${Arr.join(names, ", ")} } from ${quote}${spec}${quote};`
      );
      edges.push({ from: filePath, specifier: spec, resolved: depFile });
    }
    for (const sym of syms) {
      const pad = options?.reformat ? "  " : "";
      if (sym.kind === "type") {
        lines.push(`export type ${sym.name} = ${sym.body};`);
      } else if (sym.kind === "const") {
        lines.push(`export const ${sym.name} = ${sym.body};`);
      } else {
        const body =
          options?.injectDynamicIn === sym.name
            ? `eval(${quote}1${quote}); return ${sym.body};`
            : `return ${sym.body};`;
        lines.push(
          `export function ${sym.name}(x: number): number {${pad}${body}${pad}}`
        );
      }
      if (options?.duplicateSymbol === sym.name) {
        lines.push(`export const ${sym.name} = 999;`);
      }
    }
    if (options?.extraUnrelatedIn === filePath) {
      lines.push("export const unusedExtra = 777;");
    }
    if (options?.syntaxErrorIn === filePath) {
      lines.push("export function broken( {");
    }
    const prefix =
      options?.extraComment !== undefined ? `// ${options.extraComment}\n` : "";
    files.push({
      path: filePath,
      content: `${prefix}${Arr.join(lines, sep)}\n`,
      language: "typescript",
    });
  }

  return { files, graph: { edges, complete: true } };
};

const independentReachable = (
  prog: ModelProgram,
  rootName: string
): ReadonlySet<string> => {
  const byName = new Map(Arr.map(prog.symbols, (s) => [s.name, s]));
  const seen = new Set<string>();
  const stack = [rootName];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur === undefined || seen.has(cur)) continue;
    seen.add(cur);
    const sym = byName.get(cur);
    if (sym === undefined) continue;
    for (const dep of sym.deps) stack.push(dep);
  }
  return seen;
};

const simpleFileRuleAffected = (
  input: ChangedSeamsInput,
  seam: SeamDefinition
): boolean => {
  if (!input.beforeGraph.complete || !input.afterGraph.complete) return true;
  if (
    encodeUnknownJson(input.beforeEnv ?? {}) !==
    encodeUnknownJson(input.afterEnv ?? {})
  ) {
    return true;
  }
  const beforeMap = new Map(
    Arr.map(input.beforeFiles, (f) => [f.path, f.content])
  );
  const afterMap = new Map(
    Arr.map(input.afterFiles, (f) => [f.path, f.content])
  );
  const allPaths = new Set([...beforeMap.keys(), ...afterMap.keys()]);
  for (const p of allPaths) {
    if (beforeMap.get(p) !== afterMap.get(p)) {
      const hintFiles = Arr.flatMap(seam.symbols, (s) =>
        s.hintFile === undefined ? [] : [s.hintFile]
      );
      if (hintFiles.length === 0 || Arr.contains(hintFiles, p)) return true;
    }
  }
  return false;
};

const makeBaseProgram = (): ModelProgram => ({
  symbols: [
    {
      id: "cfg",
      name: "cfgBase",
      file: "cfg.ts",
      kind: "const",
      body: "10",
      deps: [],
    },
    {
      id: "hlp",
      name: "scaleVal",
      file: "math.ts",
      kind: "value",
      body: "x + cfgBase",
      deps: ["cfgBase"],
    },
    {
      id: "ty",
      name: "Amount",
      file: "types.ts",
      kind: "type",
      body: "number",
      deps: [],
    },
    {
      id: "main",
      name: "computeA",
      file: "entry.ts",
      kind: "value",
      body: "scaleVal(x) as Amount",
      deps: ["scaleVal", "Amount"],
    },
    {
      id: "unrel",
      name: "computeB",
      file: "other.ts",
      kind: "value",
      body: "x * 3",
      deps: [],
    },
    {
      id: "sameFileUnrel",
      name: "localPeer",
      file: "entry.ts",
      kind: "value",
      body: "x + 5",
      deps: [],
    },
  ],
  env: {
    featureFlags: { strict: "1" },
    buildSettings: { target: "es2022" },
    toolVersions: { tsc: "7.1.2" },
  },
});

const failureSourceFor = (kind: string): string => {
  switch (kind) {
    case "unresolved-import":
      return 'import { ghost } from "./missing";\nexport function run() { return ghost(); }\n';
    case "dynamic-new-function":
      return 'export function run() { return new Function("return 1")(); }\n';
    case "dynamic-import-expr":
      return "export function run(p: string) { return import(p); }\n";
    case "dynamic-proxy":
      return "export function run(o: object) { return new Proxy(o, {}); }\n";
    case "parse-error":
      return "export function run( { return 1; }\n";
    default:
      return "export function run() { return 1; }\n";
  }
};

const expectedFailureReason = (kind: string): string => {
  switch (kind) {
    case "missing-symbol":
      return "symbol-missing";
    case "unresolved-import":
      return "unresolved-import";
    case "tool-version-change":
    case "build-setting-change":
      return "env-changed";
    case "unsupported-lang":
      return "unsupported-language";
    case "parse-error":
      return "parse-error";
    default:
      return "dynamic-construct";
  }
};

const rustAfterFixture = (
  kind: string,
  beforeFiles: ReadonlyArray<SourceFileSnapshot>,
  beforeGraph: ImportGraphSnapshot
): {
  readonly afterFiles: ReadonlyArray<SourceFileSnapshot>;
  readonly afterGraph: ImportGraphSnapshot;
} => {
  const libFile = beforeFiles[1];
  const macroFile = beforeFiles[0];
  if (libFile === undefined || macroFile === undefined) {
    return { afterFiles: beforeFiles, afterGraph: beforeGraph };
  }
  switch (kind) {
    case "reformat-move":
      return {
        afterFiles: [
          {
            path: "helpers.rs",
            content:
              "// moved\nmacro_rules! bump { ( $x:expr ) => { $x + 1 }; }\npub const BASE: u32 = 3;\n",
            language: "rust",
          },
          {
            path: "lib.rs",
            content:
              "use crate::helpers::{bump, BASE};\npub fn calc(x: u32) -> u32 {\n  bump!(x) + BASE\n}\n",
            language: "rust",
          },
        ],
        afterGraph: {
          edges: [
            {
              from: "lib.rs",
              specifier: "crate::helpers",
              resolved: "helpers.rs",
            },
          ],
          complete: true,
        },
      };
    case "macro-change":
      return {
        afterFiles: [
          {
            path: "macros.rs",
            content:
              "macro_rules! bump { ($x:expr) => { $x + 99 }; }\npub const BASE: u32 = 3;\n",
            language: "rust",
          },
          libFile,
        ],
        afterGraph: beforeGraph,
      };
    case "const-change":
      return {
        afterFiles: [
          {
            path: "macros.rs",
            content:
              "macro_rules! bump { ($x:expr) => { $x + 1 }; }\npub const BASE: u32 = 7;\n",
            language: "rust",
          },
          libFile,
        ],
        afterGraph: beforeGraph,
      };
    default:
      return {
        afterFiles: [
          macroFile,
          {
            path: "lib.rs",
            content:
              'use crate::macros::{bump, BASE};\npub fn calc(x: u32) -> u32 { let _ = env!("X"); bump!(x) + BASE }\n',
            language: "rust",
          },
        ],
        afterGraph: beforeGraph,
      };
  }
};

it.effect(
  "generated TypeScript edits never miss an affected seam and survive moves, splits, and reformatting",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 66301,
        runs: 80,
        gen: (t) => ({
          kind: t.int(0, 13),
          combineIntoEntry: t.int(0, 1) === 1,
          constVal: String(10 + t.int(0, 50)),
        }),
        prop: ({ kind, combineIntoEntry, constVal }) =>
          Effect.sync(() => {
            const rawBase = makeBaseProgram();
            const base: ModelProgram = {
              ...rawBase,
              symbols: Arr.map(rawBase.symbols, (s) => {
                if (s.name === "cfgBase") return { ...s, body: constVal };
                if (combineIntoEntry && s.name === "scaleVal") {
                  return { ...s, file: "entry.ts" };
                }
                return s;
              }),
            };
            const seams: ReadonlyArray<SeamDefinition> = [
              {
                id: "seamA",
                symbols: [
                  {
                    id: "symA",
                    name: "computeA",
                    language: "typescript",
                    hintFile: "entry.ts",
                  },
                ],
              },
              {
                id: "seamB",
                symbols: [
                  {
                    id: "symB",
                    name: "computeB",
                    language: "typescript",
                    hintFile: "other.ts",
                  },
                ],
              },
            ];
            const before = renderTsProgram(base);
            let afterProg: ModelProgram = base;
            let afterRendered = before;
            let afterEnv: BuildEnvironment = base.env;
            let afterGraphComplete = true;
            let forceAllAffected = false;
            let expectMovedForA = false;
            let expectRefusalForA = false;
            let changedTarget: string | undefined;

            if (kind === 0) {
              afterRendered = renderTsProgram(base, {
                reformat: true,
                extraComment: "reformatted",
                singleQuotes: true,
              });
              expectMovedForA = true;
            } else if (kind === 1) {
              afterProg = {
                ...base,
                symbols: Arr.map(base.symbols, (s) =>
                  s.name === "scaleVal" ? { ...s, file: "moved_math.ts" } : s
                ),
              };
              afterRendered = renderTsProgram(afterProg);
              expectMovedForA = true;
            } else if (kind === 2) {
              afterProg = {
                ...base,
                symbols: Arr.map(base.symbols, (s) =>
                  s.name === "computeA" ? { ...s, file: "split_entry.ts" } : s
                ),
              };
              afterRendered = renderTsProgram(afterProg);
              expectMovedForA = true;
            } else if (kind === 3) {
              changedTarget = "computeA";
              afterProg = {
                ...base,
                symbols: Arr.map(base.symbols, (s) =>
                  s.name === "computeA"
                    ? { ...s, body: "(scaleVal(x) + 1) as Amount" }
                    : s
                ),
              };
              afterRendered = renderTsProgram(afterProg);
            } else if (kind === 4) {
              changedTarget = "scaleVal";
              afterProg = {
                ...base,
                symbols: Arr.map(base.symbols, (s) =>
                  s.name === "scaleVal" ? { ...s, body: "x + cfgBase + 2" } : s
                ),
              };
              afterRendered = renderTsProgram(afterProg);
            } else if (kind === 5) {
              changedTarget = "cfgBase";
              afterProg = {
                ...base,
                symbols: Arr.map(base.symbols, (s) =>
                  s.name === "cfgBase" ? { ...s, body: "42" } : s
                ),
              };
              afterRendered = renderTsProgram(afterProg);
            } else if (kind === 6) {
              changedTarget = "Amount";
              afterProg = {
                ...base,
                symbols: Arr.map(base.symbols, (s) =>
                  s.name === "Amount" ? { ...s, body: "number | bigint" } : s
                ),
              };
              afterRendered = renderTsProgram(afterProg);
            } else if (kind === 7) {
              changedTarget = "computeB";
              afterProg = {
                ...base,
                symbols: Arr.map(base.symbols, (s) =>
                  s.name === "computeB" ? { ...s, body: "x * 9" } : s
                ),
              };
              afterRendered = renderTsProgram(afterProg);
            } else if (kind === 8) {
              afterRendered = renderTsProgram(base, {
                dropSymbol: "computeA",
              });
              expectRefusalForA = true;
            } else if (kind === 9) {
              afterRendered = renderTsProgram(base, {
                duplicateSymbol: "scaleVal",
              });
              expectRefusalForA = true;
            } else if (kind === 10) {
              afterRendered = renderTsProgram(base, {
                injectDynamicIn: "scaleVal",
              });
              expectRefusalForA = true;
            } else if (kind === 11) {
              afterGraphComplete = false;
              forceAllAffected = true;
              expectRefusalForA = true;
            } else if (kind === 12) {
              afterEnv = {
                ...base.env,
                featureFlags: { strict: "0" },
              };
              forceAllAffected = true;
            } else {
              afterRendered = renderTsProgram(base, {
                extraUnrelatedIn: "entry.ts",
              });
              expectMovedForA = true;
            }

            const input: ChangedSeamsInput = {
              seams,
              beforeFiles: before.files,
              afterFiles: afterRendered.files,
              beforeGraph: before.graph,
              afterGraph: {
                edges: afterRendered.graph.edges,
                complete: afterGraphComplete,
              },
              beforeEnv: base.env,
              afterEnv,
            };
            const res = selectChangedSeams(input);
            const evAOpt = Arr.findFirst(
              res.evaluations,
              (e) => e.seamId === "seamA"
            );
            const evBOpt = Arr.findFirst(
              res.evaluations,
              (e) => e.seamId === "seamB"
            );
            assert.isTrue(Option.isSome(evAOpt));
            assert.isTrue(Option.isSome(evBOpt));
            if (Option.isNone(evAOpt) || Option.isNone(evBOpt)) return;
            const evA = evAOpt.value;
            const evB = evBOpt.value;

            const reachA = independentReachable(base, "computeA");
            const reachB = independentReachable(base, "computeB");
            const modelAffectedA =
              forceAllAffected ||
              expectRefusalForA ||
              (changedTarget !== undefined && reachA.has(changedTarget));
            const modelAffectedB =
              forceAllAffected ||
              (changedTarget !== undefined && reachB.has(changedTarget));

            if (modelAffectedA) {
              assert.isTrue(evA.affected, `kind=${String(kind)} missed seamA`);
              assert.isAbove(evA.path.length, 0);
            }
            if (modelAffectedB) {
              assert.isTrue(evB.affected, `kind=${String(kind)} missed seamB`);
            }
            if (expectMovedForA) {
              assert.isFalse(
                evA.affected,
                `kind=${String(kind)} over-selected seamA: ${evA.reason} ${evA.message}`
              );
              assert.strictEqual(evA.reason, "moved-or-reformatted");
            }
            if (expectRefusalForA) {
              assert.isTrue(evA.affected);
              assert.isTrue(evA.refusal);
            }
            if (kind === 8) {
              assert.strictEqual(evA.reason, "symbol-deleted");
            }
            if (kind === 7) {
              assert.isFalse(evA.affected);
              assert.isTrue(evB.affected);
            }

            for (const seam of seams) {
              const evOpt = Arr.findFirst(
                res.evaluations,
                (e) => e.seamId === seam.id
              );
              assert.isTrue(Option.isSome(evOpt));
              if (Option.isNone(evOpt)) continue;
              const byFile = simpleFileRuleAffected(input, seam);
              if (byFile && !evOpt.value.affected) {
                assert.strictEqual(
                  evOpt.value.reason,
                  "moved-or-reformatted",
                  `kind=${String(kind)} skipped seam ${seam.id} without place/format proof`
                );
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", encodeUnknownJson(verdict));
    })
);

it.effect(
  "fails closed on missing symbols, unresolved imports, dynamic constructs, build settings, and unsupported languages",
  () =>
    Effect.gen(function* () {
      const cases = [
        "missing-symbol",
        "unresolved-import",
        "dynamic-new-function",
        "dynamic-import-expr",
        "dynamic-proxy",
        "tool-version-change",
        "build-setting-change",
        "unsupported-lang",
        "parse-error",
      ] as const;
      const verdict = yield* exhaustive({
        axes: { kind: cases },
        prop: ({ kind }) =>
          Effect.sync(() => {
            const baseFile: SourceFileSnapshot = {
              path: "app.ts",
              content: failureSourceFor(kind),
              language: kind === "unsupported-lang" ? "other" : "typescript",
            };
            const res = selectChangedSeams({
              seams: [
                {
                  id: "s1",
                  symbols: [
                    {
                      id: "sym1",
                      name: kind === "missing-symbol" ? "nope" : "run",
                      language:
                        kind === "unsupported-lang" ? "other" : "typescript",
                      hintFile: "app.ts",
                    },
                  ],
                },
              ],
              beforeFiles: [baseFile],
              afterFiles: [baseFile],
              beforeGraph: {
                edges:
                  kind === "unresolved-import"
                    ? [
                        {
                          from: "app.ts",
                          specifier: "./missing",
                          resolved: null,
                        },
                      ]
                    : [],
                complete: true,
              },
              afterGraph: {
                edges:
                  kind === "unresolved-import"
                    ? [
                        {
                          from: "app.ts",
                          specifier: "./missing",
                          resolved: null,
                        },
                      ]
                    : [],
                complete: true,
              },
              beforeEnv: {
                buildSettings: { opt: "0" },
                toolVersions: { node: "26.15.0" },
              },
              afterEnv: {
                buildSettings: {
                  opt: kind === "build-setting-change" ? "2" : "0",
                },
                toolVersions: {
                  node: kind === "tool-version-change" ? "26.15.1" : "26.15.0",
                },
              },
            });
            const ev = res.evaluations[0];
            assert.isDefined(ev);
            assert.isTrue(ev.affected, kind);
            if (
              kind !== "tool-version-change" &&
              kind !== "build-setting-change"
            ) {
              assert.isTrue(ev.refusal, kind);
            }
            assert.strictEqual(ev.reason, expectedFailureReason(kind), kind);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", encodeUnknownJson(verdict));
    })
);

it.effect(
  "handles Rust and Lean symbols, moves, macro/meta changes, and cyclic dependencies",
  () =>
    Effect.gen(function* () {
      yield* prepareChangedSeams();
      const rustCases = [
        "reformat-move",
        "macro-change",
        "dynamic-macro",
        "const-change",
      ] as const;
      const rustVerdict = yield* exhaustive({
        axes: { kind: rustCases },
        prop: ({ kind }) =>
          Effect.sync(() => {
            const beforeFiles: ReadonlyArray<SourceFileSnapshot> = [
              {
                path: "macros.rs",
                content:
                  "macro_rules! bump { ($x:expr) => { $x + 1 }; }\npub const BASE: u32 = 3;\n",
                language: "rust",
              },
              {
                path: "lib.rs",
                content:
                  "use crate::macros::{bump, BASE};\npub fn calc(x: u32) -> u32 { bump!(x) + BASE }\n",
                language: "rust",
              },
            ];
            const beforeGraph: ImportGraphSnapshot = {
              edges: [
                {
                  from: "lib.rs",
                  specifier: "crate::macros",
                  resolved: "macros.rs",
                },
              ],
              complete: true,
            };
            const { afterFiles, afterGraph } = rustAfterFixture(
              kind,
              beforeFiles,
              beforeGraph
            );
            const res = selectChangedSeams({
              seams: [
                {
                  id: "rs-seam",
                  symbols: [{ id: "c", name: "calc", language: "rust" }],
                },
              ],
              beforeFiles,
              afterFiles,
              beforeGraph,
              afterGraph,
            });
            const ev = res.evaluations[0];
            assert.isDefined(ev);
            if (kind === "reformat-move") {
              assert.isFalse(ev.affected, ev.message);
              assert.strictEqual(ev.reason, "moved-or-reformatted");
            } else {
              assert.isTrue(ev.affected, kind);
              if (kind === "dynamic-macro") {
                assert.strictEqual(ev.reason, "dynamic-construct");
                assert.isTrue(ev.refusal);
              } else {
                assert.strictEqual(ev.reason, "dependency-changed");
              }
            }
          }),
      });
      assert.strictEqual(
        rustVerdict._tag,
        "Passed",
        encodeUnknownJson(rustVerdict)
      );

      const leanBase: SourceFileSnapshot = {
        path: "Base.lean",
        content: "def k : Nat := 1\n",
        language: "lean",
      };
      const leanMain: SourceFileSnapshot = {
        path: "Main.lean",
        content: "import Base\ntheorem ok : k = 1 := rfl\n",
        language: "lean",
      };
      const leanBefore: ReadonlyArray<SourceFileSnapshot> = [
        leanBase,
        leanMain,
      ];
      const leanMoved = selectChangedSeams({
        seams: [
          { id: "ln", symbols: [{ id: "ok", name: "ok", language: "lean" }] },
        ],
        beforeFiles: leanBefore,
        afterFiles: [
          {
            path: "Base2.lean",
            content: "-- moved\ndef k : Nat :=   1\n",
            language: "lean",
          },
          {
            path: "Main.lean",
            content: "import Base2\ntheorem ok : k = 1 := rfl\n",
            language: "lean",
          },
        ],
        beforeGraph: {
          edges: [
            { from: "Main.lean", specifier: "Base", resolved: "Base.lean" },
          ],
          complete: true,
        },
        afterGraph: {
          edges: [
            { from: "Main.lean", specifier: "Base2", resolved: "Base2.lean" },
          ],
          complete: true,
        },
      });
      const leanMovedEv = leanMoved.evaluations[0];
      assert.isDefined(leanMovedEv);
      assert.isFalse(leanMovedEv.affected);
      assert.strictEqual(leanMovedEv.reason, "moved-or-reformatted");

      const leanChanged = selectChangedSeams({
        seams: [
          { id: "ln", symbols: [{ id: "ok", name: "ok", language: "lean" }] },
        ],
        beforeFiles: leanBefore,
        afterFiles: [
          {
            path: "Base.lean",
            content: "def k : Nat := 2\n",
            language: "lean",
          },
          leanMain,
        ],
        beforeGraph: {
          edges: [
            { from: "Main.lean", specifier: "Base", resolved: "Base.lean" },
          ],
          complete: true,
        },
        afterGraph: {
          edges: [
            { from: "Main.lean", specifier: "Base", resolved: "Base.lean" },
          ],
          complete: true,
        },
      });
      const leanChangedEv = leanChanged.evaluations[0];
      assert.isDefined(leanChangedEv);
      assert.isTrue(leanChangedEv.affected);
      assert.strictEqual(leanChangedEv.reason, "dependency-changed");

      const leanMeta = selectChangedSeams({
        seams: [
          { id: "ln", symbols: [{ id: "ok", name: "ok", language: "lean" }] },
        ],
        beforeFiles: leanBefore,
        afterFiles: [
          leanBase,
          {
            path: "Main.lean",
            content:
              'import Base\nmacro "m" : term => `(1)\ntheorem ok : k = 1 := rfl\n',
            language: "lean",
          },
        ],
        beforeGraph: {
          edges: [
            { from: "Main.lean", specifier: "Base", resolved: "Base.lean" },
          ],
          complete: true,
        },
        afterGraph: {
          edges: [
            { from: "Main.lean", specifier: "Base", resolved: "Base.lean" },
          ],
          complete: true,
        },
      });
      const leanMetaEv = leanMeta.evaluations[0];
      assert.isDefined(leanMetaEv);
      assert.isTrue(leanMetaEv.affected);
      assert.strictEqual(leanMetaEv.reason, "dynamic-construct");

      const cycleA: SourceFileSnapshot = {
        path: "a.ts",
        content:
          'import { b } from "./b";\nexport function a(n: number): number { return n <= 0 ? 0 : b(n - 1); }\n',
        language: "typescript",
      };
      const cycleB: SourceFileSnapshot = {
        path: "b.ts",
        content:
          'import { a } from "./a";\nexport function b(n: number): number { return n <= 0 ? 1 : a(n - 1); }\n',
        language: "typescript",
      };
      const cycleGraph: ImportGraphSnapshot = {
        edges: [
          { from: "a.ts", specifier: "./b", resolved: "b.ts" },
          { from: "b.ts", specifier: "./a", resolved: "a.ts" },
        ],
        complete: true,
      };
      const cycleSame = selectChangedSeams({
        seams: [
          {
            id: "cyc",
            symbols: [{ id: "a", name: "a", language: "typescript" }],
          },
        ],
        beforeFiles: [cycleA, cycleB],
        afterFiles: [
          cycleA,
          {
            path: "b.ts",
            content:
              '// reformatted\nimport { a } from "./a";\nexport function b(n: number): number {\n  return n <= 0 ? 1 : a(n - 1);\n}\n',
            language: "typescript",
          },
        ],
        beforeGraph: cycleGraph,
        afterGraph: cycleGraph,
      });
      const cycleSameEv = cycleSame.evaluations[0];
      assert.isDefined(cycleSameEv);
      assert.isFalse(cycleSameEv.affected);

      const cycleDiff = selectChangedSeams({
        seams: [
          {
            id: "cyc",
            symbols: [{ id: "a", name: "a", language: "typescript" }],
          },
        ],
        beforeFiles: [cycleA, cycleB],
        afterFiles: [
          cycleA,
          {
            path: "b.ts",
            content:
              'import { a } from "./a";\nexport function b(n: number): number { return n <= 0 ? 9 : a(n - 1); }\n',
            language: "typescript",
          },
        ],
        beforeGraph: cycleGraph,
        afterGraph: cycleGraph,
      });
      const cycleDiffEv = cycleDiff.evaluations[0];
      assert.isDefined(cycleDiffEv);
      assert.isTrue(cycleDiffEv.affected);
      assert.deepStrictEqual(cycleDiffEv.path, ["cyc", "a", "b"]);
    })
);

it.effect(
  "reads confined source files from disk and rejects traversal or symlink escapes",
  () =>
    Effect.sync(() => {
      const root = mkdtempSync(path.join(os.tmpdir(), "proofseam-cs-"));
      const outside = mkdtempSync(path.join(os.tmpdir(), "proofseam-cs-out-"));
      try {
        const fileA = path.join(root, "a.ts");
        const outsideFile = path.join(outside, "ext.ts");
        const linkPath = path.join(root, "link.ts");
        writeFileSync(fileA, new TextEncoder().encode("export const v = 1;\n"));
        writeFileSync(
          outsideFile,
          new TextEncoder().encode("export const v = 2;\n")
        );
        symlinkSync(outsideFile, linkPath);

        const okRes = readChangedSeamsFromDisk({
          root,
          beforePaths: ["a.ts"],
          afterPaths: ["a.ts"],
          seams: [{ id: "s", symbols: [{ id: "v", name: "v" }] }],
          beforeGraph: { edges: [], complete: true },
          afterGraph: { edges: [], complete: true },
        });
        assert.isTrue(Result.isSuccess(okRes));
        if (Result.isSuccess(okRes)) {
          const ev = okRes.success.evaluations[0];
          assert.isDefined(ev);
          assert.isFalse(ev.affected);
        }

        const escapeRel = path.relative(root, outsideFile);
        const escapeRes = readChangedSeamsFromDisk({
          root,
          beforePaths: [escapeRel],
          afterPaths: ["a.ts"],
          seams: [{ id: "s", symbols: [{ id: "v", name: "v" }] }],
          beforeGraph: { edges: [], complete: true },
          afterGraph: { edges: [], complete: true },
        });
        assert.isTrue(Result.isFailure(escapeRes));
        if (Result.isFailure(escapeRes)) {
          assert.isTrue(
            Str.includes("escapes repository root")(escapeRes.failure),
            escapeRes.failure
          );
        }

        const symlinkRes = readChangedSeamsFromDisk({
          root,
          beforePaths: ["link.ts"],
          afterPaths: ["a.ts"],
          seams: [{ id: "s", symbols: [{ id: "v", name: "v" }] }],
          beforeGraph: { edges: [], complete: true },
          afterGraph: { edges: [], complete: true },
        });
        assert.isTrue(Result.isFailure(symlinkRes));
      } finally {
        rmSync(root, { recursive: true, force: true });
        rmSync(outside, { recursive: true, force: true });
      }
    })
);
