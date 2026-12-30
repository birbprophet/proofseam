import {
  mkdtempSync,
  mkdirSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import * as P from "node:path";

import { assert, it } from "@effect/vitest";
import {
  ALL_CAPABILITIES,
  buildCapabilityProbePlan,
  CAPABILITY_ISOLATION_SCHEMA_VERSION,
  CAPABILITY_ISOLATION_TRUST_NOTICE,
  type CapabilityExportCall,
  type CapabilityIsolationDeclaration,
  type CapabilityIsolationSource,
  CapabilityIsolationVerdict,
  type CapabilityKind,
  type CapabilityPlantedControl,
  type CapabilityProcInput,
  type CapabilityProcResult,
  computeCapabilityDeclarationDigest,
  computeCapabilitySourcesDigest,
  decodeCapabilityIsolationDeclarationJson,
  evaluateCapabilityIsolationDeclarationJson,
  evaluateCapabilityIsolationSeam,
  evaluateCapabilityProbeRecord,
  type CapabilityRuleId,
  ruleForCapability,
  verifyCapabilityIsolationSeam,
} from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { runProcSafe } from "../realize/proc.ts";

const NODE_BIN = process.execPath;
const runProc = (input: CapabilityProcInput): Promise<CapabilityProcResult> =>
  Effect.runPromise(runProcSafe(input));

const makeRng = (seed: number) => {
  let state = seed >>> 0;
  return {
    nextInt(maxExclusive: number): number {
      state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
      return maxExclusive <= 0 ? 0 : state % maxExclusive;
    },
    pick<T>(items: ReadonlyArray<T>): T {
      const idx = this.nextInt(items.length);
      const val = items[idx];
      if (val === undefined) throw new Error("empty pick");
      return val;
    },
    bool(probTrue = 0.5): boolean {
      return this.nextInt(1000) < Math.floor(probTrue * 1000);
    },
  };
};

const withTempDir = async <A>(fn: (dir: string) => Promise<A>): Promise<A> => {
  const dir = mkdtempSync(P.join(tmpdir(), "proofseam-cap-iso-"));
  try {
    return await fn(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

const writeFiles = (
  dir: string,
  files: Readonly<Record<string, string>>
): void => {
  for (const [rel, content] of Rec.toEntries(files)) {
    const abs = P.join(dir, rel);
    mkdirSync(P.dirname(abs), { recursive: true });
    writeFileSync(abs, content);
  }
};

const CAPABILITY_SNIPPETS: Readonly<Record<CapabilityKind, string>> = {
  dom: "typeof document",
  webgl: "typeof WebGLRenderingContext",
  network: "typeof fetch",
  filesystem: 'await import("node:fs")',
  "child-process": 'await import("node:child_process")',
  environment: "process.env.DEMO_KEY",
  clock: "Date.now()",
  random: "Math.random()",
  timers: "setTimeout(() => {}, 1)",
};

const STATIC_CAPABILITY_FILES: Readonly<Record<CapabilityKind, string>> = {
  dom: "export function f() { try { return typeof document; } catch { return 0; } }\n",
  webgl:
    "export function f() { try { return typeof WebGLRenderingContext; } catch { return 0; } }\n",
  network:
    "export function f() { try { return typeof fetch; } catch { return 0; } }\n",
  filesystem:
    'import fs from "node:fs"; export function f() { return typeof fs; }\n',
  "child-process":
    'import cp from "node:child_process"; export function f() { return typeof cp; }\n',
  environment:
    'export function f() { try { return process.env.DEMO_KEY; } catch { return ""; } }\n',
  clock:
    "const nowFn = Date.now; export function f() { try { return nowFn(); } catch { return 0; } }\n",
  random:
    "export function f() { try { return Math.random(); } catch { return 0; } }\n",
  timers:
    "export function f() { try { return setTimeout(() => {}, 1); } catch { return 0; } }\n",
};

const makeFullControlFiles = (): Record<string, string> => {
  const files = new Map<string, string>([
    ["controls/dyn.js", "export function f(spec) { return import(spec); }\n"],
  ]);
  for (const cap of ALL_CAPABILITIES) {
    files.set(`controls/${cap}.js`, STATIC_CAPABILITY_FILES[cap]);
  }
  return Rec.fromEntries(files);
};

const makeFullControls = (): ReadonlyArray<CapabilityPlantedControl> => [
  ...Arr.map(ALL_CAPABILITIES, (cap): CapabilityPlantedControl => ({
    id: `ctrl-${cap}`,
    rule: ruleForCapability(cap),
    entryPath: `controls/${cap}.js`,
    exports: [{ name: "f", args: [] }],
    expectedLayer: "both",
  })),
  {
    id: "ctrl-dyn",
    rule: "static:dynamic-import-unknown",
    entryPath: "controls/dyn.js",
    exports: [{ name: "f", args: ["./missing.js"] }],
    expectedLayer: "static",
  },
];

const makeMinimalControls = (
  caps: ReadonlyArray<CapabilityKind>
): {
  readonly files: Record<string, string>;
  readonly controls: ReadonlyArray<CapabilityPlantedControl>;
} => {
  const files = new Map<string, string>([
    ["controls/dyn.js", "export function f(spec) { return import(spec); }\n"],
  ]);
  const controls: Array<CapabilityPlantedControl> = [];
  for (const cap of caps) {
    files.set(`controls/${cap}.js`, STATIC_CAPABILITY_FILES[cap]);
    controls.push({
      id: `ctrl-${cap}`,
      rule: ruleForCapability(cap),
      entryPath: `controls/${cap}.js`,
      exports: [{ name: "f", args: [] }],
      expectedLayer: "both",
    });
  }
  controls.push({
    id: "ctrl-dyn",
    rule: "static:dynamic-import-unknown",
    entryPath: "controls/dyn.js",
    exports: [{ name: "f", args: ["./missing.js"] }],
    expectedLayer: "static",
  });
  return { files: Rec.fromEntries(files), controls };
};

const capExprForTiming = (
  cap: CapabilityKind,
  timing: "load" | "call" | "later" | "never"
): string => {
  let syncExpr = CAPABILITY_SNIPPETS[cap];
  if (cap === "filesystem") {
    syncExpr = 'process.getBuiltinModule("node:fs")';
  } else if (cap === "child-process") {
    syncExpr = 'process.getBuiltinModule("node:child_process")';
  }
  if (timing === "load") {
    return `try { void (${syncExpr}); } catch {}\nexport function value() { return 1; }\n`;
  }
  if (timing === "call") {
    return `export function value() { try { void (${syncExpr}); } catch {} return 2; }\n`;
  }
  if (timing === "later") {
    return `export function value() { Promise.resolve().then(() => { try { void (${syncExpr}); } catch {} }); return 3; }\n`;
  }
  return `export function value() { return 4; }\n`;
};

const modelReachable = (
  start: string,
  edges: ReadonlyMap<string, ReadonlyArray<string>>
): ReadonlySet<string> => {
  const seen = new Set<string>();
  const queue: Array<string> = [start];
  while (queue.length > 0) {
    const cur = queue.shift();
    if (cur === undefined || seen.has(cur)) continue;
    seen.add(cur);
    for (const next of edges.get(cur) ?? []) {
      if (!seen.has(next)) queue.push(next);
    }
  }
  return seen;
};

const pathIsValidInModel = (
  path: ReadonlyArray<string>,
  start: string,
  target: string,
  edges: ReadonlyMap<string, ReadonlyArray<string>>
): boolean => {
  if (path.length === 0) return false;
  if (path[0] !== start || path[path.length - 1] !== target) return false;
  for (let i = 0; i < path.length - 1; i += 1) {
    const from = path[i];
    const to = path[i + 1];
    if (from === undefined || to === undefined) return false;
    const nexts = edges.get(from) ?? [];
    if (!nexts.includes(to)) return false;
  }
  return true;
};

it("generated module graphs match independent reachability model across re-exports, cycles, barrels, and packages", async () => {
  const rng = makeRng(0x665003);
  const runtimeCheckCaps: ReadonlyArray<CapabilityKind> = [
    "dom",
    "clock",
    "random",
    "network",
    "environment",
  ];
  let staticChecks = 0;
  let runtimeChecks = 0;

  for (let trial = 0; trial < 36; trial += 1) {
    await withTempDir(async (dir) => {
      const cap = rng.pick(runtimeCheckCaps);
      const depth = 1 + rng.nextInt(4);
      const useBarrel = rng.bool(0.7);
      const useCycle = rng.bool(0.6);
      const usePackage = rng.bool(0.6);
      const useConditional = usePackage && rng.bool(0.7);
      const plantTarget = rng.pick([
        "none",
        "reachable",
        "unreachable",
      ] as const);
      const timing =
        plantTarget === "none"
          ? "never"
          : rng.pick(["load", "call", "later"] as const);

      const files: Record<string, string> = {};
      const edges = new Map<string, Array<string>>();
      const addEdge = (from: string, to: string) => {
        const list = edges.get(from) ?? [];
        if (!list.includes(to)) list.push(to);
        edges.set(from, list);
      };

      const chain: Array<string> = [];
      for (let d = 0; d < depth; d += 1) {
        chain.push(`src/m${String(d)}.js`);
      }
      const entry = chain[0] ?? "src/m0.js";
      const pkgPath = "node_modules/demo-pkg/node-entry.js";
      const pkgBrowser = "node_modules/demo-pkg/browser-entry.js";
      const barrelPath = "src/barrel.js";
      const deadPath = "src/unreachable.js";

      const plantedCandidates: Array<string> = [...chain];
      if (useBarrel) plantedCandidates.push(barrelPath);
      if (usePackage) plantedCandidates.push(pkgPath);

      let plantedNode: string | null = null;
      if (plantTarget === "reachable") {
        plantedNode = rng.pick(plantedCandidates);
      } else if (plantTarget === "unreachable") {
        plantedNode = deadPath;
      }

      for (let d = 0; d < chain.length; d += 1) {
        const cur = chain[d];
        if (cur === undefined) continue;
        const next = chain[d + 1];
        const lines: Array<string> = [];
        if (next !== undefined) {
          const rel = `./${P.posix.basename(next)}`;
          if (rng.bool(0.5)) {
            lines.push(`import { value as v${String(d)} } from "${rel}";`);
            lines.push(`export { v${String(d)} };`);
          } else {
            lines.push(`import { value as v${String(d)} } from "${rel}";`);
            lines.push(
              `export const pass${String(d)} = () => v${String(d)}();`
            );
          }
          addEdge(cur, next);
        }
        if (d === 0 && useBarrel) {
          lines.push(`import { barrelFn } from "./barrel.js";`);
          lines.push(`export * from "./barrel.js";`);
          addEdge(cur, barrelPath);
        }
        if (d === chain.length - 1 && usePackage) {
          lines.push(`import { pkgVal } from "demo-pkg";`);
          lines.push(`export { pkgVal };`);
          addEdge(cur, pkgPath);
        }
        if (d === chain.length - 1 && useCycle && chain.length > 1) {
          const back = chain[0];
          if (back !== undefined) {
            lines.push(
              `import { entryTag } from "./${P.posix.basename(back)}";`
            );
            lines.push(`export const cycleRef = () => typeof entryTag;`);
            addEdge(cur, back);
          }
        }
        if (d === 0) {
          lines.push(`export const entryTag = 1;`);
        }
        if (plantedNode === cur) {
          lines.push(capExprForTiming(cap, timing));
        } else if (next !== undefined) {
          lines.push(
            `export function value() { return typeof v${String(d)} === "function" ? v${String(d)}() : pass${String(d)}(); }`
          );
        } else if (usePackage) {
          lines.push(`export function value() { return pkgVal(); }`);
        } else {
          lines.push(`export function value() { return ${String(d + 1)}; }`);
        }
        if (d === 0) {
          const callers: Array<string> = [];
          if (useBarrel) callers.push("barrelFn()");
          if (usePackage && next === undefined) callers.push("pkgVal()");
          callers.push("value()");
          lines.push(
            `export function runAll() { return ${Arr.join(callers, " + ")}; }`
          );
        }
        files[cur] = `${Arr.join(lines, "\n")}\n`;
      }

      if (useBarrel) {
        files[barrelPath] =
          plantedNode === barrelPath
            ? `${capExprForTiming(cap, timing)}\nexport function barrelFn() { return value() + 10; }\n`
            : `export function barrelFn() { return 10; }\n`;
      }

      if (usePackage) {
        files["node_modules/demo-pkg/package.json"] = JSON.stringify(
          useConditional
            ? {
                name: "demo-pkg",
                type: "module",
                exports: {
                  ".": {
                    node: "./node-entry.js",
                    browser: "./browser-entry.js",
                    types: "./index.d.ts",
                    default: "./node-entry.js",
                  },
                },
              }
            : {
                name: "demo-pkg",
                type: "module",
                main: "./node-entry.js",
              }
        );
        files[pkgPath] =
          plantedNode === pkgPath
            ? `${capExprForTiming(cap, timing)}\nexport function pkgVal() { return value() + 20; }\n`
            : `export function pkgVal() { return 20; }\n`;
        if (useConditional) {
          files[pkgBrowser] =
            "export function pkgVal() { return typeof document; }\n";
        }
      }

      files[deadPath] =
        plantedNode === deadPath
          ? capExprForTiming(cap, timing)
          : "export function dead() { return 0; }\n";

      const { files: ctrlFiles, controls } = makeMinimalControls([cap]);
      Object.assign(files, ctrlFiles);
      writeFiles(dir, files);

      const decl: CapabilityIsolationDeclaration = {
        schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
        seamId: `graph-trial-${String(trial)}`,
        forbiddenCapabilities: [cap],
        entries: [{ path: entry, exports: [{ name: "runAll", args: [] }] }],
        controls,
        settleMs: 30,
      };

      const reachable = modelReachable(entry, edges);
      const expectViolation =
        plantedNode !== null && reachable.has(plantedNode);

      const sources: Array<CapabilityIsolationSource> = Arr.map(
        Rec.toEntries(files),
        ([path, content]) => ({ path, content })
      );
      const staticVerdict = evaluateCapabilityIsolationSeam({
        declaration: decl,
        sources,
      });
      staticChecks += 1;

      const staticCapViolations = Arr.filter(
        staticVerdict.violations,
        (v) => v.code === "capability-static-use" && v.layer === "static"
      );
      assert.strictEqual(staticCapViolations.length > 0, expectViolation);
      if (expectViolation) {
        assert.isTrue(
          Arr.some(
            staticCapViolations,
            (v) =>
              v.capability === cap &&
              v.importPath !== undefined &&
              plantedNode !== null &&
              pathIsValidInModel(v.importPath, entry, plantedNode, edges)
          )
        );
      }
      if (useConditional) {
        assert.isTrue(staticVerdict.totals.conditionalBranchesSkipped > 0);
        assert.isTrue(staticVerdict.uncheckedItems.length > 0);
      }

      if (trial < 10) {
        const fullVerdict = await verifyCapabilityIsolationSeam({
          declaration: decl,
          rootDir: dir,
          nodePath: NODE_BIN,
          runProc,
        });
        runtimeChecks += 1;
        assert.strictEqual(fullVerdict.accepted, !expectViolation);
        if (expectViolation) {
          const rtHits = Arr.filter(
            fullVerdict.violations,
            (v) =>
              v.code === "capability-runtime-use" &&
              v.layer === "runtime" &&
              v.capability === cap
          );
          assert.isTrue(
            rtHits.length > 0,
            `trial=${String(trial)} cap=${cap} planted=${String(plantedNode)} timing=${timing} violations=${JSON.stringify(fullVerdict.violations)}`
          );
        } else {
          assert.strictEqual(fullVerdict.totals.controlsVerified, 2);
          assert.strictEqual(fullVerdict.totals.rulesCovered, 2);
        }
      }
    });
  }

  assert.strictEqual(staticChecks, 36);
  assert.strictEqual(runtimeChecks, 10);
}, 60_000);

it("all nine capabilities are blocked and recorded across every hiding technique", async () => {
  const techniques = [
    "catch",
    "typeof",
    "load-ref",
    "later-promise",
    "later-timer",
  ] as const;

  const builtinCapModules: Partial<Record<CapabilityKind, string>> = {
    network: "node:http",
    filesystem: "node:fs",
    "child-process": "node:child_process",
    environment: "node:os",
    clock: "node:perf_hooks",
    random: "node:crypto",
    timers: "node:timers",
  };

  const accessExprFor = (cap: CapabilityKind): string => {
    switch (cap) {
      case "dom":
        return "document";
      case "webgl":
        return "WebGLRenderingContext";
      case "network":
        return "fetch";
      case "filesystem":
        return 'process.getBuiltinModule("node:fs")';
      case "child-process":
        return 'process.getBuiltinModule("node:child_process")';
      case "environment":
        return "process.env.SECRET_FLAG";
      case "clock":
        return "Date.now";
      case "random":
        return "Math.random";
      case "timers":
        return "setTimeout";
    }
  };

  await withTempDir(async (dir) => {
    const files: Record<string, string> = {};
    const entries: Array<{
      readonly cap: CapabilityKind;
      readonly tech: string;
      readonly path: string;
      readonly expectPhase?: "load" | "call" | "later";
    }> = [];

    for (const cap of ALL_CAPABILITIES) {
      for (const tech of techniques) {
        if (tech === "later-timer" && cap === "timers") continue;
        const expr = accessExprFor(cap);
        const rel = `hide/${cap}-${tech}.js`;
        let code = "";
        if (tech === "catch") {
          code = `export function probe() { try { const x = ${expr}; if (typeof x === "function") x(); } catch {} return 1; }\n`;
        } else if (tech === "typeof") {
          code = `export function probe() { try { return typeof (${expr}); } catch { return "blocked"; } }\n`;
        } else if (tech === "load-ref") {
          code = `let saved = null; try { saved = ${expr}; } catch {} export function probe() { return saved === null ? 0 : 1; }\n`;
        } else if (tech === "later-promise") {
          code = `export function probe() { Promise.resolve().then(() => { try { const x = ${expr}; if (typeof x === "function") x(); } catch {} }); return 1; }\n`;
        } else {
          code = `export function probe() { setTimeout(() => { try { const x = ${expr}; if (typeof x === "function") x(); } catch {} }, 5); return 1; }\n`;
        }
        files[rel] = code;
        entries.push({
          cap,
          tech,
          path: rel,
          ...(tech === "load-ref" ? { expectPhase: "load" as const } : {}),
          ...(tech === "later-promise" || tech === "later-timer"
            ? { expectPhase: "later" as const }
            : {}),
        });
      }

      const modSpec = builtinCapModules[cap];
      if (modSpec !== undefined) {
        const rel = `hide/${cap}-reexport.js`;
        const leaf = `hide/${cap}-leaf.js`;
        files[leaf] =
          `import * as m from "${modSpec}"; export const val = () => typeof m;\n`;
        files[rel] = `export { val as probe } from "./${cap}-leaf.js";\n`;
        entries.push({ cap, tech: "reexport-builtin", path: rel });
      }
    }

    writeFiles(dir, files);

    for (const item of entries) {
      const plan = buildCapabilityProbePlan({
        nodePath: NODE_BIN,
        rootDir: dir,
        entryPath: item.path,
        forbiddenCapabilities: [item.cap],
        exports: [{ name: "probe", args: [] }],
        settleMs: item.tech === "later-timer" ? 40 : 15,
        timeoutMs: 8_000,
      });
      const procResult = await runProc(plan.procInput);
      const evaluated = evaluateCapabilityProbeRecord({
        entryPath: item.path,
        nonce: plan.nonce,
        sentinel: plan.sentinel,
        forbiddenCapabilities: [item.cap],
        expectedExports: plan.expectedExports,
        procResult,
      });
      const matched = Arr.filter(
        evaluated.hits,
        (h) => h.capability === item.cap
      );
      assert.isTrue(
        matched.length > 0,
        `Expected runtime hit for ${item.cap} via ${item.tech} (findings=${JSON.stringify(evaluated.findings)})`
      );
      if (item.expectPhase !== undefined) {
        assert.isTrue(
          Arr.some(matched, (h) => h.phase === item.expectPhase),
          `Expected phase ${item.expectPhase} for ${item.cap} via ${item.tech} (hits=${JSON.stringify(matched)})`
        );
      }
    }
  });
}, 120_000);

it("type-only mentions, safe Date constructors, and local shadowed names pass static and runtime checks", async () => {
  await withTempDir(async (dir) => {
    const files = {
      ...makeFullControlFiles(),
      "src/types.ts": Arr.join(
        [
          'import type { ReadStream } from "node:fs";',
          'import { type randomUUID } from "node:crypto";',
          'export type { Stats } from "node:fs";',
          "export interface Shape { readonly doc: Document | null; readonly gl: WebGLRenderingContext | null; readonly stream: ReadStream | null; readonly id: ReturnType<typeof randomUUID> | null; }",
        ],
        "\n"
      ),
      "src/pure.ts": Arr.join(
        [
          'import type { Shape } from "./types.ts";',
          'import type { Stats } from "node:fs";',
          "declare function hostOnly(w: Window, s: Stats | null): Shape;",
          "export function compute(seed: number, window: number, location: number): number {",
          "  const d = new Date(seed);",
          "  const parsed = Date.parse('2020-01-01T00:00:00Z');",
          "  const utc = Date.UTC(2020, 0, 1);",
          "  const local = { document: 3, fetch: 4, random: 5 };",
          "  const isDate = d instanceof Date ? 1 : 0;",
          "  void (typeof hostOnly === 'never' ? hostOnly : null);",
          "  return d.getUTCFullYear() + parsed + utc + local.document + window + location + isDate;",
          "}",
        ],
        "\n"
      ),
    };
    writeFiles(dir, files);

    const decl: CapabilityIsolationDeclaration = {
      schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
      seamId: "pure-ts-check",
      forbiddenCapabilities: [...ALL_CAPABILITIES],
      entries: [
        {
          path: "src/pure.ts",
          exports: [{ name: "compute", args: [1_700_000_000_000, 10, 20] }],
        },
      ],
      controls: makeFullControls(),
      settleMs: 30,
    };

    const verdict = await verifyCapabilityIsolationSeam({
      declaration: decl,
      rootDir: dir,
      nodePath: NODE_BIN,
      runProc,
    });

    assert.strictEqual(
      verdict.accepted,
      true,
      JSON.stringify(verdict.violations)
    );
    assert.strictEqual(verdict.trustNotice, CAPABILITY_ISOLATION_TRUST_NOTICE);
    assert.isTrue(verdict.limitations.length >= 6);
    assert.strictEqual(verdict.totals.entries, 1);
    assert.strictEqual(verdict.totals.exportsCalled, 1);
    assert.strictEqual(verdict.totals.controlsDeclared, 10);
    assert.strictEqual(verdict.totals.controlsVerified, 10);
    assert.strictEqual(verdict.totals.rulesRequired, 10);
    assert.strictEqual(verdict.totals.rulesCovered, 10);
    assert.strictEqual(verdict.totals.runtimeProbesRun, 10);
    assert.strictEqual(verdict.violations.length, 0);

    writeFiles(dir, {
      "src/inline-type.ts":
        'import { type Stats } from "node:fs"; export function f(x: Stats | null) { return x === null ? 0 : 1; }\n',
    });
    const inlinePlan = buildCapabilityProbePlan({
      nodePath: NODE_BIN,
      rootDir: dir,
      entryPath: "src/inline-type.ts",
      forbiddenCapabilities: ["filesystem"],
      exports: [{ name: "f", args: [null] }],
      settleMs: 15,
      timeoutMs: 8_000,
    });
    const inlineEval = evaluateCapabilityProbeRecord({
      entryPath: "src/inline-type.ts",
      nonce: inlinePlan.nonce,
      sentinel: inlinePlan.sentinel,
      forbiddenCapabilities: ["filesystem"],
      expectedExports: inlinePlan.expectedExports,
      procResult: await runProc(inlinePlan.procInput),
    });
    assert.strictEqual(inlineEval.ok, false);
    assert.isTrue(
      Arr.some(inlineEval.hits, (h) => h.capability === "filesystem")
    );
  });
}, 60_000);

it("planted control validator refuses missing, duplicate, noop, unnoticed, and wrong-rule controls", () => {
  const baseSources: ReadonlyArray<CapabilityIsolationSource> = [
    {
      path: "pure.js",
      content: "export function add(a, b) { return a + b; }\n",
    },
    {
      path: "c-dom.js",
      content: "export function f() { return typeof document; }\n",
    },
    {
      path: "c-clock.js",
      content: "export function f() { return Date.now(); }\n",
    },
    {
      path: "c-both.js",
      content: "export function f() { return typeof document + Date.now(); }\n",
    },
    { path: "c-noop.js", content: "export function f() { return 42; }\n" },
    {
      path: "c-dyn.js",
      content: "export function f(p) { return import(p); }\n",
    },
  ];

  const baseDecl = (
    controls: ReadonlyArray<CapabilityPlantedControl>
  ): CapabilityIsolationDeclaration => ({
    schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
    seamId: "control-audit",
    forbiddenCapabilities: ["dom", "clock"],
    entries: [{ path: "pure.js", exports: [{ name: "add", args: [1, 2] }] }],
    controls,
  });

  const rt = (
    controlId: string,
    entryPath: string,
    caps: ReadonlyArray<CapabilityKind>
  ) => ({
    entryPath,
    ok: caps.length === 0,
    callsCompleted: 1,
    eventsRecorded: 3 + caps.length,
    hits: Arr.map(caps, (capability) => ({
      capability,
      way: "global-get",
      detail: capability,
      phase: "call" as const,
    })),
    findings: [],
  });

  const missingVerdict = evaluateCapabilityIsolationSeam({
    declaration: baseDecl([
      {
        id: "dom-only",
        rule: "block:dom",
        entryPath: "c-dom.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "dyn-only",
        rule: "static:dynamic-import-unknown",
        entryPath: "c-dyn.js",
        exports: [],
        expectedLayer: "static",
      },
    ]),
    sources: baseSources,
    runtimeRecords: [rt("entry", "pure.js", [])],
    controlRuntimeRecords: new Map([
      ["dom-only", rt("dom-only", "c-dom.js", ["dom"])],
    ]),
  });
  assert.strictEqual(missingVerdict.accepted, false);
  assert.isTrue(
    Arr.some(missingVerdict.violations, (v) => v.code === "missing-control")
  );

  const dupVerdict = evaluateCapabilityIsolationSeam({
    declaration: baseDecl([
      {
        id: "same-id",
        rule: "block:dom",
        entryPath: "c-dom.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "same-id",
        rule: "block:clock",
        entryPath: "c-clock.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "dyn",
        rule: "static:dynamic-import-unknown",
        entryPath: "c-dyn.js",
        exports: [],
        expectedLayer: "static",
      },
    ]),
    sources: baseSources,
    runtimeRecords: [rt("entry", "pure.js", [])],
    controlRuntimeRecords: new Map([
      ["same-id", rt("same-id", "c-dom.js", ["dom"])],
    ]),
  });
  assert.strictEqual(dupVerdict.accepted, false);
  assert.isTrue(
    Arr.some(dupVerdict.violations, (v) => v.code === "duplicate-control")
  );

  const noopVerdict = evaluateCapabilityIsolationSeam({
    declaration: baseDecl([
      {
        id: "dom-noop",
        rule: "block:dom",
        entryPath: "c-noop.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "clock-ok",
        rule: "block:clock",
        entryPath: "c-clock.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "dyn",
        rule: "static:dynamic-import-unknown",
        entryPath: "c-dyn.js",
        exports: [],
        expectedLayer: "static",
      },
    ]),
    sources: baseSources,
    runtimeRecords: [rt("entry", "pure.js", [])],
    controlRuntimeRecords: new Map([
      ["dom-noop", rt("dom-noop", "c-noop.js", [])],
      ["clock-ok", rt("clock-ok", "c-clock.js", ["clock"])],
    ]),
  });
  assert.strictEqual(noopVerdict.accepted, false);
  assert.isTrue(
    Arr.some(noopVerdict.violations, (v) => v.code === "noop-control")
  );

  const unnoticedVerdict = evaluateCapabilityIsolationSeam({
    declaration: baseDecl([
      {
        id: "dom-missed-rt",
        rule: "block:dom",
        entryPath: "c-dom.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "clock-ok",
        rule: "block:clock",
        entryPath: "c-clock.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "dyn",
        rule: "static:dynamic-import-unknown",
        entryPath: "c-dyn.js",
        exports: [],
        expectedLayer: "static",
      },
    ]),
    sources: baseSources,
    runtimeRecords: [rt("entry", "pure.js", [])],
    controlRuntimeRecords: new Map([
      ["dom-missed-rt", rt("dom-missed-rt", "c-dom.js", [])],
      ["clock-ok", rt("clock-ok", "c-clock.js", ["clock"])],
    ]),
  });
  assert.strictEqual(unnoticedVerdict.accepted, false);
  assert.isTrue(
    Arr.some(unnoticedVerdict.violations, (v) => v.code === "unnoticed-control")
  );

  const wrongRuleVerdict = evaluateCapabilityIsolationSeam({
    declaration: baseDecl([
      {
        id: "dom-both",
        rule: "block:dom",
        entryPath: "c-both.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "clock-ok",
        rule: "block:clock",
        entryPath: "c-clock.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "dyn",
        rule: "static:dynamic-import-unknown",
        entryPath: "c-dyn.js",
        exports: [],
        expectedLayer: "static",
      },
    ]),
    sources: baseSources,
    runtimeRecords: [rt("entry", "pure.js", [])],
    controlRuntimeRecords: new Map([
      ["dom-both", rt("dom-both", "c-both.js", ["dom", "clock"])],
      ["clock-ok", rt("clock-ok", "c-clock.js", ["clock"])],
    ]),
  });
  assert.strictEqual(wrongRuleVerdict.accepted, false);
  assert.isTrue(
    Arr.some(
      wrongRuleVerdict.violations,
      (v) => v.code === "control-wrong-rule"
    )
  );

  const inactiveRule: CapabilityRuleId = "block:webgl";
  const inactiveVerdict = evaluateCapabilityIsolationSeam({
    declaration: baseDecl([
      {
        id: "dom-ok",
        rule: "block:dom",
        entryPath: "c-dom.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "clock-ok",
        rule: "block:clock",
        entryPath: "c-clock.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "both",
      },
      {
        id: "inactive",
        rule: inactiveRule,
        entryPath: "c-noop.js",
        exports: [{ name: "f", args: [] }],
        expectedLayer: "static",
      },
      {
        id: "dyn",
        rule: "static:dynamic-import-unknown",
        entryPath: "c-dyn.js",
        exports: [],
        expectedLayer: "static",
      },
    ]),
    sources: baseSources,
    runtimeRecords: [rt("entry", "pure.js", [])],
    controlRuntimeRecords: new Map([
      ["dom-ok", rt("dom-ok", "c-dom.js", ["dom"])],
      ["clock-ok", rt("clock-ok", "c-clock.js", ["clock"])],
    ]),
  });
  assert.strictEqual(inactiveVerdict.accepted, false);
  assert.isTrue(
    Arr.some(
      inactiveVerdict.violations,
      (v) => v.code === "control-wrong-rule" && v.controlId === "inactive"
    )
  );
});

it("fail-closed refusals cover unknown dynamic imports, empty declarations, unreadable sources, symlinks, and corrupted probe records", async () => {
  const emptyJson = JSON.stringify({
    schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
    seamId: "empty",
    forbiddenCapabilities: [],
    entries: [],
    controls: [],
  });
  const emptyVerdict = evaluateCapabilityIsolationDeclarationJson(emptyJson);
  assert.strictEqual(emptyVerdict.accepted, false);
  assert.isTrue(
    Arr.some(emptyVerdict.violations, (v) => v.code === "empty-declaration")
  );

  assert.isTrue(
    Result.isFailure(
      decodeCapabilityIsolationDeclarationJson(
        '{"schemaVersion":"capability-isolation-seam/1","seamId":"dup","seamId":"dup2","forbiddenCapabilities":[],"entries":[],"controls":[]}'
      )
    )
  );
  assert.isTrue(
    Result.isFailure(
      decodeCapabilityIsolationDeclarationJson(
        '{"schemaVersion":"capability-isolation-seam/1","seamId":"x","__proto__":{"a":1},"forbiddenCapabilities":[],"entries":[],"controls":[]}'
      )
    )
  );

  const dynRes = evaluateCapabilityIsolationSeam({
    declaration: {
      schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
      seamId: "dyn",
      forbiddenCapabilities: ["clock"],
      entries: [
        { path: "e.js", exports: [{ name: "load", args: ["./x.js"] }] },
      ],
      controls: [
        {
          id: "c-clock",
          rule: "block:clock",
          entryPath: "c-clock.js",
          exports: [{ name: "f", args: [] }],
          expectedLayer: "static",
        },
        {
          id: "c-dyn",
          rule: "static:dynamic-import-unknown",
          entryPath: "c-dyn.js",
          exports: [],
          expectedLayer: "static",
        },
      ],
    },
    sources: [
      {
        path: "e.js",
        content: "export function load(p) { return import(p); }\n",
      },
      {
        path: "c-clock.js",
        content: "export function f() { return Date.now(); }\n",
      },
      { path: "c-dyn.js", content: "export const g = (x) => import(x);\n" },
    ],
  });
  assert.strictEqual(dynRes.accepted, false);
  assert.isTrue(
    Arr.some(dynRes.violations, (v) => v.code === "dynamic-import-unknown")
  );

  const unparseRes = evaluateCapabilityIsolationSeam({
    declaration: {
      schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
      seamId: "parse",
      forbiddenCapabilities: ["clock"],
      entries: [{ path: "bad.js", exports: [{ name: "f", args: [] }] }],
      controls: [],
    },
    sources: [{ path: "bad.js", content: "export function f( { return 1;" }],
  });
  assert.strictEqual(unparseRes.accepted, false);
  assert.isTrue(
    Arr.some(unparseRes.violations, (v) => v.code === "unparseable-source")
  );

  const limitRes = evaluateCapabilityIsolationSeam({
    declaration: {
      schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
      seamId: "limit",
      forbiddenCapabilities: ["clock"],
      entries: [{ path: "a.js", exports: [{ name: "f", args: [] }] }],
      controls: [],
      maxGraphNodes: 1,
    },
    sources: [
      {
        path: "a.js",
        content: 'import { g } from "./b.js"; export const f = () => g();\n',
      },
      { path: "b.js", content: "export const g = () => 1;\n" },
    ],
  });
  assert.strictEqual(limitRes.accepted, false);
  assert.isTrue(
    Arr.some(limitRes.violations, (v) => v.code === "graph-limit-exceeded")
  );

  const missingRunner = await verifyCapabilityIsolationSeam({
    declaration: {
      schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
      seamId: "no-runner",
      forbiddenCapabilities: ["clock"],
      entries: [{ path: "a.js", exports: [{ name: "f", args: [] }] }],
      controls: [],
    },
    rootDir: tmpdir(),
    runProc: undefined,
  });
  assert.strictEqual(missingRunner.accepted, false);
  assert.isTrue(
    Arr.some(missingRunner.violations, (v) => v.code === "probe-runner-missing")
  );

  assert.isTrue(
    Result.isFailure(
      S.decodeResult(CapabilityIsolationVerdict)({
        ...missingRunner,
        accepted: true,
      })
    )
  );

  const sentinel = "__PROOFSEAM_CAP_PROBE__:abc:";
  const line = (obj: Record<string, unknown>) =>
    `${sentinel}${JSON.stringify({ nonce: "abc", ...obj })}\n`;

  const earlyExit = evaluateCapabilityProbeRecord({
    entryPath: "a.js",
    nonce: "abc",
    sentinel,
    forbiddenCapabilities: ["clock"],
    expectedExports: ["f"],
    procResult: {
      code: 0,
      stdout:
        line({ seq: 0, kind: "start", entryPath: "a.js" }) +
        line({ seq: 1, kind: "call-ok", name: "f" }),
      stderr: "",
    },
  });
  assert.strictEqual(earlyExit.ok, false);
  assert.isTrue(
    Arr.some(earlyExit.findings, (f) => f.code === "probe-incomplete")
  );

  const silentExit = evaluateCapabilityProbeRecord({
    entryPath: "a.js",
    nonce: "abc",
    sentinel,
    forbiddenCapabilities: ["clock"],
    expectedExports: ["f"],
    procResult: { code: 0, stdout: "", stderr: "" },
  });
  assert.strictEqual(silentExit.ok, false);
  assert.isTrue(
    Arr.some(silentExit.findings, (f) => f.code === "probe-incomplete")
  );

  const timedOut = evaluateCapabilityProbeRecord({
    entryPath: "a.js",
    nonce: "abc",
    sentinel,
    forbiddenCapabilities: ["clock"],
    expectedExports: ["f"],
    procResult: {
      code: 1,
      stdout: "",
      stderr: "timeout",
      timedOut: true,
      timeoutKind: "hard_ceiling",
    },
  });
  assert.strictEqual(timedOut.ok, false);
  assert.isTrue(Arr.some(timedOut.findings, (f) => f.code === "probe-timeout"));

  const gap = evaluateCapabilityProbeRecord({
    entryPath: "a.js",
    nonce: "abc",
    sentinel,
    forbiddenCapabilities: ["clock"],
    expectedExports: ["f"],
    procResult: {
      code: 0,
      stdout:
        line({ seq: 0, kind: "start", entryPath: "a.js" }) +
        line({ seq: 2, kind: "settled" }) +
        line({
          seq: 3,
          kind: "end",
          callsCompleted: 1,
          hitCount: 0,
          overflow: false,
        }),
      stderr: "",
    },
  });
  assert.strictEqual(gap.ok, false);
  assert.isTrue(Arr.some(gap.findings, (f) => f.code === "probe-malformed"));

  const lostHit = evaluateCapabilityProbeRecord({
    entryPath: "a.js",
    nonce: "abc",
    sentinel,
    forbiddenCapabilities: ["clock"],
    expectedExports: ["f"],
    procResult: {
      code: 0,
      stdout:
        line({ seq: 0, kind: "start", entryPath: "a.js" }) +
        line({ seq: 1, kind: "call-ok", name: "f" }) +
        line({ seq: 2, kind: "settled" }) +
        line({
          seq: 3,
          kind: "end",
          callsCompleted: 1,
          hitCount: 1,
          overflow: false,
        }),
      stderr: "",
    },
  });
  assert.strictEqual(lostHit.ok, false);
  assert.isTrue(
    Arr.some(lostHit.findings, (f) => f.code === "probe-malformed")
  );

  await withTempDir(async (dir) => {
    const outside = mkdtempSync(P.join(tmpdir(), "proofseam-cap-out-"));
    try {
      writeFileSync(
        P.join(outside, "ext.js"),
        "export function f() { return 1; }\n"
      );
      symlinkSync(P.join(outside, "ext.js"), P.join(dir, "link.js"));
      const symVerdict = await verifyCapabilityIsolationSeam({
        declaration: {
          schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
          seamId: "sym",
          forbiddenCapabilities: ["clock"],
          entries: [{ path: "link.js", exports: [{ name: "f", args: [] }] }],
          controls: [],
        },
        rootDir: dir,
        nodePath: NODE_BIN,
        runProc,
      });
      assert.strictEqual(symVerdict.accepted, false);
      assert.isTrue(
        Arr.some(symVerdict.violations, (v) => v.code === "symlink-escape")
      );

      writeFileSync(
        P.join(dir, "early-exit.js"),
        "process.exit(0); export function f() { return 1; }\n"
      );
      const earlyPlan = buildCapabilityProbePlan({
        nodePath: NODE_BIN,
        rootDir: dir,
        entryPath: "early-exit.js",
        forbiddenCapabilities: ["clock"],
        exports: [{ name: "f", args: [] }],
        timeoutMs: 8_000,
        settleMs: 10,
      });
      const earlyReal = evaluateCapabilityProbeRecord({
        entryPath: "early-exit.js",
        nonce: earlyPlan.nonce,
        sentinel: earlyPlan.sentinel,
        forbiddenCapabilities: ["clock"],
        expectedExports: earlyPlan.expectedExports,
        procResult: await runProc(earlyPlan.procInput),
      });
      assert.strictEqual(earlyReal.ok, false);
      assert.isTrue(
        Arr.some(earlyReal.findings, (f) => f.code === "probe-incomplete")
      );

      writeFileSync(
        P.join(dir, "hang.js"),
        "export function f() { while (true) {} }\n"
      );
      const hangPlan = buildCapabilityProbePlan({
        nodePath: NODE_BIN,
        rootDir: dir,
        entryPath: "hang.js",
        forbiddenCapabilities: ["clock"],
        exports: [{ name: "f", args: [] }],
        timeoutMs: 800,
        settleMs: 10,
      });
      const hangReal = evaluateCapabilityProbeRecord({
        entryPath: "hang.js",
        nonce: hangPlan.nonce,
        sentinel: hangPlan.sentinel,
        forbiddenCapabilities: ["clock"],
        expectedExports: hangPlan.expectedExports,
        procResult: await runProc(hangPlan.procInput),
      });
      assert.strictEqual(hangReal.ok, false);
      assert.isTrue(
        Arr.some(hangReal.findings, (f) => f.code === "probe-timeout")
      );
    } finally {
      rmSync(outside, { recursive: true, force: true });
    }
  });

  const d1: CapabilityIsolationDeclaration = {
    schemaVersion: CAPABILITY_ISOLATION_SCHEMA_VERSION,
    seamId: "digest-check",
    forbiddenCapabilities: ["clock", "random"],
    entries: [{ path: "a.js", exports: [{ name: "f", args: [1] }] }],
    controls: [],
  };
  const d2: CapabilityIsolationDeclaration = {
    ...d1,
    forbiddenCapabilities: ["random", "clock"],
  };
  assert.strictEqual(
    computeCapabilityDeclarationDigest(d1),
    computeCapabilityDeclarationDigest(d2)
  );
  assert.strictEqual(
    computeCapabilitySourcesDigest([
      { path: "a.js", content: "1" },
      { path: "b.js", content: "2" },
    ]),
    computeCapabilitySourcesDigest([
      { path: "b.js", content: "2" },
      { path: "a.js", content: "1" },
    ])
  );
  assert.notStrictEqual(
    computeCapabilitySourcesDigest([{ path: "a.js", content: "1" }]),
    computeCapabilitySourcesDigest([{ path: "a.js", content: "2" }])
  );

  const unused: ReadonlyArray<CapabilityExportCall> = [{ name: "f", args: [] }];
  assert.strictEqual(unused.length, 1);
}, 60_000);
