import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { planSourceFixes } from "./analyze-fixes.ts";
import { runAnalyzeReport } from "./analyze.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";

const JS_RE = /\.[cm]?[jt]sx?$/u;
const EXTS = [".ts", ".tsx", ".mts", ".js", ".jsx", ".mjs", ".lean"] as const;
const KINDS = [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
  22, 23,
] as const;
const FIXABLE_KINDS: ReadonlySet<number> = new Set([
  0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
]);

const statementForKind = (
  kind: number,
  idx: number,
  a: number,
  b: number
): string => {
  const v = `v${String(idx)}`;
  switch (kind) {
    case 0:
      return `export const ${v} = eval("${String(a)} + ${String(b)}");`;
    case 1:
      return `export const ${v} = eval("${String(a)} * ${String(b)};");`;
    case 2:
      return `export const ${v} = (s) => eval(s);`;
    case 3:
      return `export const ${v} = new Function("x", "return x + ${String(a)}");`;
    case 4:
      return `export const ${v} = Function("x", "y", "return x + y + ${String(b)}");`;
    case 5:
      return `export const ${v} = new Function("x", "return { k: x }");`;
    case 6:
      return `export const ${v} = globalThis.eval("${String(a)} + ${String(b)}");`;
    case 7:
      return `export const ${v} = window.eval("${String(a)} + 1");`;
    case 8:
      return `export const ${v} = self.Function("x", "return x + ${String(a)}");`;
    case 9:
      return `export const ${v} = new globalThis.Function("x", "return x * ${String(b)}");`;
    case 10:
      return `export const ${v} = ev\\u0061l("${String(a)} + ${String(b)}");`;
    case 11:
      return `export const ${v} = \\u0065val("${String(a)} + 1");`;
    case 12:
      return `export const ${v} = new F\\u0075nction("x", "return x + ${String(a)}");`;
    case 13:
      return `export const ${v} = new \\u{46}unction("x", "return x * ${String(b)}");`;
    case 14:
      return `export const ${v} = globalThis.ev\\u{61}l("${String(a)} + 2");`;
    case 15:
      return `export const ${v} = "eval(\\"1 + 1\\")";`;
    case 16:
      return `export const ${v} = "new Function(\\"return 1\\")";`;
    case 17:
      return `// eval("1 + 1")\nexport const ${v} = ${String(a)};`;
    case 18:
      return `/* new Function("return 1") */\nexport const ${v} = ${String(b)};`;
    case 19:
      return `export const ${v} = (;`;
    case 20:
      return `export const ${v} = eval("1 + 1", (;`;
    case 21:
      return `export const ${v} = new Function("return 1", (;`;
    case 22:
      return `export const ${v} = ev\\u0061l("1", (;`;
    default:
      return `export const ${v} = ${String(a)} + ${String(b)};`;
  }
};

const checkPlannerEquivalenceAndWalks = (filename: string, source: string) => {
  const reference = planSourceFixes({
    filename,
    source: `${source}\n// eval Function \\\n`,
  });
  const fresh = planSourceFixes({ filename, source });
  assert.deepStrictEqual(fresh, reference, `${filename}\n${source}`);
  if (!JS_RE.test(filename)) {
    const parsed = W.parseJsSync({
      filename: "src/non-js-probe.ts",
      source: "export const ok = 1;\n",
    });
    const origBody = parsed.program.body;
    let walks = 0;
    Object.defineProperty(parsed.program, "body", {
      configurable: true,
      enumerable: true,
      get: () => {
        walks += 1;
        return origBody;
      },
    });
    const shared = planSourceFixes({ filename, source, parsed });
    assert.deepStrictEqual(fresh, [], `${filename}\n${source}`);
    assert.deepStrictEqual(shared, [], `${filename}\n${source}`);
    assert.strictEqual(walks, 0, `${filename}\n${source}`);
  } else {
    const parsed = W.parseJsSync({ filename, source });
    const origBody = parsed.program.body;
    let walks = 0;
    Object.defineProperty(parsed.program, "body", {
      configurable: true,
      enumerable: true,
      get: () => {
        walks += 1;
        return origBody;
      },
    });
    const shared = planSourceFixes({ filename, source, parsed });
    assert.deepStrictEqual(shared, reference, `${filename}\n${source}`);
    const hasCandidate =
      Str.includes("\\")(source) ||
      Str.includes("eval")(source) ||
      Str.includes("Function")(source);
    const expectedWalks = hasCandidate && parsed.errors.length === 0 ? 1 : 0;
    assert.strictEqual(walks, expectedWalks, `${filename}\n${source}`);
  }
  return fresh;
};

it.live(
  "planSourceFixes matches an unfiltered reference planner and skips AST walks when no candidate token can appear",
  () =>
    Effect.gen(function* () {
      const singleVerdict = yield* exhaustive({
        axes: {
          ext: [".ts", ".js", ".lean"] as const,
          kind: KINDS,
        },
        prop: ({ ext, kind }) =>
          Effect.sync(() => {
            const filename = `src/case${ext}`;
            const source = `${statementForKind(kind, 1, 2, 3)}\n`;
            const edits = checkPlannerEquivalenceAndWalks(filename, source);
            const expectedCount =
              ext !== ".lean" && FIXABLE_KINDS.has(kind) ? 1 : 0;
            assert.strictEqual(
              edits.length,
              expectedCount,
              `${filename}\n${source}`
            );
          }),
      });
      assert.strictEqual(
        singleVerdict._tag,
        "Passed",
        JSON.stringify(singleVerdict)
      );

      const tapeVerdict = yield* checkTape({
        seed: 0x51a7_001,
        runs: 250,
        gen: (t) => {
          const count = t.int(1, 4);
          return {
            ext: t.pick(EXTS) ?? ".ts",
            kinds: Arr.makeBy(count, () => t.int(0, 23)),
            a: t.int(1, 9),
            b: t.int(1, 9),
          };
        },
        prop: ({ ext, kinds, a, b }) =>
          Effect.sync(() => {
            const filename = `src/gen${ext}`;
            const source = `${Arr.join(
              Arr.map(kinds, (k, i) => statementForKind(k, i + 1, a, b)),
              "\n"
            )}\n`;
            checkPlannerEquivalenceAndWalks(filename, source);
          }),
      });
      assert.strictEqual(
        tapeVerdict._tag,
        "Passed",
        JSON.stringify(tapeVerdict)
      );
    }),
  60_000
);

it.live(
  "runAnalyzeReport preserves ordering, fixable flags, symlink skips, error precedence, and post-fix invalidation across modes",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const modeVerdict = yield* exhaustive({
          axes: {
            mode: ["check", "preview", "dry-run", "fix"] as const,
          },
          prop: ({ mode }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, `analyze-${mode}-`));
              const put = putFile(cwd);
              put("src/a-clean.ts", "export const clean = 1;\n");
              put(
                "src/b-eval.ts",
                'export const two = eval("1 + 1");\nexport const dyn = (s: string) => eval(s);\n'
              );
              put(
                "src/c-escaped.ts",
                'export const three = ev\\u0061l("1 + 2");\n'
              );
              put(
                "src/d-fn.ts",
                'export const inc = new Function("x", "return x + 1");\nexport const stamp = () => Date.now();\n'
              );
              put(
                "excluded/target.ts",
                'export const symEval = eval("2 + 2");\n'
              );
              fs.symlinkSync(
                "../excluded/target.ts",
                path.join(cwd, "src/e-sym.ts")
              );
              put(
                "src/math/calc.ts",
                "export const fee = (amount: bigint) => amount * 30n;\n"
              );

              const opts = {
                cwd,
                exclude: ["excluded/**"],
                mathPaths: ["src/math/**"],
                ...(mode === "preview" ? { preview: true } : {}),
                ...(mode === "dry-run" ? { fix: true, dryRun: true } : {}),
                ...(mode === "fix" ? { fix: true, dryRun: false } : {}),
              };
              const res = yield* runAnalyzeReport(opts);
              const { report } = res;
              assert.strictEqual(report.scannedFiles, 6);

              const nonMathFindings = Arr.filter(
                report.findings,
                (f) => f.file !== "src/math/calc.ts"
              );
              const mathFindings = Arr.filter(
                report.findings,
                (f) => f.file === "src/math/calc.ts"
              );
              assert.isTrue(mathFindings.length >= 1);
              assert.isTrue(
                Arr.every(
                  mathFindings,
                  (f) => f.code === "PROOFSEAM_MAGIC_CONSTANT" && !f.fixable
                )
              );
              assert.deepStrictEqual(report.findings, [
                ...nonMathFindings,
                ...mathFindings,
              ]);

              const summary = Arr.map(
                nonMathFindings,
                (f) =>
                  `${f.file}:${String(f.line ?? 0)}:${f.code}:${String(f.fixable)}`
              );
              if (mode === "fix") {
                assert.strictEqual(report.appliedFixes, 3);
                assert.deepStrictEqual(
                  Arr.map(report.fixes, (f) => f.file),
                  ["src/b-eval.ts", "src/c-escaped.ts", "src/d-fn.ts"]
                );
                assert.deepStrictEqual(summary, [
                  "src/b-eval.ts:2:PROOFSEAM_UNSAFE_CODE:false",
                  "src/d-fn.ts:2:PROOFSEAM_NONDETERMINISM:false",
                  "src/e-sym.ts:1:PROOFSEAM_UNSAFE_CODE:false",
                ]);
                assert.strictEqual(
                  fs.readFileSync(path.join(cwd, "src/c-escaped.ts"), "utf8"),
                  "export const three = (1 + 2);\n"
                );
                assert.strictEqual(
                  fs.readFileSync(path.join(cwd, "excluded/target.ts"), "utf8"),
                  'export const symEval = eval("2 + 2");\n'
                );
              } else {
                assert.strictEqual(report.appliedFixes, 0);
                assert.deepStrictEqual(
                  Arr.map(report.fixes, (f) => f.file),
                  mode === "dry-run"
                    ? ["src/b-eval.ts", "src/c-escaped.ts", "src/d-fn.ts"]
                    : []
                );
                assert.deepStrictEqual(summary, [
                  "src/b-eval.ts:1:PROOFSEAM_UNSAFE_CODE:true",
                  "src/b-eval.ts:2:PROOFSEAM_UNSAFE_CODE:false",
                  "src/c-escaped.ts:1:PROOFSEAM_UNSAFE_CODE:true",
                  "src/d-fn.ts:1:PROOFSEAM_UNSAFE_CODE:true",
                  "src/d-fn.ts:2:PROOFSEAM_NONDETERMINISM:false",
                  "src/e-sym.ts:1:PROOFSEAM_UNSAFE_CODE:false",
                ]);
                assert.strictEqual(
                  fs.readFileSync(path.join(cwd, "src/c-escaped.ts"), "utf8"),
                  'export const three = ev\\u0061l("1 + 2");\n'
                );
              }
            }),
        });
        assert.strictEqual(
          modeVerdict._tag,
          "Passed",
          JSON.stringify(modeVerdict)
        );

        const errorVerdict = yield* exhaustive({
          axes: {
            mode: ["check", "dry-run", "fix"] as const,
          },
          prop: ({ mode }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, `analyze-io-${mode}-`));
              const orig = 'export const two = eval("1 + 1");\n';
              putFile(cwd)("src/a-eval.ts", orig);
              fs.writeFileSync(
                path.join(cwd, "src/z-bad.ts"),
                Buffer.from([0xff])
              );
              const ran = yield* Effect.result(
                runAnalyzeReport({
                  cwd,
                  ...(mode === "dry-run" ? { fix: true, dryRun: true } : {}),
                  ...(mode === "fix" ? { fix: true, dryRun: false } : {}),
                })
              );
              assert.isTrue(Result.isFailure(ran));
              if (Result.isFailure(ran))
                assert.strictEqual(ran.failure.code, "io");
              assert.strictEqual(
                fs.readFileSync(path.join(cwd, "src/a-eval.ts"), "utf8"),
                orig
              );
            }),
        });
        assert.strictEqual(
          errorVerdict._tag,
          "Passed",
          JSON.stringify(errorVerdict)
        );
      })
    ),
  60_000
);
