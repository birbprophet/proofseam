import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  type AnalyzeFix,
  planSourceFixes,
  type TextEdit,
} from "./analyze-fixes.ts";
import { runAnalyzeReport } from "./analyze.ts";
import * as Sh from "./cli-shared.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";

const TIMEOUT = 60_000;
const JS_RE = /\.[cm]?[jt]sx?$/u;
const IDENT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;
const RET_RE = /^return[^\S\r\n\u2028\u2029]+([\s\S]+?)\s*;?\s*$/u;
const RESERVED = Sh.ws(
  "arguments await break case catch class const continue debugger default delete do else enum eval export extends false finally for function if implements import in instanceof interface let new null package private protected public return static super switch this throw true try typeof var void while with yield"
);
const PURE = Sh.ws(
  "Literal UnaryExpression BinaryExpression LogicalExpression ConditionalExpression ArrayExpression ObjectExpression Property ParenthesizedExpression SpreadElement SequenceExpression TemplateLiteral TemplateElement"
);

const nodeType = (v: unknown) => Sh.propS({ v, k: "type" });
const stringLiteral = (v: unknown) =>
  Sh.isRec(v) && v["type"] === "Literal" && typeof v["value"] === "string"
    ? v["value"]
    : null;
const hasLegacyOctal = (raw: string) => {
  for (let i = 0; i < raw.length; i += 1) {
    if (raw[i] !== "\\") continue;
    const nx = raw[i + 1] ?? "";
    if (
      /^[1-9]$/u.test(nx) ||
      (nx === "0" && /^[0-9]$/u.test(raw[i + 2] ?? ""))
    )
      return true;
    i += 1;
  }
  return false;
};
const isPure = (n: unknown, ok: ReadonlySet<string>): boolean => {
  if (Arr.isArray(n)) return Arr.every(n, (c) => isPure(c, ok));
  if (!Sh.isRec(n)) return true;
  const t = nodeType(n);
  if (t === null) return true;
  if (t === "Identifier") {
    const nm = Sh.propS({ v: n, k: "name" });
    return nm !== null && ok.has(nm);
  }
  if (!PURE.has(t) || (t === "UnaryExpression" && n["operator"] === "delete"))
    return false;
  if (t === "Literal") {
    const raw = Sh.propS({ v: n, k: "raw" }) ?? "";
    if (typeof n["value"] === "number" && /^0\d/u.test(raw)) return false;
    if (typeof n["value"] === "string" && hasLegacyOctal(raw)) return false;
  }
  if (t === "TemplateElement") {
    const raw = Sh.isRec(n["value"])
      ? Sh.propS({ v: n["value"], k: "raw" })
      : null;
    if (raw !== null && hasLegacyOctal(raw)) return false;
  }
  if (t === "Property" && n["computed"] === true) return false;
  for (const [k, v] of Rec.toEntries(n)) {
    if (k === "key" && t === "Property") {
      if (Sh.isRec(v) && v["type"] === "Literal" && !isPure(v, ok))
        return false;
      continue;
    }
    if (typeof v === "object" && v !== null && !isPure(v, ok)) return false;
  }
  return true;
};
const parseBodyUnfiltered = (filename: string, source: string) => {
  const p = W.parseJsSync({ filename, source });
  return p.errors.length > 0 ? null : p.program.body;
};
const parseExprUnfiltered = (filename: string, expr: string) => {
  const body = parseBodyUnfiltered(filename, `(${expr})`);
  const st = body?.length === 1 ? body[0] : null;
  if (!Sh.isRec(st) || st["type"] !== "ExpressionStatement") return null;
  let ex = st["expression"];
  while (Sh.isRec(ex) && ex["type"] === "ParenthesizedExpression")
    ex = ex["expression"];
  return Sh.isRec(ex) ? ex : null;
};
const safeBodyUnfiltered = (
  filename: string,
  params: ReadonlyArray<string>,
  raw: string,
  expr: string
) => {
  const ps = Arr.join(params, ", ");
  const fnB = parseBodyUnfiltered(filename, `function __pf(${ps}) { ${raw} }`);
  const d = fnB?.length === 1 ? fnB[0] : null;
  const blk = Sh.isRec(d) ? d["body"] : null;
  if (
    !Sh.isRec(d) ||
    d["type"] !== "FunctionDeclaration" ||
    !Sh.isRec(blk) ||
    !Arr.isArray(blk["body"]) ||
    blk["body"].length !== 1
  )
    return false;
  const ret = blk["body"][0];
  if (
    !Sh.isRec(ret) ||
    ret["type"] !== "ReturnStatement" ||
    !Sh.isRec(ret["argument"])
  )
    return false;
  const b = parseBodyUnfiltered(filename, `(${ps}) => (${expr})`);
  const st = b?.length === 1 ? b[0] : null;
  const fn =
    Sh.isRec(st) && st["type"] === "ExpressionStatement"
      ? st["expression"]
      : null;
  return (
    Sh.isRec(fn) &&
    fn["type"] === "ArrowFunctionExpression" &&
    isPure(fn["body"], new Set(params))
  );
};
const makeEditUnfiltered = (
  file: string,
  src: string,
  n: Record<string, unknown>,
  after: string,
  rule: AnalyzeFix["rule"]
): TextEdit | null => {
  const start = Sh.propN({ v: n, k: "start" });
  const end = Sh.propN({ v: n, k: "end" });
  if (start === null || end === null) return null;
  return {
    start,
    end,
    replacement: after,
    fix: {
      file,
      line: Sh.lineAt({ src, off: start }),
      code: "PROOFSEAM_UNSAFE_CODE",
      rule,
      before: Str.slice(start, end)(src),
      after,
    },
  };
};
const planFnUnfiltered = (
  file: string,
  src: string,
  n: Record<string, unknown>
) => {
  const args = n["arguments"];
  if (!Arr.isArray(args) || args.length === 0) return null;
  const parts: Array<string> = [];
  for (const a of args) {
    const v = stringLiteral(a);
    if (v === null) return null;
    parts.push(v);
  }
  const raw = parts[parts.length - 1] ?? "";
  const params = Arr.flatMap(parts.slice(0, -1), (s) =>
    Arr.filter(Arr.map(Str.split(",")(s), Str.trim), (p) => p !== "")
  );
  if (
    Arr.some(params, (p) => !IDENT_RE.test(p) || RESERVED.has(p)) ||
    new Set(params).size !== params.length
  )
    return null;
  const m = RET_RE.exec(Str.trim(raw));
  const expr = m?.[1] ? Str.trim(m[1]) : "";
  if (
    !expr ||
    Str.includes(";")(expr) ||
    !safeBodyUnfiltered(file, params, raw, expr)
  )
    return null;
  const node = parseExprUnfiltered(file, expr);
  if (node === null) return null;
  const body = nodeType(node) === "ObjectExpression" ? `(${expr})` : expr;
  return makeEditUnfiltered(
    file,
    src,
    n,
    `((${Arr.join(params, ", ")}) => ${body})`,
    "pure-function-ctor"
  );
};
const planEvalUnfiltered = (
  file: string,
  src: string,
  n: Record<string, unknown>
) => {
  const args = n["arguments"];
  const raw =
    Arr.isArray(args) && args.length === 1 ? stringLiteral(args[0]) : null;
  if (raw === null) return null;
  const s = Str.trim(Str.replace(/;+\s*$/u, "")(Str.trim(raw)));
  if (s === "" || Str.startsWith("{")(s)) return null;
  const node = parseExprUnfiltered(file, s);
  return node !== null && isPure(node, new Set())
    ? makeEditUnfiltered(file, src, n, `(${s})`, "pure-eval-literal")
    : null;
};
const referencePlanSourceFixes = (input: {
  readonly filename: string;
  readonly source: string;
}): ReadonlyArray<TextEdit> => {
  if (!JS_RE.test(input.filename)) return [];
  const p = W.parseJsSync({ filename: input.filename, source: input.source });
  if (p.errors.length > 0) return [];
  const cands: Array<TextEdit> = [];
  Sh.walkAst({
    node: p.program,
    visit: (n) => {
      const t = nodeType(n);
      if (t !== "CallExpression" && t !== "NewExpression") return;
      const raw = Sh.memberChain(n["callee"]);
      const nm = raw ? Arr.join(Sh.stripGlobal(raw), ".") : "";
      let edit: TextEdit | null = null;
      if (nm === "Function")
        edit = planFnUnfiltered(input.filename, input.source, n);
      else if (t === "CallExpression" && nm === "eval")
        edit = planEvalUnfiltered(input.filename, input.source, n);
      if (edit !== null) cands.push(edit);
    },
  });
  const sorted = Arr.sort(
    cands,
    Order.combine(
      Order.mapInput(Order.Number, (e: TextEdit) => e.start),
      Order.mapInput(Order.Number, (e: TextEdit) => -(e.end - e.start))
    )
  );
  const out: Array<TextEdit> = [];
  let cur = -1;
  for (const e of sorted)
    if (e.start >= cur) {
      out.push(e);
      cur = e.end;
    }
  return out;
};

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

const checkPlannerEquivalenceAndWalks = (
  filename: string,
  source: string
): void => {
  const expected = referencePlanSourceFixes({ filename, source });
  const fresh = planSourceFixes({ filename, source });
  assert.deepStrictEqual(fresh, expected, `${filename}\n${source}`);
  if (!JS_RE.test(filename)) return;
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
  assert.deepStrictEqual(shared, expected, `${filename}\n${source}`);
  const hasCandidate =
    Str.includes("\\")(source) ||
    Str.includes("eval")(source) ||
    Str.includes("Function")(source);
  const expectedWalks = hasCandidate && parsed.errors.length === 0 ? 1 : 0;
  assert.strictEqual(walks, expectedWalks, `${filename}\n${source}`);
};

const EXTS = [".ts", ".tsx", ".mts", ".js", ".jsx", ".mjs", ".lean"] as const;

it.live(
  "planSourceFixes matches an unfiltered reference planner and skips AST walks when no candidate token can appear",
  () =>
    Effect.gen(function* () {
      const singleVerdict = yield* exhaustive({
        axes: {
          ext: [".ts", ".js", ".lean"] as const,
          kind: Arr.makeBy(24, (i) => i),
        },
        prop: ({ ext, kind }) =>
          Effect.sync(() => {
            const filename = `src/case${ext}`;
            const source = `${statementForKind(kind, 1, 2, 3)}\n`;
            checkPlannerEquivalenceAndWalks(filename, source);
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
  TIMEOUT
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
  TIMEOUT
);
