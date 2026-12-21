import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/contract";
import * as W from "@proofseam/witness";
import * as A from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import { parseSync } from "oxc-parser";

const NE = C.WellFormedString;
const ws = (s: string) => new Set(Str.split(" ")(s));
const U = "PROOFSEAM_UNSAFE_CODE" as const;
const N = "PROOFSEAM_NONDETERMINISM" as const;
const F = "PROOFSEAM_FLOAT_ARITHMETIC" as const;
const D = "PROOFSEAM_UNVERIFIED_DEPENDENCY" as const;
const P = "PROOFSEAM_UNPINNED_ALLOWLIST" as const;
const BoundaryCode = S.Literals([D, F, P]);
type CliDiagnosticCode = C.ProofseamDiagnosticCode | typeof BoundaryCode.Type;
type CliRepairRecipe = Omit<C.RepairRecipe, "code"> & {
  readonly code: CliDiagnosticCode;
};

const BSPEC: Record<typeof BoundaryCode.Type, string> = {
  [D]: 'Unverified dependency|Import a verified module or pin in allow and assurance.json.|import { h } from "unverified-pkg";|import { h } from "./verified.ts";',
  [F]: "Floating-point arithmetic|Use integer or BigInt math instead of floats.|const fee = (amount * 0.05) / 100;|const fee = mulDivBps(amount, 5n, 10_000n);",
  [P]: 'Unpinned allowlist entry|Pin every allow entry in assurance.json allowedExternalDeps.|seamDependencies: { require: true, allow: ["pkg"] }|assurance.json allowedExternalDeps: ["pkg"]',
};
export const CLI_DIAGNOSTIC_CODES: ReadonlyArray<CliDiagnosticCode> = [
  ...C.DIAGNOSTIC_REGISTRY.keys(),
  ...BoundaryCode.literals,
];
export const explainCliDiagnostic = (
  code: string
): Option.Option<CliRepairRecipe> => {
  const base = C.explainDiagnostic(code);
  if (Option.isSome(base) || !S.is(BoundaryCode)(code)) return base;
  const [title, summary = code, before = "", after = ""] = Str.split("|")(
    BSPEC[code]
  );
  return Option.some({
    code,
    category: "boundary",
    title,
    summary,
    before,
    after,
  });
};
export const formatCliExplain = (x: CliRepairRecipe): string =>
  `${x.code} [${x.category}] - ${x.title}\n${x.summary}\nBefore: ${x.before}\nAfter:  ${x.after}`;

export const BoundaryGateInput = S.Struct({
  cwd: NE,
  roots: S.NonEmptyArray(NE),
  seamDependencies: S.Struct({
    require: S.Boolean,
    allow: S.optionalKey(S.Array(NE)),
  }),
  verifiedModules: S.optionalKey(S.Array(NE)),
  assurancePath: S.optionalKey(NE),
});

type Hit = readonly [CliDiagnosticCode, number, string];
type Diag = Omit<C.DiagnosticFinding, "code"> & {
  readonly code: CliDiagnosticCode;
  readonly path: ReadonlyArray<string>;
};
export type BoundaryGateVerdict = Extract<
  ReturnType<typeof evaluateBoundaryGate>,
  { readonly _tag: "Success" }
>["success"];

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);
const isDir = (p: string) =>
  fs.statSync(p, { throwIfNoEntry: false })?.isDirectory() === true;
const str = (v: unknown, k: string) =>
  isRec(v) && typeof v[k] === "string" ? v[k] : null;
const norm = (s: string) =>
  Str.replace(/^\.\//u, "")(Str.replaceAll("\\", "/")(s));
const mkDiag = (d: Omit<Diag, "severity">): Diag => ({
  ...d,
  severity: "error",
});
const chain = (v: unknown): string => {
  if (str(v, "type") === "Identifier") {
    const id = str(v, "name") ?? "";
    return id === "globalThis" || id === "window" || id === "self" ? "" : id;
  }
  if (!isRec(v) || v["type"] !== "MemberExpression" || v["computed"] === true)
    return "";
  const p = str(v["property"], "name");
  if (str(v["property"], "type") !== "Identifier" || p === null) return "";
  const o = chain(v["object"]);
  return o === "" ? p : `${o}.${p}`;
};
const walk = (n: unknown, fn: (x: Record<string, unknown>) => void): void => {
  if (A.isArray(n)) {
    for (const c of n) walk(c, fn);
  } else if (isRec(n)) {
    fn(n);
    const t = n["computed"] === true ? "" : (str(n, "type") ?? "");
    let skip = "";
    if (t === "Property" || t === "MethodDefinition") skip = "key";
    else if (t === "MemberExpression") skip = "property";
    for (const [k, v] of Rec.toEntries(n)) if (k !== skip) walk(v, fn);
  }
};
const confined = (root: string, cand: string): string | null => {
  try {
    if (!fs.statSync(cand).isFile()) return null;
    const real = fs.realpathSync(cand);
    const rel = norm(path.relative(root, real));
    return rel === ".." || Str.startsWith("../")(rel) || path.isAbsolute(rel)
      ? null
      : real;
  } catch {
    return null;
  }
};

const FLOAT_M = ws(
  "Math.sin Math.cos Math.tan Math.asin Math.acos Math.atan Math.atan2 Math.sqrt Math.cbrt Math.pow Math.exp Math.expm1 Math.log Math.log10 Math.log2 Math.log1p Math.fround Math.hypot Number.parseFloat Number.NaN Number.EPSILON Number.POSITIVE_INFINITY Number.NEGATIVE_INFINITY Number.MAX_VALUE Number.MIN_VALUE"
);
const NONDET_M = ws(
  "Date.now Math.random performance.now crypto.randomUUID crypto.getRandomValues crypto.randomBytes crypto.randomInt process.hrtime process.uptime process.env"
);
const UNSAFE_IDS = ws("eval require createRequire getBuiltinModule");
const GLOBALS = ws("globalThis window self process module");
const EXTS = Str.split(" ")(".ts .tsx .mts .cts .js .mjs .cjs");
const PRIO: ReadonlyArray<readonly [CliDiagnosticCode, W.EffectTag]> = [
  [U, "unsafeCode"],
  [N, "ambientIO"],
  [F, "floatArith"],
  [D, "uninspected"],
];

const scanSource = (filename: string, source: string) => {
  const parsed = parseSync(filename, source);
  const findings: Array<Hit> = [];
  const seen = new Set<string>();
  const add = (off: number, code: CliDiagnosticCode, message: string) => {
    const line = Str.split("\n")(Str.slice(0, off)(source)).length;
    const k = `${String(line)}:${code}`;
    if (seen.has(k)) return;
    seen.add(k);
    findings.push([code, line, message]);
  };
  if (parsed.errors.length > 0) add(0, D, "Parse error");
  for (const d of parsed.module.dynamicImports)
    add(d.start, U, "Dynamic import()");
  const specs = new Set<string>();
  for (const i of parsed.module.staticImports)
    if (i.entries.length === 0 || A.some(i.entries, (e) => !e.isType))
      specs.add(i.moduleRequest.value);
  for (const x of parsed.module.staticExports)
    for (const e of x.entries)
      if (e.moduleRequest !== null && !e.isType)
        specs.add(e.moduleRequest.value);
  walk(parsed.program, (node) => {
    const off = typeof node["start"] === "number" ? node["start"] : 0;
    const t = str(node, "type") ?? "";
    const nm = chain(t === "MemberExpression" ? node : node["callee"]);
    const nw = t === "NewExpression";
    const op = node["operator"];
    if (t === "TSImportEqualsDeclaration") add(off, U, "import = require()");
    else if (t === "CallExpression" || nw) {
      const args = node["arguments"];
      if (nm === "Function") add(off, U, "Unsafe Function");
      else if (
        (nw && nm === "Date" && A.isArray(args) && args.length === 0) ||
        (!nw && (nm === "Date" || nm === "fetch"))
      )
        add(off, N, `Nondet ${nm}`);
      else if (
        (!nw && nm === "parseFloat") ||
        (nw && /^Float(?:32|64)Array$/u.test(nm))
      )
        add(off, F, `Float ${nm}`);
    } else if (t === "MemberExpression") {
      if (
        node["computed"] === true &&
        GLOBALS.has(str(node["object"], "name") ?? "")
      )
        add(off, U, "Computed global");
      if (NONDET_M.has(nm)) add(off, N, `Nondet ${nm}`);
      else if (FLOAT_M.has(nm)) add(off, F, `Float ${nm}`);
    } else if (t === "Literal" && typeof node["value"] === "number") {
      const raw = str(node, "raw") ?? "";
      if (!Number.isInteger(node["value"]) || Str.includes(".")(raw))
        add(off, F, `Float ${raw}`);
    } else if (
      (op === "/" || op === "/=") &&
      !str(node["left"], "bigint") &&
      !str(node["right"], "bigint")
    )
      add(off, F, "Float division");
    else if (t === "Identifier") {
      const id = str(node, "name") ?? "";
      if (UNSAFE_IDS.has(id)) add(off, U, `Unsafe ${id}`);
      else if (id === "NaN" || id === "Infinity") add(off, F, `Float ${id}`);
    }
  });
  const hit = A.findFirst(PRIO, ([c]) => A.some(findings, ([fc]) => fc === c));
  return {
    specifiers: A.sort([...specs], Order.String),
    tag: Option.isSome(hit) ? hit.value[1] : ("pure" as const),
    findings,
  };
};

const pickExp = (v: unknown): string | null => {
  if (typeof v === "string") return v;
  if (!isRec(v)) return null;
  return pickExp(v["bun"] ?? v["import"] ?? v["default"] ?? v["module"]);
};

const makeResolver = (root: string) => {
  const pkgs = new Map<string, { dir: string; exp: Map<string, string> }>();
  const jsonOf = (f: string | null) => {
    if (f === null) return null;
    const r = S.decodeResult(S.fromJsonString(S.Unknown))(
      fs.readFileSync(f, "utf8")
    );
    return Result.isSuccess(r) && isRec(r.success) ? r.success : null;
  };
  const fileAt = (base: string): string | null => {
    const stem = Str.replace(/\.(?:js|mjs|cjs)$/u, "")(base);
    for (const c of [
      base,
      ...A.flatMap(EXTS, (e) => [`${stem}${e}`, path.join(base, `index${e}`)]),
    ]) {
      const h = confined(root, c);
      if (h !== null) return h;
    }
    return null;
  };
  const wv = jsonOf(confined(root, path.join(root, "package.json")))?.[
    "workspaces"
  ];
  const rawPats = isRec(wv) ? wv["packages"] : wv;
  for (const pat of A.isArray(rawPats) ? rawPats : []) {
    if (typeof pat !== "string") continue;
    const glob = Str.endsWith("/*")(pat);
    const base = path.resolve(root, glob ? Str.slice(0, -2)(pat) : pat);
    if (!isDir(base)) continue;
    const dirs = glob
      ? A.flatMap(fs.readdirSync(base, { withFileTypes: true }), (e) =>
          e.isDirectory() ? [path.join(base, e.name)] : []
        )
      : [base];
    for (const dir of dirs) {
      const j = jsonOf(confined(root, path.join(dir, "package.json")));
      const name = str(j, "name");
      if (j === null || !name) continue;
      const exp = new Map([[".", str(j, "main") ?? "./src/index.ts"]]);
      if (typeof j["exports"] === "string") exp.set(".", j["exports"]);
      else if (isRec(j["exports"]))
        for (const [k, v] of Rec.toEntries(j["exports"])) {
          const t = pickExp(v);
          if (t !== null) exp.set(k, t);
        }
      pkgs.set(name, { dir, exp });
    }
  }
  return (from: string | null, spec: string): string | null => {
    if (from !== null && Str.startsWith(".")(spec))
      return fileAt(path.resolve(path.dirname(from), spec));
    for (const [name, pkg] of pkgs) {
      if (spec !== name && !Str.startsWith(`${name}/`)(spec)) continue;
      const sub = spec === name ? "." : `./${Str.slice(name.length + 1)(spec)}`;
      return fileAt(path.resolve(pkg.dir, pkg.exp.get(sub) ?? sub));
    }
    return null;
  };
};

export const evaluateBoundaryGate = (input: typeof BoundaryGateInput.Type) => {
  const rawCwd = path.resolve(input.cwd);
  if (!isDir(rawCwd)) return Result.fail(`Invalid cwd: ${input.cwd}`);
  const root = fs.realpathSync(rawCwd);
  const relOf = (p: string) => norm(path.relative(root, p));
  const resolveSpec = makeResolver(root);
  const policyAllow = input.seamDependencies.allow ?? [];
  let assuranceDigest: C.Sha256Digest | null = null;
  let effAllow: ReadonlyArray<string> = policyAllow;
  const unpinned: Array<string> = [];
  if (input.assurancePath !== undefined) {
    const af = confined(root, path.resolve(root, input.assurancePath));
    if (af === null)
      return Result.fail(`Bad assurance: ${input.assurancePath}`);
    const dec = S.decodeResult(S.fromJsonString(C.AssuranceManifest))(
      fs.readFileSync(af, "utf8"),
      { onExcessProperty: "error" }
    );
    if (Result.isFailure(dec))
      return Result.fail(`Bad assurance: ${dec.failure.message}`);
    assuranceDigest = dec.success.manifestDigest;
    const pinned = new Set(dec.success.allowedExternalDeps);
    for (const e of policyAllow) if (!pinned.has(e)) unpinned.push(e);
    effAllow =
      policyAllow.length > 0
        ? A.filter(policyAllow, (e) => pinned.has(e))
        : dec.success.allowedExternalDeps;
  }
  const rootKeys: Array<string> = [];
  for (const rt of input.roots) {
    const hit = confined(root, path.resolve(root, rt));
    if (hit === null) return Result.fail(`Bad root: ${rt}`);
    rootKeys.push(relOf(hit));
  }
  const allowSet = new Set(A.map(effAllow, norm));
  for (const e of effAllow) {
    const h = resolveSpec(null, e);
    if (h !== null) allowSet.add(relOf(h));
  }
  const allowlist = A.sort([...allowSet], Order.String);
  const enabled = A.contains(
    Rec.values({ ...input.seamDependencies, allow: undefined }),
    true
  );
  const verified =
    input.verifiedModules === undefined
      ? null
      : new Set([...rootKeys, ...A.map(input.verifiedModules, norm)]);
  const graph = new Map<string, ReadonlyArray<string>>();
  const tags = new Map<string, W.EffectTag>();
  const fileFindings = new Map<string, ReadonlyArray<Hit>>();
  const queue = enabled ? [...A.dedupe(rootKeys)] : [];
  const visited = new Set<string>(queue);
  for (let i = 0; i < queue.length; i += 1) {
    const mod = queue[i] ?? "";
    const abs = path.resolve(root, mod);
    const scan = scanSource(abs, fs.readFileSync(abs, "utf8"));
    const deps: Array<string> = [];
    for (const spec of scan.specifiers) {
      const hit = resolveSpec(abs, spec);
      let depKey = spec;
      if (hit !== null) depKey = relOf(hit);
      else if (Str.startsWith(".")(spec)) depKey = `${mod} -> ${spec}`;
      if (hit === null) tags.set(depKey, "uninspected");
      deps.push(depKey);
      if (hit !== null && !visited.has(depKey)) {
        visited.add(depKey);
        queue.push(depKey);
      }
    }
    graph.set(mod, A.dedupe(deps));
    const okV = scan.tag !== "pure" || verified === null || verified.has(mod);
    tags.set(mod, okV ? scan.tag : "uninspected");
    if (scan.findings.length > 0) fileFindings.set(mod, scan.findings);
  }
  const verdict = enabled
    ? W.evaluateSeamDependencies({ graph, allowlist, tags, roots: rootKeys })
    : { passed: true, reachable: A.dedupe(rootKeys), violations: [] };
  const afName = input.assurancePath ?? "assurance.json";
  const diagnostics = [
    ...A.map(A.sort(A.dedupe(unpinned), Order.String), (e) =>
      mkDiag({ code: P, file: afName, message: `Unpinned: ${e}`, path: [e] })
    ),
    ...A.flatMap(verdict.violations, (v) => {
      const hits = fileFindings.get(v.module);
      if (hits !== undefined)
        return A.map(hits, ([code, line, message]) =>
          mkDiag({ code, line, message, file: v.module, path: v.path })
        );
      const tc = A.findFirst(PRIO, ([, tg]) => tg === v.tag);
      return [
        mkDiag({
          code: Option.isSome(tc) ? tc.value[0] : D,
          file: v.module,
          message: `Unverified "${v.module}" (${v.tag})`,
          path: v.path,
        }),
      ];
    }),
  ];
  return Result.succeed({
    accepted: verdict.passed && unpinned.length === 0,
    reachable: verdict.reachable,
    allowlist,
    assuranceDigest,
    violations: verdict.violations,
    diagnostics,
    refusals: A.map(diagnostics, (x) => ({
      check: x.code,
      reason:
        x.line === undefined
          ? x.message
          : `${x.file}:${String(x.line)} (${A.join(x.path, " -> ")}): ${x.message}`,
    })),
  });
};
