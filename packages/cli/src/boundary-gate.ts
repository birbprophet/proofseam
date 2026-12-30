import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as O from "effect/Option";
import * as Ord from "effect/Order";
import * as D from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { visitBoundary } from "./boundary-values.ts";
import * as Sh from "./cli-shared.ts";

const NE = C.WellFormedString;
const U = "PROOFSEAM_UNSAFE_CODE" as const;
const N = "PROOFSEAM_NONDETERMINISM" as const;
const F = "PROOFSEAM_FLOAT_ARITHMETIC" as const;
const UNV = "PROOFSEAM_UNVERIFIED_DEPENDENCY" as const;
const UNP = "PROOFSEAM_UNPINNED_ALLOWLIST" as const;
const BCode = S.Literals([UNV, F, UNP]);
type DiagCode = C.ProofseamDiagnosticCode | typeof BCode.Type;
type Recipe = Omit<C.RepairRecipe, "code"> & { readonly code: DiagCode };

const BSPEC: Record<typeof BCode.Type, string> = {
  [UNV]:
    'Unverified dependency|Import a verified module or pin in allow and assurance.json.|import { h } from "unverified-pkg";|import { h } from "./verified.ts";',
  [F]: "Floating-point arithmetic|Use integer or BigInt math instead of floats.|const fee = (amount * 0.05) / 100;|const fee = mulDivBps(amount, 5n, 10_000n);",
  [UNP]:
    'Unpinned allowlist entry|Pin every allow entry in assurance.json allowedExternalDeps.|seamDependencies: { require: true, allow: ["pkg"] }|assurance.json allowedExternalDeps: ["pkg"]',
};
export const CLI_DIAGNOSTIC_CODES: ReadonlyArray<DiagCode> = [
  ...C.DIAGNOSTIC_REGISTRY.keys(),
  ...BCode.literals,
];
export const explainCliDiagnostic = (code: string): O.Option<Recipe> => {
  const base = C.explainDiagnostic(code);
  if (O.isSome(base) || !S.is(BCode)(code)) return base;
  const [title, summary = code, before = "", after = ""] = T.split("|")(
    BSPEC[code]
  );
  return O.some({ code, category: "boundary", title, summary, before, after });
};
export const formatCliExplain = (x: Recipe) =>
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
type Hit = readonly [DiagCode, number, string];
type Diag = Omit<C.DiagnosticFinding, "code"> & {
  readonly code: DiagCode;
  readonly path: ReadonlyArray<string>;
};
export type BoundaryGateVerdict = Extract<
  ReturnType<typeof evaluateBoundaryGate>,
  { readonly _tag: "Success" }
>["success"];

const ps = (v: unknown, k: string) => Sh.propS({ v, k });
const norm = (s: string) => T.replace(/^\.\//u, "")(T.replaceAll("\\", "/")(s));
const mkD = (d: Omit<Diag, "severity">): Diag => ({ ...d, severity: "error" });
const confined = (root: string, cand: string) => {
  if (Sh.insideCwd({ cwd: root, file: cand }) === undefined) return null;
  const st = fs.lstatSync(cand, { throwIfNoEntry: false });
  if (st === undefined || st.isDirectory()) return null;
  return Sh.requireUnlinkedPath({ targetPath: cand, kind: "file" });
};
const FLOAT_M = Sh.ws(
  "Math.sin Math.cos Math.tan Math.asin Math.acos Math.atan Math.atan2 Math.sqrt Math.cbrt Math.pow Math.exp Math.expm1 Math.log Math.log10 Math.log2 Math.log1p Math.fround Math.hypot Number.parseFloat Number.NaN Number.EPSILON Number.POSITIVE_INFINITY Number.NEGATIVE_INFINITY Number.MAX_VALUE Number.MIN_VALUE"
);
const NONDET_M = Sh.ws(
  "Date.now Math.random performance.now crypto.randomUUID crypto.getRandomValues crypto.randomBytes crypto.randomInt process.hrtime process.uptime process.env"
);
const UNSAFE_IDS = Sh.ws(
  "eval require createRequire getBuiltinModule module.require module.createRequire process.getBuiltinModule"
);
const RUNNER =
  /^Effect\.run(?:(?:Sync|Promise)(?:Exit)?|Fork|Callback)(?:With)?$/u;
const EXTS = T.split(" ")(".ts .tsx .mts .cts .js .mjs .cjs");
const PRIO: ReadonlyArray<readonly [DiagCode, W.EffectTag]> = [
  [U, "unsafeCode"],
  [N, "ambientIO"],
  [F, "floatArith"],
  [UNV, "uninspected"],
];

const scanSource = (filename: string, src: string) => {
  const p = W.parseJsSync({ filename, source: src });
  const findings: Array<Hit> = [];
  const seen = new Set<string>();
  const add = (off: number, code: DiagCode, msg: string) => {
    const line = Sh.lineAt({ src, off });
    const k = `${line}:${code}`;
    if (!seen.has(k)) {
      seen.add(k);
      findings.push([code, line, msg]);
    }
  };
  if (p.errors.length > 0) add(0, UNV, "Parse error");
  for (const d of p.module.dynamicImports) add(d.start, U, "Dynamic import()");
  const specs = new Set<string>();
  for (const i of p.module.staticImports)
    if (i.entries.length === 0 || A.some(i.entries, (e) => !e.isType))
      specs.add(i.moduleRequest.value);
  for (const x of p.module.staticExports)
    for (const e of x.entries)
      if (e.moduleRequest !== null && !e.isType)
        specs.add(e.moduleRequest.value);
  visitBoundary({
    program: p.program,
    visit: (n, values) => {
      const off = typeof n["start"] === "number" ? n["start"] : 0;
      const t = ps(n, "type") ?? "";

      const nw = t === "NewExpression";
      const op = n["operator"];
      if (t === "TSImportEqualsDeclaration") add(off, U, "import = require()");
      for (const nm of values) {
        if (t === "CallExpression" || nw) {
          const args = n["arguments"];
          if (nm === "require") add(off, U, "Unsafe require");
          else if (nm === "Function") add(off, U, "Unsafe Function");
          else if (nm === "unknown constructor")
            add(off, UNV, "Unresolved constructor");
          else if (
            (nw &&
              nm === "Date" &&
              A.isArray(args) &&
              A.every(args, (arg) => ps(arg, "type") === "SpreadElement")) ||
            (!nw && (nm === "Date" || nm === "fetch"))
          )
            add(off, N, `Nondet ${nm}`);
          else if (
            (!nw && nm === "parseFloat") ||
            (nw && /^Float(?:32|64)Array$/u.test(nm))
          )
            add(off, F, `Float ${nm}`);
        } else if (nm === "computed global") add(off, U, "Computed global");
        else if (nm === "unresolved member")
          add(off, UNV, "Unresolved boundary member");
        else if (UNSAFE_IDS.has(nm)) add(off, U, `Unsafe ${nm}`);
        else if (
          RUNNER.test(nm) ||
          nm === "ManagedRuntime" ||
          nm === "Effect.*"
        )
          add(off, N, `Effect runtime ${nm}`);
        else if (NONDET_M.has(nm)) add(off, N, `Nondet ${nm}`);
        else if (FLOAT_M.has(nm) || nm === "NaN" || nm === "Infinity")
          add(off, F, `Float ${nm}`);
      }
      if (t === "Literal" && typeof n["value"] === "number") {
        const raw = ps(n, "raw") ?? "";
        if (!Number.isInteger(n["value"]) || T.includes(".")(raw))
          add(off, F, `Float ${raw}`);
      } else if (
        (op === "/" || op === "/=") &&
        !ps(n["left"], "bigint") &&
        !ps(n["right"], "bigint")
      )
        add(off, F, "Float division");
    },
  });
  const hit = A.findFirst(PRIO, ([c]) => A.some(findings, ([fc]) => fc === c));
  return {
    specifiers: A.sort([...specs], Ord.String),
    tag: O.isSome(hit) ? hit.value[1] : ("pure" as const),
    findings,
  };
};
const pickExp = (v: unknown): string | null => {
  if (typeof v === "string") return v;
  if (!Sh.isRec(v)) return null;
  return pickExp(v["bun"] ?? v["import"] ?? v["default"] ?? v["module"]);
};
const makeResolver = (root: string) => {
  const pkgs = new Map<string, { dir: string; exp: Map<string, string> }>();
  const jsonOf = (f: string | null) => {
    if (f === null) return null;
    const r = Sh.decJson(Sh.readUtf8Strict(f));
    return R.isSuccess(r) && Sh.isRec(r.success) ? r.success : null;
  };
  const fileAt = (base: string) => {
    const stem = T.replace(/\.(?:js|mjs|cjs)$/u, "")(base);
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
  const pats = Sh.isRec(wv) ? wv["packages"] : wv;
  for (const pat of A.isArray(pats) ? pats : []) {
    if (typeof pat !== "string") continue;
    const glob = T.endsWith("/*")(pat);
    const base = path.resolve(root, glob ? T.slice(0, -2)(pat) : pat);
    if (base !== root && Sh.insideCwd({ cwd: root, file: base }) === undefined)
      continue;
    if (!Sh.isDir(base)) continue;
    Sh.requireUnlinkedPath({ targetPath: base, kind: "directory" });
    const dirs = glob
      ? A.flatMap(fs.readdirSync(base, { withFileTypes: true }), (e) =>
          e.isDirectory() ? [path.join(base, e.name)] : []
        )
      : [base];
    for (const dir of dirs) {
      const j = jsonOf(confined(root, path.join(dir, "package.json")));
      const nm = ps(j, "name");
      if (j === null || !nm) continue;
      const exp = new Map([[".", ps(j, "main") ?? "./src/index.ts"]]);
      if (typeof j["exports"] === "string") exp.set(".", j["exports"]);
      else if (Sh.isRec(j["exports"]))
        for (const [k, v] of D.toEntries(j["exports"])) {
          const t = pickExp(v);
          if (t !== null) exp.set(k, t);
        }
      pkgs.set(nm, { dir, exp });
    }
  }
  return (from: string | null, spec: string) => {
    if (from !== null && T.startsWith(".")(spec))
      return fileAt(path.resolve(path.dirname(from), spec));
    for (const [nm, pkg] of pkgs) {
      if (spec !== nm && !T.startsWith(`${nm}/`)(spec)) continue;
      const sub = spec === nm ? "." : `./${T.slice(nm.length + 1)(spec)}`;
      return fileAt(path.resolve(pkg.dir, pkg.exp.get(sub) ?? sub));
    }
    return null;
  };
};

const evaluateBoundary = (input: typeof BoundaryGateInput.Type) => {
  const rawCwd = path.resolve(input.cwd);
  if (!Sh.isDir(rawCwd)) return R.fail(`Invalid cwd: ${input.cwd}`);
  const root = Sh.requireUnlinkedPath({
    targetPath: rawCwd,
    kind: "directory",
  });
  const relOf = (p: string) => norm(path.relative(root, p));
  const resolve = makeResolver(root);
  const policy = input.seamDependencies.allow ?? [];
  let assuranceDigest: C.Sha256Digest | null = null;
  let effAllow: ReadonlyArray<string> = policy;
  const unpinned: Array<string> = [];
  if (input.assurancePath !== undefined) {
    const af = confined(root, path.resolve(root, input.assurancePath));
    if (af === null) return R.fail(`Bad assurance: ${input.assurancePath}`);
    const dec = S.decodeResult(S.fromJsonString(C.AssuranceManifest))(
      Sh.readUtf8Strict(af),
      Sh.STRICT
    );
    if (R.isFailure(dec))
      return R.fail(`Bad assurance: ${dec.failure.message}`);
    assuranceDigest = dec.success.manifestDigest;
    const pinned = new Set(dec.success.allowedExternalDeps);
    for (const e of policy) if (!pinned.has(e)) unpinned.push(e);
    effAllow =
      policy.length > 0
        ? A.filter(policy, (e) => pinned.has(e))
        : dec.success.allowedExternalDeps;
  }
  const roots: Array<string> = [];
  for (const rt of input.roots) {
    const hit = confined(root, path.resolve(root, rt));
    if (hit === null) return R.fail(`Bad root: ${rt}`);
    roots.push(relOf(hit));
  }
  const allowSet = new Set(A.map(effAllow, norm));
  for (const e of effAllow) {
    const h = resolve(null, e);
    if (h !== null) allowSet.add(relOf(h));
  }
  const allowlist = A.sort([...allowSet], Ord.String);
  const enabled = A.contains(
    D.values({ ...input.seamDependencies, allow: undefined }),
    true
  );
  const verified =
    input.verifiedModules === undefined
      ? null
      : new Set([...roots, ...A.map(input.verifiedModules, norm)]);
  const graph = new Map<string, ReadonlyArray<string>>();
  const tags = new Map<string, W.EffectTag>();
  const hitsMap = new Map<string, ReadonlyArray<Hit>>();
  const q = enabled ? [...A.dedupe(roots)] : [];
  const vis = new Set(q);
  for (let i = 0; i < q.length; i += 1) {
    const mod = q[i] ?? "";
    const abs = path.resolve(root, mod);
    const scan = scanSource(abs, Sh.readUtf8Strict(abs));
    const deps: Array<string> = [];
    for (const spec of scan.specifiers) {
      const hit = resolve(abs, spec);
      let key = spec;
      if (hit !== null) key = relOf(hit);
      else if (T.startsWith(".")(spec)) key = `${mod} -> ${spec}`;
      if (hit === null) tags.set(key, "uninspected");
      deps.push(key);
      if (hit !== null && !vis.has(key)) {
        vis.add(key);
        q.push(key);
      }
    }
    graph.set(mod, A.dedupe(deps));
    tags.set(
      mod,
      scan.tag !== "pure" || verified === null || verified.has(mod)
        ? scan.tag
        : "uninspected"
    );
    if (scan.findings.length > 0) hitsMap.set(mod, scan.findings);
  }
  const v = enabled
    ? W.evaluateSeamDependencies({ graph, allowlist, tags, roots })
    : { passed: true, reachable: A.dedupe(roots), violations: [] };
  const afName = input.assurancePath ?? "assurance.json";
  const diagnostics = [
    ...A.map(A.sort(A.dedupe(unpinned), Ord.String), (e) =>
      mkD({ code: UNP, file: afName, message: `Unpinned: ${e}`, path: [e] })
    ),
    ...A.flatMap(v.violations, (x) => {
      const hs = hitsMap.get(x.module);
      if (hs !== undefined)
        return A.map(hs, ([code, line, message]) =>
          mkD({ code, line, message, file: x.module, path: x.path })
        );
      const tc = A.findFirst(PRIO, ([, tg]) => tg === x.tag);
      return [
        mkD({
          code: O.isSome(tc) ? tc.value[0] : UNV,
          file: x.module,
          message: `Unverified "${x.module}" (${x.tag})`,
          path: x.path,
        }),
      ];
    }),
  ];
  return R.succeed({
    accepted: v.passed && unpinned.length === 0,
    reachable: v.reachable,
    allowlist,
    assuranceDigest,
    violations: v.violations,
    diagnostics,
    refusals: A.map(diagnostics, (x) => ({
      check: x.code,
      reason:
        x.line === undefined
          ? x.message
          : `${x.file}:${x.line} (${A.join(x.path, " -> ")}): ${x.message}`,
    })),
  });
};

export const evaluateBoundaryGate = (input: typeof BoundaryGateInput.Type) =>
  R.flatMap(
    R.try({ try: () => evaluateBoundary(input), catch: Sh.causeMsg }),
    (result) => result
  );
