import * as fs from "node:fs";
import path, { join as j } from "node:path";

import * as A from "effect/Array";
import * as N from "effect/Number";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import { sha256Digest, WellFormedString as W } from "../contract/index.ts";
import {
  AllowedNoStdDep,
  byK,
  cargoFailureDiag as cargoFailureDiagObj,
  CRE,
  crateRelJoin as crateRelJoinObj,
  type CrateValidationFailure,
  dup,
  grow as growObj,
  hashL,
  Id,
  isStrArr,
  ls,
  noB,
  normC,
  normR,
  noSym as noSymObj,
  noUp,
  ns as nsObj,
  type OptS,
  pathDeps as pathDepsObj,
  pToml as pTomlObj,
  readS as readSObj,
  relP as relPObj,
  type SArr,
  subsetWs as subsetWsObj,
  type TT,
  validateParsedCargoToml as validateParsedCargoTomlObj,
  vf as vfObj,
  wsDeps,
} from "./rust-crate-toml.ts";

const cargoFailureDiag = (
  err: string,
  tomlPath: string,
  parsed: TT | undefined
) => cargoFailureDiagObj({ err, tomlPath, parsed });
const crateRelJoin = (base: string, tail: string) =>
  crateRelJoinObj({ base, tail });
const grow = (queue: Array<string>, queued: Set<string>, hits: SArr) =>
  growObj({ queue, queued, hits });
const noSym = (root: string, rel: string) => noSymObj({ root, rel });
const ns = (root: string, target: string) => nsObj({ root, target });
const pathDeps = (
  root: string,
  dir: string,
  pd: TT | string | undefined,
  wd: Record<string, Record<string, string>>
) => pathDepsObj({ root, dir, pd, wd });
const pToml = (
  toml: string,
  opts?: {
    readonly ws?: boolean | undefined;
    readonly mixed?: boolean | undefined;
    readonly dev?: boolean | undefined;
    readonly lazy?: boolean | undefined;
  }
) => pTomlObj({ toml, ...(opts === undefined ? {} : { opts }) });
const readS = (root: string, p: string, maxBytes?: number) =>
  readSObj({
    root,
    path: p,
    ...(maxBytes === undefined ? {} : { maxBytes }),
  });
const relP = (from: string, to: string) => relPObj({ from, to });
const subsetWs = (wsToml: OptS | null, dev: boolean) =>
  subsetWsObj({ wsToml, dev });
const validateParsedCargoToml = (
  crateToml: TT,
  workspaceToml: TT | null,
  rules: Parameters<typeof validateParsedCargoTomlObj>[0]["rules"]
) => validateParsedCargoTomlObj({ crateToml, workspaceToml, rules });
const vf = (legacyReason: string, diagnostic: CrateDiagnostic) =>
  vfObj({ legacyReason, diagnostic });
import {
  type CrateDiagnostic,
  makeCrateDiagnostic,
  schemaErrorDiagnostic,
} from "./rust-diagnostics.ts";
import { resolveInsideWorkspace as inWs } from "./rust-guard.ts";
import { analyzeRustAst } from "./rust-syntax.ts";

const { isFailure: bad, succeed: ok } = Result;
const RX = [
  /^(?:as|async|await|break|const|continue|crate|dyn|else|enum|extern|false|fn|for|if|impl|in|let|loop|match|mod|move|mut|pub|ref|return|self|Self|static|struct|super|trait|true|type|unsafe|use|where|while|abstract|become|box|do|final|macro|override|priv|try|typeof|unsized|virtual|yield|gen)$/u,
  /^(?:import|prelude|module|public|meta|namespace|end|section|open|variable|universe|def|theorem|lemma|axiom|opaque|structure|class|inductive|instance|where|with|let|in|fun|match|if|then|else|do|by|have|show|from|sorry|admit|unsafe|partial|private|protected|noncomputable|mutual|macro|syntax|elab|notation|infix|infixl|infixr|prefix|postfix|set_option|export|local|scoped|attribute|deriving)$/u,
  /\b(?:unsafe|extern|macro_rules)\b|(?:\b|::\s*)std\s*::|\b(?:include|include_str|include_bytes|env|option_env|asm|global_asm)\s*!/u,
  /\b(?:path|link|link_name|link_section|export_name|no_mangle|proc_macro|proc_macro_derive|proc_macro_attribute|global_asm|expect|cfg_attr)\b/u,
  /(?<!(?:^|[^\w.'])\d+)#|#(?!\d+(?:$|[^\w.']))|--|\/-|["«»]|\b(?:sorry|sorryAx|admit|axiom|opaque|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|trustCompiler|run_cmd|run_elab|run_meta|run_tac|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|notation|notation3|binder_predicate|infix|infixl|infixr|prefix|postfix|local|scoped|instance|export|initialize|builtin_initialize|set_option|extern|implemented_by|init|builtin_init|addDecl|include_str|by_elab|IO|System|FilePath|Lean)\b/u,
  /^(?:\s*import\s+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*(?=\s|$))*/u,
  /^\s*(?:(namespace)\s+|(?:(?:noncomputable|public|private)\s+)*(section)(?:\s+|$)|(mutual)(?=\s|$)|(end)(?:\s+|$)|(?:protected\s+)?(theorem)\s+)([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)?(?=$|[\s:({[])/u,
  /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/u,
  /^[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*){0,7}$/u,
] as const;
const [RK, LK, BB, B, BL, LL, TR, MR, FR] = RX;
const SK = /\b(?:namespace|section|mutual|end)\b/u;
const CF = String.raw`#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]\s*(?:#\s*\[[^[\]]*\]\s*)*`;
const VM = String.raw`(?:\bpub(?:\s*\([^()]*\))?\s+)?\bmod\s+([A-Za-z_]\w*)\s*`;
const MD = new RegExp(`(${CF})?${VM};`, "gu");
const noK = (k: RegExp) => (x: string) => !k.test(x);
const mk = (fn: (v: string) => boolean) => W.check(T.makeFilter(fn));
const [RP, LP] = [mk(noUp), mk((v) => S.endsWith(".lean")(v) && noB(v))];
const LM = mk((v) => MR.test(v) && A.every(S.split(".")(v), noK(LK)));
const isFn = (v: string) => FR.test(v) && A.every(S.split("::")(v), noK(RK));

export const RustEdition = T.Literals(["2021", "2024"]);
export const RustTargetFunction = T.NonEmptyString.check(T.makeFilter(isFn));
export const LeanBundleModule = T.Struct({ path: LP, moduleName: LM });
export const LeanProofBundleSpec = T.Struct({
  specModulePath: LP,
  specModuleName: LM,
  theoremName: LM,
  proofModulePath: LP,
  proofModuleName: LM,
  helperModules: T.optionalKey(T.Array(LeanBundleModule)),
});
export const RustCrateManifest = T.Struct({
  crateRoot: RP,
  crateName: Id,
  edition: RustEdition,
  targetFunctions: T.NonEmptyArray(RustTargetFunction),
  allowedNoStdDeps: T.optionalKey(T.Array(AllowedNoStdDep)),
  workspaceMemberPaths: T.optionalKey(T.Array(RP)),
  workspaceSubset: T.optionalKey(T.Boolean),
  allowedFeatures: T.optionalKey(T.Array(Id)),
  excludeCfgTest: T.optionalKey(T.Boolean),
  allowAlloc: T.optionalKey(T.Boolean),
  maxFileBytes: T.optionalKey(
    T.Int.check(T.makeFilter(N.between({ minimum: 1, maximum: 2_097_152 })))
  ),
  leanBundle: LeanProofBundleSpec,
});
export type RustCrateManifest = typeof RustCrateManifest.Type;

type HashedFile = { readonly relativePath: string; readonly digest: string };
export interface ValidatedCrateFile extends HashedFile {
  readonly bytes: number;
}
export interface ValidatedLeanFile extends HashedFile {
  readonly moduleName: string;
}
export interface ValidatedRustCrate {
  readonly manifest: RustCrateManifest;
  readonly files: ReadonlyArray<ValidatedCrateFile>;
  readonly contents: ReadonlyMap<string, string>;
  readonly strippedContents?: ReadonlyMap<string, string>;
  readonly leanFiles: ReadonlyArray<ValidatedLeanFile>;
  readonly leanContents: ReadonlyMap<string, string>;
  readonly crateSourceHash: string;
  readonly leanBundleHash: string;
  readonly memberPaths: SArr;
}

const brace = (c: OptS) => (c === "{" ? 1 : 0) - (c === "}" ? 1 : 0);
const analyzeRustSource = (src: string, excludeCfgTest: boolean) =>
  analyzeRustAst({ src, excludeCfgTest });
type RustAnalysis = NonNullable<ReturnType<typeof analyzeRustAst>>;
const NON_ASCII = /[^\t\n\r\x20-\x7E]/u;

const validateAnalyzedRustSource = (i: {
  readonly src: string;
  readonly analysis: RustAnalysis | undefined;
  readonly isCrateRoot: boolean;
  readonly allowedExternCrates: SArr;
  readonly excludeCfgTest?: boolean | undefined;
  readonly allowAlloc?: boolean | undefined;
}): OptS => {
  if (NON_ASCII.test(i.src) || i.analysis === undefined) return "Bad Rust";
  let s = i.analysis.mask;
  if (i.excludeCfgTest === true) {
    if (i.analysis.strippedMask === undefined) return "cfg(test)";
    s = i.analysis.strippedMask;
  }
  const al0 = i.allowAlloc === true;
  const ld = /^\s*(?:#!\[[^\]]*\]\s*)*/u.exec(s)?.[0] ?? "";
  const noS = /#!\[\s*no_std\s*\]/u.test(ld);
  const fU = /#!\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]/u.test(ld);
  const xa = /\bextern\s+crate\s+alloc\s*;/gu;
  const sb = al0 && i.isCrateRoot ? S.replace(xa, " ")(s) : s;
  if ((i.isCrateRoot && !(noS && fU)) || BB.test(sb)) return "Forbidden Rust";
  const al = /\b(?:unsafe_code|warnings)\b|clippy\s*::\s*all\b/u;
  for (const m of S.matchAll(/#\s*!?\s*\[/gu)(s)) {
    const st = (m.index ?? 0) + m[0].length;
    let [k, d] = [st, 1];
    while (k < s.length && d > 0)
      d += (s[k] === "[" ? 1 : 0) - (s[k++] === "]" ? 1 : 0);
    const a = S.slice(st, k - 1)(s);
    if (d > 0 || B.test(a) || (/\ballow\s*\(/u.test(a) && al.test(a))) return a;
  }
  const ex = A.filter(A.map(i.allowedExternCrates, normC), (c) => c !== "std");
  const okR = new Set(["core", "crate", "super", "self", ...ex]);
  if (al0) okR.add("alloc");
  const isMod = (n: string) =>
    !/^(?:std|alloc|test|proc_macro)$/u.test(n) &&
    new RegExp(`(?:^|[^\\w])mod\\s+${n}\\s*[;{]`, "u").test(s);
  for (const m of S.matchAll(/\buse\s+([^;]+);/gu)(s)) {
    const rawU = S.trim(m[1] ?? "");
    const lead = S.startsWith("::")(rawU);
    let u = lead ? S.trim(S.slice(2)(rawU)) : rawU;
    if (S.startsWith("{")(u) && S.endsWith("}")(u)) u = S.slice(1, -1)(u);
    while (/\{[^{}]*\}/u.test(u)) u = S.replace(/\{[^{}]*\}/gu, "")(u);
    for (const it of S.split(",")(u)) {
      const ti = S.trim(it);
      const t = S.replace(/^::\s*/u, "")(ti);
      const n = /^([A-Za-z_]\w*)/u.exec(t)?.[1] ?? "";
      if (t && !okR.has(n) && !(isMod(n) && !(lead || S.startsWith("::")(ti))))
        return t;
    }
  }
  return undefined;
};

export const validateCrateRustSource = (i: {
  readonly src: string;
  readonly isCrateRoot: boolean;
  readonly allowedExternCrates: SArr;
  readonly excludeCfgTest?: boolean | undefined;
  readonly allowAlloc?: boolean | undefined;
}): OptS =>
  NON_ASCII.test(i.src)
    ? "Bad Rust"
    : validateAnalyzedRustSource({
        ...i,
        analysis: analyzeRustSource(i.src, i.excludeCfgTest === true),
      });

export const validateLeanBundleSource = (i: {
  readonly src: string;
  readonly allowedImports: ReadonlySet<string>;
  readonly requiredImports?: SArr;
}): OptS => {
  if (BL.test(i.src)) return "Forbidden Lean";
  const [seen, lead] = [new Set<string>(), LL.exec(i.src)?.[0] ?? ""];
  for (const x of S.matchAll(/import\s+(\S+)/gu)(lead)) seen.add(x[1] ?? "");
  const rest = S.slice(lead.length)(i.src);
  const badI = /^\s*(?:prelude|module|public|meta)\b|\bimport\b/u.test(rest);
  if (badI || A.some([...seen], (m) => !i.allowedImports.has(m))) return "Imp";
  return A.every(i.requiredImports ?? [], (r) => seen.has(r)) ? undefined : "M";
};

const hasThm = (src: string, nm: string) => {
  const stk: Array<readonly ["n" | "s", Array<string>]> = [];
  let found = false;
  for (const l of S.split("\n")(src)) {
    const m = TR.exec(l);
    if (!m && SK.test(l)) return false;
    if (!m) continue;
    const [, a, b, u, e, c, d] = m;
    const seg = d ? [...S.split(".")(d)] : [];
    const badM = SK.test(S.slice(m[0].length)(l)) || !A.every(seg, noK(LK));
    if (badM || ((a || c) && !d)) return false;
    if (c && d) {
      const n = A.flatMap(stk, ([k, g]) => (k === "n" ? g : []));
      const r = S.startsWith("_root_.")(d);
      if ((r ? S.slice(7)(d) : A.join([...n, d], ".")) === nm) found = true;
    } else if (a || b || u) stk.push([a ? "n" : "s", seg]);
    else if (e && !d && !stk.pop()) return false;
    else if (e && d)
      for (const p of A.reverse(seg)) {
        const g = stk[stk.length - 1]?.[1];
        if (!g || g.pop() !== p) return false;
        if (g.length === 0) stk.pop();
      }
  }
  return found;
};

const walkRs = (
  r: string,
  d: string,
  o: Array<string>,
  top = false,
  mx = 262_144
): OptS => {
  if (!ns(r, d) || !ls(d)?.isDirectory()) return "Bad src";
  for (const e of A.sort(fs.readdirSync(d), Order.String)) {
    const [p, st] = [j(d, e), ls(j(d, e))];
    if (!st || st.isSymbolicLink()) return e;
    if (top && (e === "main.rs" || (e === "bin" && st.isDirectory()))) return e;
    if (st.isDirectory()) {
      const x = /^(\.git|target|node_modules)$/u.test(e);
      const y = x ? e : walkRs(r, p, o, false, mx);
      if (y) return y;
    } else if (!st.isFile() || st.size > mx) return e;
    else if (S.endsWith(".rs")(e)) o.push(p);
  }
  return undefined;
};

const testSkips = (
  lib: string,
  rs: SArr,
  an: (x: string) => RustAnalysis | undefined
) => {
  const [has, prod, q] = [new Set(rs), new Set([lib]), [lib]];
  const [skF, skD]: [Array<string>, Array<string>] = [[], []];
  for (let fl = q.shift(); fl !== undefined; fl = q.shift()) {
    const s = an(fl)?.mask;
    if (s === undefined) return fl;
    const own = fl === lib || path.basename(fl) === "mod.rs";
    const dir = own ? path.dirname(fl) : S.slice(0, -3)(fl);
    let [d, at] = [0, 0];
    for (const mm of S.matchAll(MD)(s)) {
      const [ix, n] = [mm.index ?? 0, mm[2] ?? ""];
      for (; at < ix; at += 1) d += brace(s[at]);
      if (d !== 0) continue;
      const decl = new RegExp(String.raw`\bmod\s+${n}\b`, "gu");
      const [a, b] = [j(dir, `${n}.rs`), j(dir, n, "mod.rs")];
      if ([...S.matchAll(decl)(s)].length > 1) return n;
      if (has.has(a) && has.has(b)) return n;
      if (mm[1] !== undefined) {
        skF.push(a);
        skD.push(j(dir, n));
      } else
        for (const t of A.filter([a, b], (x) => has.has(x) && !prod.has(x))) {
          prod.add(t);
          q.push(t);
        }
    }
  }
  const sk = (x: string) =>
    A.contains(skF, x) ||
    A.some(skD, (p) => S.startsWith(`${p}${path.sep}`)(x));
  return A.some([...prod], sk) ? "cfg(test)" : sk;
};

const rustSourceFailureDiag = (
  se: string,
  filePath: string,
  isCrateRoot: boolean
): CrateDiagnostic => {
  if (se === "Bad Rust")
    return makeCrateDiagnostic({
      code: "CRATE_INVALID_RUST_SYNTAX",
      severity: "error",
      category: "source",
      path: filePath,
      message: `Non-ASCII character or unterminated lexical construct in ${filePath}`,
      hint: "Use printable ASCII and properly closed strings, raw strings, and block comments.",
    });
  if (se === "cfg(test)")
    return makeCrateDiagnostic({
      code: "CRATE_CFG_TEST_MALFORMED",
      severity: "error",
      category: "source",
      path: filePath,
      message: `Malformed #[cfg(test)] item boundary in ${filePath}`,
      hint: "Attach #[cfg(test)] only to complete top-level, module, or impl items with balanced delimiters.",
    });
  if (se === "Forbidden Rust")
    return makeCrateDiagnostic({
      code: "CRATE_FORBIDDEN_RUST",
      severity: "error",
      category: "source",
      path: filePath,
      message: isCrateRoot
        ? `Crate root ${filePath} violates #![no_std], #![forbid(unsafe_code)], or forbidden Rust rules`
        : `Forbidden unsafe, extern, std::, macro_rules, or environment macro in ${filePath}`,
      hint: isCrateRoot
        ? "Declare #![no_std] and #![forbid(unsafe_code)] at the crate root and avoid unsafe, std::, extern, and env/include macros."
        : "Remove unsafe, std::, extern, macro_rules, or compile-time include/env macros from verified crate sources.",
    });
  if (B.test(se) || /\ballow\s*\(/u.test(se))
    return makeCrateDiagnostic({
      code: "CRATE_FORBIDDEN_ATTRIBUTE",
      severity: "error",
      category: "source",
      path: filePath,
      symbol: se,
      message: `Forbidden Rust attribute or lint suppression #[${se}] in ${filePath}`,
      hint: "Remove lint escapes (#[allow(warnings)], #[allow(unsafe_code)], #[allow(clippy::all)]), #[expect(...)], #[cfg_attr(...)], and FFI/path attributes.",
    });
  return makeCrateDiagnostic({
    code: "CRATE_DISALLOWED_USE",
    severity: "error",
    category: "source",
    path: filePath,
    symbol: se,
    message: `Disallowed use import "${se}" in ${filePath}`,
    hint: "Import only from core, crate, super, self, local modules, or allowlisted no_std crates (or enable allowAlloc for alloc).",
  });
};

const vL = validateLeanBundleSource;
const decM = T.decodeUnknownResult(RustCrateManifest);

export const collectAndValidateRustCrateDetailed = (i: {
  readonly workspaceRoot: string;
  readonly manifest: unknown;
  readonly aeneasModuleName: string;
}): Result.Result<ValidatedRustCrate, CrateValidationFailure> => {
  const dec = decM(i.manifest, { onExcessProperty: "error" });
  if (bad(dec)) {
    const info = schemaErrorDiagnostic({
      code: "CRATE_INVALID_MANIFEST",
      prefix: "Invalid crate manifest",
      error: dec.failure,
    });
    return vf("Bad manifest", info.diagnostic);
  }
  if (bad(T.decodeResult(LM)(i.aeneasModuleName)))
    return vf(
      "Bad manifest",
      makeCrateDiagnostic({
        code: "CRATE_INVALID_MANIFEST",
        severity: "error",
        category: "schema",
        fieldPath: "aeneasModuleName",
        symbol: i.aeneasModuleName,
        message: `Invalid Lean module identifier for aeneasModuleName: "${i.aeneasModuleName}"`,
        hint: "Use a valid Lean qualified identifier with no reserved Lean keywords.",
      })
    );
  const [m, b, aN] = [dec.success, dec.success.leanBundle, i.aeneasModuleName];
  const [sm, pm, tn] = [b.specModuleName, b.proofModuleName, b.theoremName];
  const [hs, mems] = [b.helperModules ?? [], m.workspaceMemberPaths ?? []];
  const [ext, hN] = [m.allowedNoStdDeps ?? [], A.map(hs, (h) => h.moduleName)];
  const lp = [b.specModulePath, b.proofModulePath, ...A.map(hs, (h) => h.path)];
  let dupField: string | undefined;
  if (dup(m.targetFunctions)) dupField = "targetFunctions";
  else if (dup(A.map(ext, (d) => d.name))) dupField = "allowedNoStdDeps";
  else if (dup(mems)) dupField = "workspaceMemberPaths";
  else if (dup([sm, pm, aN, ...hN])) dupField = "leanBundle.modules";
  else if (dup(A.map(lp, normR))) dupField = "leanBundle.paths";
  if (dupField !== undefined)
    return vf(
      "Dup",
      makeCrateDiagnostic({
        code: "CRATE_DUPLICATE_ENTRY",
        severity: "error",
        category: "manifest",
        fieldPath: dupField,
        message: `Duplicate entry or module collision in ${dupField}`,
        hint: "Deduplicate targetFunctions, dependencies, workspaceMemberPaths, and Lean bundle module names/paths.",
      })
    );
  const root = fs.realpathSync(i.workspaceRoot);
  const inW = (p: string) => (noB(p) ? inWs({ root, relPath: p }) : undefined);
  const files: Array<ValidatedCrateFile> = [];
  const contents = new Map<string, string>();
  const addF = (p: string, s: string) => {
    const relativePath = relP(root, p);
    contents.set(relativePath, s);
    files.push({
      relativePath,
      digest: sha256Digest(s),
      bytes: Buffer.byteLength(s),
    });
  };
  const rd = (p: string) => (ls(p) ? readS(root, p, 1_048_576) : null);
  const [wsP, lkP] = [j(root, "Cargo.toml"), j(root, "Cargo.lock")];
  const [wsT, lkT] = [rd(wsP), rd(lkP)];
  if (wsT === undefined || lkT === undefined) {
    const badPath = wsT === undefined ? "Cargo.toml" : "Cargo.lock";
    return vf(
      "Cargo",
      makeCrateDiagnostic({
        code: "CRATE_INVALID_CARGO_TOML",
        severity: "error",
        category: "layout",
        path: badPath,
        message: `Root ${badPath} is unreadable, oversized, or a symlink`,
        hint: "Ensure root Cargo.toml and Cargo.lock are regular files within size limits.",
      })
    );
  }
  if (wsT !== null) addF(wsP, wsT);
  if (lkT !== null) addF(lkP, lkT);
  const [sub, dev] = [m.workspaceSubset === true, m.excludeCfgTest === true];
  const mx = m.maxFileBytes ?? 262_144;
  const strippedContents = new Map<string, string>();
  const cs: Array<readonly [string, string, string, TT | undefined]> = [];
  const q = [m.crateRoot, ...mems];
  const qd = new Set(A.map(q, normR));
  const swp = sub ? subsetWs(wsT, dev) : undefined;
  const wd = wsDeps(swp);
  for (const rel of q) {
    const normRel = normR(rel) || ".";
    let dir: string | undefined;
    if (!noB(rel) || !noSym(root, rel)) dir = undefined;
    else dir = normR(rel) === "." ? root : inW(rel);
    if (!dir || !ns(root, dir) || !ls(dir)?.isDirectory())
      return vf(
        rel,
        makeCrateDiagnostic({
          code: !noSym(root, rel)
            ? "CRATE_SYMLINK_REJECTED"
            : "CRATE_MISSING_SRC_DIR",
          severity: "error",
          category: "layout",
          path: normRel,
          message: !noSym(root, rel)
            ? `Symlink rejected in crate root path: ${normRel}`
            : `Crate directory missing or escapes workspace root: ${normRel}`,
          hint: "Ensure crateRoot and workspaceMemberPaths point to real directories inside the workspace.",
        })
      );
    const [tp, br] = [j(dir, "Cargo.toml"), j(dir, "build.rs")];
    const hasBuildRs = ls(br) !== undefined;
    const toml = hasBuildRs ? undefined : readS(root, tp);
    const pt = toml && cs.length > 0 ? pToml(toml, { dev }) : undefined;
    if (typeof pt === "string")
      return vf(
        pt,
        cargoFailureDiag(pt, crateRelJoin(normRel, "Cargo.toml"), undefined)
      );
    const pkgName = pt?.s["package"]?.["name"];
    let nm: OptS;
    if (cs.length === 0) nm = m.crateName;
    else if (typeof pkgName === "string") nm = pkgName;
    if (!toml || !nm || !CRE.test(nm)) {
      if (hasBuildRs)
        return vf(
          rel,
          makeCrateDiagnostic({
            code: "CRATE_DISALLOWED_ENTRY",
            severity: "error",
            category: "layout",
            path: crateRelJoin(normRel, "build.rs"),
            message: `Disallowed build.rs script detected in crate ${normRel}`,
            hint: "Verified no_std crates cannot execute build.rs scripts.",
          })
        );
      return vf(
        rel,
        makeCrateDiagnostic({
          code:
            toml === undefined
              ? "CRATE_MISSING_CARGO_TOML"
              : "CRATE_INVALID_CARGO_TOML",
          severity: "error",
          category: "layout",
          path: crateRelJoin(normRel, "Cargo.toml"),
          message:
            toml === undefined
              ? `Missing or unreadable Cargo.toml in crate ${normRel}`
              : `Invalid [package] name in ${crateRelJoin(normRel, "Cargo.toml")}`,
          hint: "Ensure the crate contains a readable Cargo.toml with a valid lowercase [package] name.",
        })
      );
    }
    const own = cs.length === 0 && sub;
    const pd = own ? pToml(toml, { dev, mixed: dir === root }) : pt;
    cs.push([dir, nm, toml, own && typeof pd === "object" ? pd : pt]);
    if (tp !== wsP) addF(tp, toml);
    if (!sub) continue;
    const hits = pathDeps(root, dir, pd, wd);
    if (bad(hits))
      return vf(
        hits.failure,
        makeCrateDiagnostic({
          code: "CRATE_DEPENDENCY_REJECTED",
          severity: "error",
          category: "manifest",
          path: crateRelJoin(normRel, "Cargo.toml"),
          symbol: hits.failure,
          message: `Path dependency "${hits.failure}" escapes workspace or traverses a symlink`,
          hint: "Keep all local path dependencies inside the workspace root with no symlinked components.",
        })
      );
    const e = grow(q, qd, hits.success);
    if (e !== undefined)
      return vf(
        e,
        makeCrateDiagnostic({
          code: "CRATE_WORKSPACE_INVALID",
          severity: "error",
          category: "manifest",
          path: "Cargo.toml",
          message: "Workspace path-dependency closure exceeds member cap",
          hint: "Reduce the number of retained workspace members in the dependency closure.",
        })
      );
  }
  if (dup(A.map(cs, ([d]) => d)))
    return vf(
      "Duplicate dir",
      makeCrateDiagnostic({
        code: "CRATE_DUPLICATE_ENTRY",
        severity: "error",
        category: "layout",
        message: "Duplicate crate directory resolved in workspace manifest",
        hint: "Remove duplicate entries from crateRoot and workspaceMemberPaths.",
      })
    );
  const rc = cs[0]?.[0] === root;
  const mix = rc && (mems.length > 0 || sub);
  const ws = rc && !mix ? null : wsT;
  const wmx = mix || sub;
  let pw: TT | null = null;
  if (ws !== null) {
    const wt = swp ?? pToml(ws, { ws: true, mixed: wmx, dev, lazy: sub });
    if (typeof wt === "string")
      return vf(wt, cargoFailureDiag(wt, "Cargo.toml", undefined));
    pw = wt;
    const wsec = wt.s["workspace"];
    const rawM = wsec?.["members"];
    const rawX = wsec?.["exclude"];
    let wM: SArr | undefined;
    if (rawM === undefined) wM = [];
    else if (isStrArr(rawM)) wM = rawM;
    let wX: SArr | undefined;
    if (rawX === undefined) wX = [];
    else if (isStrArr(rawX)) wX = rawX;
    const auth = new Set(A.map(cs, ([d]) => d));
    const lst = (xs: SArr) => new Set(A.map(xs, (x) => inW(x) ?? ""));
    const subBad = (l: Set<string>, x: Set<string>) =>
      A.some(cs, ([d]) => (d !== root && !l.has(d)) || x.has(d));
    const strictBad = (xs: SArr) =>
      A.some(xs, (x) => !auth.has(inW(x) ?? "")) ||
      A.some(R.values(wt.d), (d) => "path" in d && !inW(d["path"] ?? ""));
    if (!wM || !wX || (sub ? subBad(lst(wM), lst(wX)) : strictBad(wM)))
      return vf(
        "Workspace",
        makeCrateDiagnostic({
          code: "CRATE_WORKSPACE_INVALID",
          severity: "error",
          category: "manifest",
          path: "Cargo.toml",
          message: sub
            ? "Retained crate is missing from [workspace].members or listed in [workspace].exclude"
            : "Workspace Cargo.toml contains unlisted members or escaping workspace path dependencies",
          hint: sub
            ? "Ensure every retained crate is included in [workspace].members and not excluded."
            : "Pass workspaceSubset: true (or --trim-workspace) or list all workspace members explicitly.",
        })
      );
  }
  for (const [dir, nm, toml, pre] of cs) {
    const crateRel = relP(root, dir) || ".";
    const tomlRel = crateRelJoin(crateRel, "Cargo.toml");
    const ot = A.filter(cs, ([od]) => od !== dir);
    const mkD = (base: string) =>
      A.map(ot, ([od, on]) => ({ name: on, relPath: relP(base, od) }));
    const pc = pre ?? pToml(toml, { mixed: mix && dir === root, dev });
    if (typeof pc === "string")
      return vf(pc, cargoFailureDiag(pc, tomlRel, undefined));
    const tc = validateParsedCargoToml(pc, pw, {
      expectedCrateName: nm,
      expectedEdition: m.edition,
      allowedPathDeps: mkD(dir),
      allowedWorkspacePathDeps: mkD(root),
      allowedExternalDeps: ext,
      allowedFeatures: m.allowedFeatures,
    });
    if (bad(tc))
      return vf(tc.failure, cargoFailureDiag(tc.failure, tomlRel, pc));
    const [libRs, rs]: [string, Array<string>] = [j(dir, "src", "lib.rs"), []];
    const we = walkRs(root, j(dir, "src"), rs, true, mx);
    if (we !== undefined) {
      const isBadSrc = we === "Bad src";
      const isBin = we === "main.rs" || we === "bin";
      const code = isBadSrc
        ? "CRATE_MISSING_SRC_DIR"
        : "CRATE_DISALLOWED_ENTRY";
      const srcPath = isBadSrc
        ? crateRelJoin(crateRel, "src")
        : crateRelJoin(crateRel, `src/${we}`);
      let message = `Disallowed, oversized, or symlinked entry "${we}" under ${crateRelJoin(crateRel, "src")}`;
      if (isBadSrc)
        message = `Missing or symlinked src directory in crate ${crateRel}`;
      else if (isBin)
        message = `Disallowed binary target ${srcPath} in library crate`;
      return vf(
        we,
        makeCrateDiagnostic({
          code,
          severity: "error",
          category: "layout",
          path: srcPath,
          message,
          hint: isBadSrc
            ? "Create a real src/ directory containing lib.rs."
            : "Keep verified library crates free of main.rs, src/bin/, symlinks, and files exceeding maxFileBytes.",
        })
      );
    }
    if (!A.some(rs, (x) => x === libRs))
      return vf(
        nm,
        makeCrateDiagnostic({
          code: "CRATE_MISSING_LIB_RS",
          severity: "error",
          category: "layout",
          path: crateRelJoin(crateRel, "src/lib.rs"),
          symbol: nm,
          message: `Missing crate root ${crateRelJoin(crateRel, "src/lib.rs")} for crate "${nm}"`,
          hint: "Add src/lib.rs with #![no_std] and #![forbid(unsafe_code)].",
        })
      );
    const memo = new Map<string, OptS>();
    const rdR = (x: string): OptS => {
      if (!memo.has(x)) memo.set(x, readS(root, x, mx));
      return memo.get(x);
    };
    const amemo = new Map<string, RustAnalysis | undefined>();
    const anR = (x: string): RustAnalysis | undefined => {
      if (!amemo.has(x)) {
        const raw = rdR(x);
        amemo.set(
          x,
          raw === undefined ? undefined : analyzeRustSource(raw, dev)
        );
      }
      return amemo.get(x);
    };
    const sk = dev ? testSkips(libRs, rs, anR) : () => false;
    if (typeof sk === "string")
      return vf(
        sk,
        makeCrateDiagnostic({
          code: "CRATE_CFG_TEST_MALFORMED",
          severity: "error",
          category: "source",
          path: crateRelJoin(crateRel, "src"),
          symbol: sk,
          message: `Ambiguous or malformed #[cfg(test)] module layout involving "${sk}"`,
          hint: "Avoid duplicate mod declarations or mixing #[cfg(test)] and production references to the same module file.",
        })
      );
    const allowedExternCrates = tc.success.deps;
    for (const x of A.sort(
      A.filter(rs, (y) => !sk(y)),
      Order.String
    )) {
      const fileRel = relP(root, x);
      const src = rdR(x);
      if (src === undefined)
        return vf(
          x,
          makeCrateDiagnostic({
            code: "CRATE_DISALLOWED_ENTRY",
            severity: "error",
            category: "layout",
            path: fileRel,
            message: `Unreadable, symlinked, or oversized Rust source file ${fileRel}`,
            hint: "Ensure all Rust sources are readable regular files within maxFileBytes.",
          })
        );
      const analysis = anR(x);
      const se = validateAnalyzedRustSource({
        src,
        analysis,
        isCrateRoot: x === libRs,
        allowedExternCrates,
        excludeCfgTest: dev,
        allowAlloc: m.allowAlloc,
      });
      if (se) return vf(se, rustSourceFailureDiag(se, fileRel, x === libRs));
      addF(x, src);
      if (dev && analysis?.strippedSrc !== undefined)
        strippedContents.set(fileRel, analysis.strippedSrc);
    }
  }
  const oH = (x: string) => ["Aeneas", ...A.filter(hN, (n) => n !== x)];
  const lS: Array<readonly [string, string, SArr, SArr]> = [
    [sm, b.specModulePath, oH(""), []],
    [pm, b.proofModulePath, [aN, sm, ...oH("")], [aN, sm]],
    ...A.map(hs, (h) => [h.moduleName, h.path, oH(h.moduleName), []] as const),
  ];
  const leanFiles: Array<ValidatedLeanFile> = [];
  const leanContents = new Map<string, string>();
  for (const [moduleName, rel, alw, req] of lS) {
    if (!noSym(root, rel))
      return vf(
        `Symlink: ${rel}`,
        makeCrateDiagnostic({
          code: "CRATE_SYMLINK_REJECTED",
          severity: "error",
          category: "lean-bundle",
          path: rel,
          message: `Symlink rejected in Lean bundle path: ${rel}`,
          hint: "Replace symlinked Lean proof or spec files with regular files inside the workspace.",
        })
      );
    const abs = inW(rel);
    const src = abs ? readS(root, abs) : undefined;
    if (!abs || src === undefined)
      return vf(
        rel,
        makeCrateDiagnostic({
          code: "CRATE_LEAN_BUNDLE_INVALID",
          severity: "error",
          category: "lean-bundle",
          path: rel,
          symbol: moduleName,
          message: `Missing or unreadable Lean bundle file ${rel} for module ${moduleName}`,
          hint: "Ensure specModulePath, proofModulePath, and helperModules point to readable .lean files inside the workspace.",
        })
      );
    const le = vL({ src, allowedImports: new Set(alw), requiredImports: req });
    if (le !== undefined) {
      let leanMsg = `Missing required Lean imports (${A.join(req, ", ")}) in ${rel}`;
      if (le === "Forbidden Lean")
        leanMsg = `Forbidden Lean syntax, axiom, sorry, or metaprogramming construct in ${rel}`;
      else if (le === "Imp")
        leanMsg = `Disallowed Lean import or module header in ${rel}`;
      return vf(
        le,
        makeCrateDiagnostic({
          code: "CRATE_LEAN_BUNDLE_INVALID",
          severity: "error",
          category: "lean-bundle",
          path: rel,
          symbol: moduleName,
          message: leanMsg,
          hint: "Keep Lean bundle files comment-free, sorry-free, and restricted to allowed Aeneas/spec/helper imports.",
        })
      );
    }
    if (req.length > 0 && !hasThm(src, tn))
      return vf(
        tn,
        makeCrateDiagnostic({
          code: "CRATE_LEAN_BUNDLE_INVALID",
          severity: "error",
          category: "lean-bundle",
          path: rel,
          symbol: tn,
          message: `Required equivalence theorem "${tn}" not found in proof module ${rel}`,
          hint: "Declare the theorem matching leanBundle.theoremName inside proofModulePath.",
        })
      );
    const [relativePath, digest] = [relP(root, abs), sha256Digest(src)];
    leanContents.set(relativePath, src);
    leanFiles.push({ moduleName, relativePath, digest });
  }
  const sf = A.sort(files, byK("relativePath"));
  const sl = A.sort(leanFiles, byK("moduleName"));
  const hF = (x: HashedFile) => `${x.relativePath}\0${x.digest}\n`;
  return ok({
    manifest: m,
    files: sf,
    contents,
    ...(dev ? { strippedContents } : {}),
    leanFiles: sl,
    leanContents,
    crateSourceHash: hashL(A.map(sf, hF)),
    leanBundleHash: hashL(A.map(sl, (x) => `${x.moduleName}\0${hF(x)}`)),
    memberPaths: A.sort(
      A.map(cs, ([d]) => relP(root, d)),
      Order.String
    ),
  });
};

export const collectAndValidateRustCrate = (i: {
  readonly workspaceRoot: string;
  readonly manifest: unknown;
  readonly aeneasModuleName: string;
}): Result.Result<ValidatedRustCrate, string> =>
  Result.mapError(
    collectAndValidateRustCrateDetailed(i),
    (err) => err.legacyReason
  );
