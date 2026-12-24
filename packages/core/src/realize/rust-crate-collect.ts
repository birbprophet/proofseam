import * as fs from "node:fs";
import path, { join as j } from "node:path";

import * as A from "effect/Array";
import * as N from "effect/Number";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import {
  AllowedCrateType,
  AllowedNoStdDep,
  AllowedCrateFeature,
  RustCrateIdent as Id,
  sha256Digest,
  WellFormedString as W,
} from "../contract/index.ts";
import { byKey, lst as ls } from "./proc.ts";
import {
  type CrateValidationFailure,
  dup,
  hashL,
  isStrArr,
  noB,
  normC,
  normR,
  noUp,
  type OptS,
  type SArr,
  type TT,
  tOps,
  wsDeps,
} from "./rust-crate-toml.ts";
import {
  codeDiag,
  type CrateDiagnostic as CD,
  type CrateDiagnosticCategory as Cat,
  type CrateDiagnosticCode as Code,
  schemaErrorDiagnostic,
} from "./rust-diagnostics.ts";
import {
  guardOps,
  inspectRustCrateScope,
  resolveInsideWorkspace as inWs,
} from "./rust-guard.ts";
import { analyzeRustAst } from "./rust-syntax.ts";

const { isFailure: bad, succeed: ok } = Res;
const {
  cargoFailureDiag: cDiag,
  crateRelJoin: rJ,
  grow,
  noSym,
  ns,
  pathDeps,
  pToml,
  readS,
  relP,
  subsetWs,
  validateParsedCargoToml: valToml,
  vf,
} = tOps;
const RK =
  /^(?:as|async|await|break|const|continue|crate|dyn|else|enum|extern|false|fn|for|if|impl|in|let|loop|match|mod|move|mut|pub|ref|return|self|Self|static|struct|super|trait|true|type|unsafe|use|where|while|abstract|become|box|do|final|macro|override|priv|try|typeof|unsized|virtual|yield|gen)$/u;
const LK =
  /^(?:import|prelude|module|public|meta|namespace|end|section|open|variable|universe|def|theorem|lemma|axiom|opaque|structure|class|inductive|instance|where|with|let|in|fun|match|if|then|else|do|by|have|show|from|sorry|admit|unsafe|partial|private|protected|noncomputable|mutual|macro|syntax|elab|notation|infix|infixl|infixr|prefix|postfix|set_option|export|local|scoped|attribute|deriving)$/u;
const BB =
  /&\s*raw\s+(?:const|mut)\b|\b(?:unsafe|extern|macro_rules)\b|(?:\b|::\s*)std\s*::|\b(?:include|include_str|include_bytes|env|option_env|asm|global_asm)\s*!/u;
const B =
  /\b(?:path|link|link_name|link_section|export_name|no_mangle|proc_macro|proc_macro_derive|proc_macro_attribute|global_asm|expect|cfg_attr)\b/u;
const BL =
  /(?<!(?:^|[^\w.'])\d+)#|#(?!\d+(?:$|[^\w.']))|--|\/-|["«»]|\b(?:sorry|sorryAx|admit|axiom|opaque|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|trustCompiler|run_cmd|run_elab|run_meta|run_tac|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|notation|notation3|binder_predicate|infix|infixl|infixr|prefix|postfix|local|scoped|instance|export|initialize|builtin_initialize|set_option|extern|implemented_by|init|builtin_init|addDecl|include_str|by_elab|IO|System|FilePath|Lean)\b/u;
const LL =
  /^(?:\s*import\s+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*(?=\s|$))*/u;
const TR =
  /^\s*(?:(namespace)\s+|(?:(?:noncomputable|public|private)\s+)*(section)(?:\s+|$)|(mutual)(?=\s|$)|(end)(?:\s+|$)|(?:protected\s+)?(theorem)\s+)([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)?(?=$|[\s:({[])/u;
const MR = /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/u;
const FR = /^[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*){0,7}$/u;
const SK = /\b(?:namespace|section|mutual|end)\b/u;
const MD = new RegExp(
  `(${String.raw`#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]\s*(?:#\s*\[[^[\]]*\]\s*)*`})?${String.raw`(?:\bpub(?:\s*\([^()]*\))?\s+)?\bmod\s+([A-Za-z_]\w*)\s*`};`,
  "gu"
);
const noK = (k: RegExp) => (x: string) => !k.test(x);
const mk = (fn: (v: string) => boolean) => W.check(T.makeFilter(fn));
const RP = mk(noUp);
const LP = mk((v) => S.endsWith(".lean")(v) && noB(v));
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
  allowedFeatures: T.optionalKey(T.Array(AllowedCrateFeature)),
  allowedCrateTypes: T.optionalKey(T.Array(AllowedCrateType)),
  excludeCfgTest: T.optionalKey(T.Boolean),
  allowAlloc: T.optionalKey(T.Boolean),
  maxFileBytes: T.optionalKey(
    T.Int.check(T.makeFilter(N.between({ minimum: 1, maximum: 2_097_152 })))
  ),
  leanBundle: LeanProofBundleSpec,
});
export type RustCrateManifest = typeof RustCrateManifest.Type;

type Hashed = { readonly relativePath: string; readonly digest: string };
export interface ValidatedCrateFile extends Hashed {
  readonly bytes: number;
}
export interface ValidatedLeanFile extends Hashed {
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

type RA = NonNullable<ReturnType<typeof analyzeRustAst>>;
type Fail = CrateValidationFailure;
type Ex = {
  readonly path?: string | undefined;
  readonly symbol?: string | undefined;
  readonly fieldPath?: string | undefined;
  readonly category?: Cat;
};
const NON_ASCII = /[^\t\n\r\x20-\x7E]/u;
const decM = T.decodeUnknownResult(RustCrateManifest);
const fd = (leg: string, code: Code, message: string, ex?: Ex) =>
  vf(leg, codeDiag({ code, message, ...ex }));
const cd = (code: Code, message: string, p?: string, sym?: string) =>
  codeDiag({
    code,
    message,
    ...(p ? { path: p } : {}),
    ...(sym ? { symbol: sym } : {}),
  });

const valSrc = (
  src: string,
  an: RA | undefined,
  isRoot: boolean,
  ext: SArr,
  dev: boolean,
  al0: boolean
): OptS => {
  if (NON_ASCII.test(src) || !an) return "Bad Rust";
  const s = dev ? an.strippedMask : an.mask;
  if (s === undefined) return "cfg(test)";
  const sb =
    al0 && isRoot ? S.replace(/\bextern\s+crate\s+alloc\s*;/gu, " ")(s) : s;
  const scope = isRoot ? inspectRustCrateScope(src) : undefined;
  if (scope !== undefined && !scope.parseOk) return "Bad Rust";
  const needRoot =
    scope === undefined || (scope.hasNoStd && scope.hasForbidUnsafeCode);
  if (!needRoot || BB.test(sb)) return "Forbidden Rust";
  const al = /\b(?:unsafe_code|warnings)\b|clippy\s*::\s*all\b/u;
  const attr = guardOps.firstBadRustAttr(
    s,
    (a) => B.test(a) || (/\ballow\s*\(/u.test(a) && al.test(a))
  );
  if (attr !== undefined) return attr === "" ? "Bad Rust" : attr;
  const okR = new Set([
    "core",
    "crate",
    "super",
    "self",
    ...A.filter(A.map(ext, normC), (c) => c !== "std"),
  ]);
  if (al0) okR.add("alloc");
  const isMod = (n: string) =>
    !/^(?:std|alloc|test|proc_macro)$/u.test(n) &&
    new RegExp(`(?:^|[^\\w])mod\\s+${n}\\s*[;{]`, "u").test(s);
  for (const m of S.matchAll(/\buse\s+([^;]+);/gu)(s)) {
    const raw = S.trim(m[1] ?? "");
    const lead = S.startsWith("::")(raw);
    let u = lead ? S.trim(S.slice(2)(raw)) : raw;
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
}): OptS => {
  if (NON_ASCII.test(i.src)) return "Bad Rust";
  const dev = i.excludeCfgTest === true;
  const an = analyzeRustAst({ src: i.src, excludeCfgTest: dev });
  return valSrc(
    i.src,
    an,
    i.isCrateRoot,
    i.allowedExternCrates,
    dev,
    i.allowAlloc === true
  );
};

export const validateLeanBundleSource = (i: {
  readonly src: string;
  readonly allowedImports: ReadonlySet<string>;
  readonly requiredImports?: SArr;
}): OptS => {
  if (BL.test(i.src)) return "Forbidden Lean";
  const seen = new Set<string>();
  const lead = LL.exec(i.src)?.[0] ?? "";
  for (const x of S.matchAll(/import\s+(\S+)/gu)(lead)) seen.add(x[1] ?? "");
  const tail = S.slice(lead.length)(i.src);
  if (/^\s*(?:prelude|module|public|meta)\b|\bimport\b/u.test(tail))
    return "Imp";
  if (A.some([...seen], (m) => !i.allowedImports.has(m))) return "Imp";
  return A.every(i.requiredImports ?? [], (r) => seen.has(r)) ? undefined : "M";
};

const hasThm = (src: string, nm: string) => {
  const stk: Array<readonly ["n" | "s", Array<string>]> = [];
  let found = false;
  for (const l of S.split("\n")(src)) {
    const m = TR.exec(l);
    if (!m) {
      if (SK.test(l)) return false;
      continue;
    }
    const [, a, b, u, e, c, d] = m;
    const seg = d ? [...S.split(".")(d)] : [];
    if (
      SK.test(S.slice(m[0].length)(l)) ||
      !A.every(seg, noK(LK)) ||
      ((a || c) && !d)
    )
      return false;
    if (c && d) {
      const full = S.startsWith("_root_.")(d)
        ? S.slice(7)(d)
        : A.join([...A.flatMap(stk, ([k, g]) => (k === "n" ? g : [])), d], ".");
      if (full === nm) found = true;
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
  top: boolean,
  mx: number
): OptS => {
  if (!ns(r, d) || !ls(d)?.isDirectory()) return "Bad src";
  for (const e of A.sort(fs.readdirSync(d), Order.String)) {
    const p = j(d, e);
    const st = ls(p);
    if (
      !st ||
      st.isSymbolicLink() ||
      (top && (e === "main.rs" || (e === "bin" && st.isDirectory())))
    )
      return e;
    if (st.isDirectory()) {
      const y = /^(\.git|target|node_modules)$/u.test(e)
        ? e
        : walkRs(r, p, o, false, mx);
      if (y) return y;
    } else if (!st.isFile() || st.size > mx) return e;
    else if (S.endsWith(".rs")(e)) o.push(p);
  }
  return undefined;
};

const testSkips = (
  lib: string,
  rs: SArr,
  an: (x: string) => RA | undefined
) => {
  const has = new Set(rs);
  const prod = new Set([lib]);
  const q = [lib];
  const skF: Array<string> = [];
  const skD: Array<string> = [];
  for (let fl = q.shift(); fl !== undefined; fl = q.shift()) {
    const s = an(fl)?.mask;
    if (s === undefined) return fl;
    const dir =
      fl === lib || path.basename(fl) === "mod.rs"
        ? path.dirname(fl)
        : S.slice(0, -3)(fl);
    let [d, at] = [0, 0];
    for (const mm of S.matchAll(MD)(s)) {
      const [ix, n] = [mm.index ?? 0, mm[2] ?? ""];
      for (; at < ix; at += 1)
        d += (s[at] === "{" ? 1 : 0) - (s[at] === "}" ? 1 : 0);
      if (d !== 0) continue;
      const [a, b] = [j(dir, `${n}.rs`), j(dir, n, "mod.rs")];
      const cnt = [
        ...S.matchAll(new RegExp(String.raw`\bmod\s+${n}\b`, "gu"))(s),
      ].length;
      if (cnt > 1 || (has.has(a) && has.has(b))) return n;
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

const srcDiag = (se: string, fp: string, root: boolean): CD => {
  if (se === "Bad Rust")
    return cd(
      "CRATE_INVALID_RUST_SYNTAX",
      `Non-ASCII character or unterminated lexical construct in ${fp}`,
      fp
    );
  if (se === "cfg(test)")
    return cd(
      "CRATE_CFG_TEST_MALFORMED",
      `Malformed #[cfg(test)] item boundary in ${fp}`,
      fp
    );
  if (se === "Forbidden Rust") {
    const msg = root
      ? `Crate root ${fp} violates #![no_std], #![forbid(unsafe_code)], or forbidden Rust rules, including raw-pointer borrows`
      : `Forbidden unsafe, extern, std::, macro_rules, raw-pointer borrow, or environment macro in ${fp}`;
    return cd("CRATE_FORBIDDEN_RUST", msg, fp);
  }
  if (B.test(se) || /\ballow\s*\(/u.test(se))
    return cd(
      "CRATE_FORBIDDEN_ATTRIBUTE",
      `Forbidden Rust attribute or lint suppression #[${se}] in ${fp}`,
      fp,
      se
    );
  return cd(
    "CRATE_DISALLOWED_USE",
    `Disallowed use import "${se}" in ${fp}`,
    fp,
    se
  );
};

const checkDups = (m: RustCrateManifest, aN: string) => {
  const b = m.leanBundle;
  const hs = b.helperModules ?? [];
  const ps = [b.specModulePath, b.proofModulePath, ...A.map(hs, (h) => h.path)];
  const hit = A.findFirst(
    [
      [dup(m.targetFunctions), "targetFunctions"],
      [dup(A.map(m.allowedNoStdDeps ?? [], (d) => d.name)), "allowedNoStdDeps"],
      [dup(m.allowedFeatures ?? []), "allowedFeatures"],
      [dup(m.allowedCrateTypes ?? []), "allowedCrateTypes"],
      [dup(m.workspaceMemberPaths ?? []), "workspaceMemberPaths"],
      [
        dup([
          b.specModuleName,
          b.proofModuleName,
          aN,
          ...A.map(hs, (h) => h.moduleName),
        ]),
        "leanBundle.modules",
      ],
      [dup(A.map(ps, normR)), "leanBundle.paths"],
    ] as const,
    ([x]) => x
  );
  return hit._tag === "Some"
    ? fd(
        "Dup",
        "CRATE_DUPLICATE_ENTRY",
        `Duplicate entry or module collision in ${hit.value[1]}`,
        { fieldPath: hit.value[1] }
      )
    : undefined;
};

type CEnt = readonly [string, string, string, TT | undefined];

const collectMembers = (
  root: string,
  m: RustCrateManifest,
  wsT: string | null,
  wsP: string,
  addF: (p: string, s: string) => void
): Res.Result<
  { readonly cs: ReadonlyArray<CEnt>; readonly swp: TT | string | undefined },
  Fail
> => {
  const inW = (p: string) => (noB(p) ? inWs({ root, relPath: p }) : undefined);
  const [sub, dev] = [m.workspaceSubset === true, m.excludeCfgTest === true];
  const cs: Array<CEnt> = [];
  const q = [m.crateRoot, ...(m.workspaceMemberPaths ?? [])];
  const qd = new Set(A.map(q, normR));
  const swp = sub ? subsetWs(wsT, dev) : undefined;
  const wd = wsDeps(swp);
  for (const rel of q) {
    const nRel = normR(rel) || ".";
    const sOk = noSym(root, rel);
    let dir: OptS;
    if (noB(rel) && sOk) dir = normR(rel) === "." ? root : inW(rel);
    if (!dir || !ns(root, dir) || !ls(dir)?.isDirectory())
      return fd(
        rel,
        sOk ? "CRATE_MISSING_SRC_DIR" : "CRATE_SYMLINK_REJECTED",
        sOk
          ? `Crate directory missing or escapes workspace root: ${nRel}`
          : `Symlink rejected in crate root path: ${nRel}`,
        { path: nRel }
      );
    const tp = j(dir, "Cargo.toml");
    const hasB = ls(j(dir, "build.rs")) !== undefined;
    const toml = hasB ? undefined : readS(root, tp);
    const pt = toml && cs.length > 0 ? pToml(toml, { dev }) : undefined;
    if (typeof pt === "string")
      return vf(pt, cDiag(pt, rJ(nRel, "Cargo.toml"), undefined));
    let nm: OptS;
    if (cs.length === 0) nm = m.crateName;
    else if (typeof pt?.s["package"]?.["name"] === "string")
      nm = pt.s["package"]["name"];
    if (!toml || !nm || !T.is(Id)(nm)) {
      if (hasB)
        return fd(
          rel,
          "CRATE_DISALLOWED_ENTRY",
          `Disallowed build.rs script detected in crate ${nRel}`,
          { path: rJ(nRel, "build.rs") }
        );
      const miss = toml === undefined;
      return fd(
        rel,
        miss ? "CRATE_MISSING_CARGO_TOML" : "CRATE_INVALID_CARGO_TOML",
        miss
          ? `Missing or unreadable Cargo.toml in crate ${nRel}`
          : `Invalid [package] name in ${rJ(nRel, "Cargo.toml")}`,
        { category: "layout", path: rJ(nRel, "Cargo.toml") }
      );
    }
    const pd =
      cs.length === 0 && sub ? pToml(toml, { dev, mixed: dir === root }) : pt;
    cs.push([dir, nm, toml, typeof pd === "object" ? pd : pt]);
    if (tp !== wsP) addF(tp, toml);
    if (!sub) continue;
    const hits = pathDeps(root, dir, pd, wd);
    if (bad(hits))
      return fd(
        hits.failure,
        "CRATE_DEPENDENCY_REJECTED",
        `Path dependency "${hits.failure}" escapes workspace or traverses a symlink`,
        { path: rJ(nRel, "Cargo.toml"), symbol: hits.failure }
      );
    const e = grow(q, qd, hits.success);
    if (e !== undefined)
      return fd(
        e,
        "CRATE_WORKSPACE_INVALID",
        "Workspace path-dependency closure exceeds member cap",
        { path: "Cargo.toml" }
      );
  }
  if (dup(A.map(cs, ([d]) => d)))
    return fd(
      "Duplicate dir",
      "CRATE_DUPLICATE_ENTRY",
      "Duplicate crate directory resolved in workspace manifest",
      { category: "layout" }
    );
  return ok({ cs, swp });
};

const checkLean = (
  root: string,
  m: RustCrateManifest,
  aN: string
): Res.Result<
  {
    readonly leanFiles: ReadonlyArray<ValidatedLeanFile>;
    readonly leanContents: ReadonlyMap<string, string>;
  },
  Fail
> => {
  const b = m.leanBundle;
  const hs = b.helperModules ?? [];
  const hN = A.map(hs, (h) => h.moduleName);
  const oH = (x: string) => ["Aeneas", ...A.filter(hN, (n) => n !== x)];
  const inW = (p: string) => (noB(p) ? inWs({ root, relPath: p }) : undefined);
  const specs: Array<readonly [string, string, SArr, SArr]> = [
    [b.specModuleName, b.specModulePath, oH(""), []],
    [
      b.proofModuleName,
      b.proofModulePath,
      [aN, b.specModuleName, ...oH("")],
      [aN, b.specModuleName],
    ],
    ...A.map(hs, (h) => [h.moduleName, h.path, oH(h.moduleName), []] as const),
  ];
  const leanFiles: Array<ValidatedLeanFile> = [];
  const leanContents = new Map<string, string>();
  for (const [mod, rel, alw, req] of specs) {
    if (!noSym(root, rel))
      return fd(
        `Symlink: ${rel}`,
        "CRATE_SYMLINK_REJECTED",
        `Symlink rejected in Lean bundle path: ${rel}`,
        { category: "lean-bundle", path: rel }
      );
    const abs = inW(rel);
    const src = abs ? readS(root, abs) : undefined;
    if (!abs || src === undefined)
      return fd(
        rel,
        "CRATE_LEAN_BUNDLE_INVALID",
        `Missing or unreadable Lean bundle file ${rel} for module ${mod}`,
        { path: rel, symbol: mod }
      );
    const le = validateLeanBundleSource({
      src,
      allowedImports: new Set(alw),
      requiredImports: req,
    });
    if (le !== undefined) {
      let msg = `Missing required Lean imports (${A.join(req, ", ")}) in ${rel}`;
      if (le === "Forbidden Lean")
        msg = `Forbidden Lean syntax, axiom, sorry, or metaprogramming construct in ${rel}`;
      else if (le === "Imp")
        msg = `Disallowed Lean import or module header in ${rel}`;
      return fd(le, "CRATE_LEAN_BUNDLE_INVALID", msg, {
        path: rel,
        symbol: mod,
      });
    }
    if (req.length > 0 && !hasThm(src, b.theoremName))
      return fd(
        b.theoremName,
        "CRATE_LEAN_BUNDLE_INVALID",
        `Required equivalence theorem "${b.theoremName}" not found in proof module ${rel}`,
        { path: rel, symbol: b.theoremName }
      );
    const rp = relP(root, abs);
    leanContents.set(rp, src);
    leanFiles.push({
      moduleName: mod,
      relativePath: rp,
      digest: sha256Digest(src),
    });
  }
  return ok({ leanFiles, leanContents });
};

export const collectAndValidateRustCrateDetailed = (i: {
  readonly workspaceRoot: string;
  readonly manifest: unknown;
  readonly aeneasModuleName: string;
}): Res.Result<ValidatedRustCrate, Fail> => {
  const dec = decM(i.manifest, { onExcessProperty: "error" });
  if (bad(dec))
    return vf(
      "Bad manifest",
      schemaErrorDiagnostic({
        code: "CRATE_INVALID_MANIFEST",
        prefix: "Invalid crate manifest",
        error: dec.failure,
      }).diagnostic
    );
  const aN = i.aeneasModuleName;
  if (bad(T.decodeResult(LM)(aN)))
    return fd(
      "Bad manifest",
      "CRATE_INVALID_MANIFEST",
      `Invalid Lean module identifier for aeneasModuleName: "${aN}"`,
      { category: "schema", fieldPath: "aeneasModuleName", symbol: aN }
    );
  const m = dec.success;
  const dupErr = checkDups(m, aN);
  if (dupErr) return dupErr;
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
    const bp = wsT === undefined ? "Cargo.toml" : "Cargo.lock";
    return fd(
      "Cargo",
      "CRATE_INVALID_CARGO_TOML",
      `Root ${bp} is unreadable, oversized, or a symlink`,
      { category: "layout", path: bp }
    );
  }
  if (wsT !== null) addF(wsP, wsT);
  if (lkT !== null) addF(lkP, lkT);
  const [sub, dev, mx] = [
    m.workspaceSubset === true,
    m.excludeCfgTest === true,
    m.maxFileBytes ?? 262_144,
  ];
  const col = collectMembers(root, m, wsT, wsP, addF);
  if (bad(col)) return Res.fail(col.failure);
  const { cs, swp } = col.success;
  const mix =
    cs[0]?.[0] === root && ((m.workspaceMemberPaths ?? []).length > 0 || sub);
  const ws = cs[0]?.[0] === root && !mix ? null : wsT;
  let pw: TT | null = null;
  if (ws !== null) {
    const wt =
      swp ?? pToml(ws, { ws: true, mixed: mix || sub, dev, lazy: sub });
    if (typeof wt === "string")
      return vf(wt, cDiag(wt, "Cargo.toml", undefined));
    pw = wt;
    const sec = wt.s["workspace"];
    const optArr = (v: unknown) => {
      if (v === undefined) return [];
      return isStrArr(v) ? v : undefined;
    };
    const [wM, wX] = [optArr(sec?.["members"]), optArr(sec?.["exclude"])];
    const auth = new Set(A.map(cs, ([d]) => d));
    const lsSet = (xs: SArr) => new Set(A.map(xs, (x) => inW(x) ?? ""));
    let wsBad = !wM || !wX;
    if (!wsBad && wM && wX) {
      if (sub) {
        const [mS, xS] = [lsSet(wM), lsSet(wX)];
        wsBad = A.some(cs, ([d]) => (d !== root && !mS.has(d)) || xS.has(d));
      } else
        wsBad =
          A.some(wM, (x) => !auth.has(inW(x) ?? "")) ||
          A.some(R.values(wt.d), (d) => "path" in d && !inW(d["path"] ?? ""));
    }
    if (wsBad)
      return fd(
        "Workspace",
        "CRATE_WORKSPACE_INVALID",
        sub
          ? "Retained crate is missing from [workspace].members or listed in [workspace].exclude"
          : "Workspace Cargo.toml contains unlisted members or escaping workspace path dependencies",
        { path: "Cargo.toml" }
      );
  }
  const stripped = new Map<string, string>();
  for (const [dir, nm, toml, pre] of cs) {
    const cr = relP(root, dir) || ".";
    const tr = rJ(cr, "Cargo.toml");
    const ot = A.filter(cs, ([od]) => od !== dir);
    const mkD = (base: string) =>
      A.map(ot, ([od, on, , op]) => ({
        name: on,
        relPath: relP(base, od),
        features: R.keys(op?.s["features"] ?? {}),
      }));
    const pc = pre ?? pToml(toml, { mixed: mix && dir === root, dev });
    if (typeof pc === "string") return vf(pc, cDiag(pc, tr, undefined));
    const tc = valToml(pc, pw, {
      expectedCrateName: nm,
      expectedEdition: m.edition,
      allowedPathDeps: mkD(dir),
      allowedWorkspacePathDeps: mkD(root),
      allowedExternalDeps: m.allowedNoStdDeps ?? [],
      allowedFeatures: m.allowedFeatures,
      allowedCrateTypes: m.allowedCrateTypes,
    });
    if (bad(tc)) return vf(tc.failure, cDiag(tc.failure, tr, pc));
    const libRs = j(dir, "src", "lib.rs");
    const rs: Array<string> = [];
    const we = walkRs(root, j(dir, "src"), rs, true, mx);
    if (we !== undefined) {
      const badS = we === "Bad src";
      const sp = rJ(cr, badS ? "src" : `src/${we}`);
      let msg = `Disallowed, oversized, or symlinked entry "${we}" under ${rJ(cr, "src")}`;
      if (badS) msg = `Missing or symlinked src directory in crate ${cr}`;
      else if (we === "main.rs" || we === "bin")
        msg = `Disallowed binary target ${sp} in library crate`;
      return fd(
        we,
        badS ? "CRATE_MISSING_SRC_DIR" : "CRATE_DISALLOWED_ENTRY",
        msg,
        { path: sp }
      );
    }
    if (!A.contains(rs, libRs))
      return fd(
        nm,
        "CRATE_MISSING_LIB_RS",
        `Missing crate root ${rJ(cr, "src/lib.rs")} for crate "${nm}"`,
        { path: rJ(cr, "src/lib.rs"), symbol: nm }
      );
    const memo = new Map<string, OptS>();
    const amemo = new Map<string, RA | undefined>();
    const rdR = (x: string) =>
      memo.has(x) ? memo.get(x) : memo.set(x, readS(root, x, mx)).get(x);
    const anR = (x: string) => {
      if (!amemo.has(x)) {
        const raw = rdR(x);
        amemo.set(
          x,
          raw === undefined
            ? undefined
            : analyzeRustAst({ src: raw, excludeCfgTest: dev })
        );
      }
      return amemo.get(x);
    };
    const sk = dev ? testSkips(libRs, rs, anR) : () => false;
    if (typeof sk === "string")
      return fd(
        sk,
        "CRATE_CFG_TEST_MALFORMED",
        `Ambiguous or malformed #[cfg(test)] module layout involving "${sk}"`,
        { path: rJ(cr, "src"), symbol: sk }
      );
    for (const x of A.sort(
      A.filter(rs, (y) => !sk(y)),
      Order.String
    )) {
      const [fr, src] = [relP(root, x), rdR(x)];
      if (src === undefined)
        return fd(
          x,
          "CRATE_DISALLOWED_ENTRY",
          `Unreadable, symlinked, or oversized Rust source file ${fr}`,
          { path: fr }
        );
      const an = anR(x);
      const se = valSrc(
        src,
        an,
        x === libRs,
        tc.success.deps,
        dev,
        m.allowAlloc === true
      );
      if (se) return vf(se, srcDiag(se, fr, x === libRs));
      addF(x, src);
      if (dev && an?.strippedSrc !== undefined)
        stripped.set(fr, an.strippedSrc);
    }
  }
  const lean = checkLean(root, m, aN);
  if (bad(lean)) return Res.fail(lean.failure);
  const [sf, sl] = [
    A.sort(files, byKey("relativePath")),
    A.sort(lean.success.leanFiles, byKey("moduleName")),
  ];
  const hF = (x: Hashed) => `${x.relativePath}\0${x.digest}\n`;
  return ok({
    manifest: m,
    files: sf,
    contents,
    ...(dev ? { strippedContents: stripped } : {}),
    leanFiles: sl,
    leanContents: lean.success.leanContents,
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
}): Res.Result<ValidatedRustCrate, string> =>
  Res.mapError(collectAndValidateRustCrateDetailed(i), (e) => e.legacyReason);
