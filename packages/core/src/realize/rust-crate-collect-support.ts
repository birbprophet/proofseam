import * as fs from "node:fs";
import { join as j } from "node:path";

import * as A from "effect/Array";
import * as N from "effect/Number";
import * as Order from "effect/Order";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import {
  AllowedCrateFeature,
  AllowedCrateType,
  AllowedNoStdDep,
  RustCrateIdent as Id,
  sha256Digest,
  WellFormedString as W,
} from "../contract/index.ts";
import { lst as ls } from "./proc.ts";
import {
  type CrateValidationFailure,
  dup,
  noB,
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
} from "./rust-diagnostics.ts";
import { resolveInsideWorkspace as inWs } from "./rust-guard.ts";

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
  vf,
} = tOps;

const RK =
  /^(?:as|async|await|break|const|continue|crate|dyn|else|enum|extern|false|fn|for|if|impl|in|let|loop|match|mod|move|mut|pub|ref|return|self|Self|static|struct|super|trait|true|type|unsafe|use|where|while|abstract|become|box|do|final|macro|override|priv|try|typeof|unsized|virtual|yield|gen)$/u;
const LK =
  /^(?:import|prelude|module|public|meta|namespace|end|section|open|variable|universe|def|theorem|lemma|axiom|opaque|structure|class|inductive|instance|where|with|let|in|fun|match|if|then|else|do|by|have|show|from|sorry|admit|unsafe|partial|private|protected|noncomputable|mutual|macro|syntax|elab|notation|infix|infixl|infixr|prefix|postfix|set_option|export|local|scoped|attribute|deriving)$/u;
export const B =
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
export const NON_ASCII = /[^\t\n\r\x20-\x7E]/u;

const noK = (k: RegExp) => (x: string) => !k.test(x);
const mk = (fn: (v: string) => boolean) => W.check(T.makeFilter(fn));
const RP = mk(noUp);
const LP = mk((v) => S.endsWith(".lean")(v) && noB(v));
export const LM = mk((v) => MR.test(v) && A.every(S.split(".")(v), noK(LK)));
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

export type Hashed = { readonly relativePath: string; readonly digest: string };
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

type Fail = CrateValidationFailure;
type Ex = {
  readonly path?: string | undefined;
  readonly symbol?: string | undefined;
  readonly fieldPath?: string | undefined;
  readonly category?: Cat;
};
type CEnt = readonly [string, string, string, TT | undefined];

const fd = (leg: string, code: Code, message: string, ex?: Ex) =>
  vf(leg, codeDiag({ code, message, ...ex }));
const cd = (code: Code, message: string, p?: string, sym?: string) =>
  codeDiag({
    code,
    message,
    ...(p ? { path: p } : {}),
    ...(sym ? { symbol: sym } : {}),
  });

const isAllowedLeanImport = (
  mod: string,
  allowed: ReadonlySet<string>
): boolean => {
  if (!MR.test(mod) || !A.every(S.split(".")(mod), noK(LK))) return false;
  if (allowed.has(mod)) return true;
  return allowed.has("Aeneas") && S.startsWith("Aeneas.")(mod);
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
  if (A.some([...seen], (m) => !isAllowedLeanImport(m, i.allowedImports)))
    return "Imp";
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
    `Disallowed crate reference "${se}" in ${fp}`,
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

export const collectSupportOps = {
  checkDups,
  checkLean,
  collectMembers,
  fd,
  srcDiag,
  walkRs,
};
