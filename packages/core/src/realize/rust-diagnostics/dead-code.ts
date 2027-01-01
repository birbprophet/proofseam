import * as A from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import type { CrateScope, CrateScopeFile } from "../rust-crate.ts";
import {
  isTestAttribute,
  maskRustSource as mask,
  type RustNode,
  unrawIdent as unraw,
  withRustTree,
} from "../rust-syntax.ts";
import {
  codeDiag,
  type CrateDiagnostic,
  type CrateDiagnosticCode,
  type CrateDiagnosticVisibility,
  sortCrateDiagnostics,
} from "./schema.ts";

type Code = CrateDiagnosticCode;
type Vis = CrateDiagnosticVisibility;

const ID_RE = /^(?:r#)?[A-Za-z_][A-Za-z0-9_]*$/u;
const ID_N = new Set([
  "identifier",
  "type_identifier",
  "field_identifier",
  "shorthand_field_identifier",
]);
const SKIP_N = new Set([
  "line_comment",
  "block_comment",
  "string_literal",
  "raw_string_literal",
  "char_literal",
]);
const TRIV_N = new Set([
  "line_comment",
  "block_comment",
  "inner_attribute_item",
]);
const ids = (n: RustNode, fn: (id: string) => void): void => {
  if (ID_N.has(n.type)) return fn(unraw(n.text));
  for (const c of n.namedChildren) ids(c, fn);
};
const visOf = (n: RustNode): Vis => {
  const v = Option.getOrUndefined(
    A.findFirst(n.namedChildren, (c) => c.type === "visibility_modifier")
  );
  if (!v) return "private";
  const t = Str.trim(v.text);
  if (t === "pub") return "pub";
  const k = Str.trim(/^pub\s*\(\s*([\s\S]*?)\s*\)$/u.exec(t)?.[1] ?? "");
  if (k === "super") return "pub(super)";
  if (k === "self") return "private";
  return Str.startsWith("in ")(k) || k === "in" ? "pub(in)" : "pub(crate)";
};
const useIds = (
  n: RustNode,
  out: Array<string>,
  onGlob: (m: string) => void
): void => {
  if (n.type === "identifier") out.push(unraw(n.text));
  else if (n.type === "scoped_identifier") {
    const nm = n.childForFieldName("name");
    if (nm) out.push(unraw(nm.text));
  } else if (n.type === "use_as_clause" || n.type === "scoped_use_list") {
    const s = n.childForFieldName(n.type === "use_as_clause" ? "path" : "list");
    if (s) useIds(s, out, onGlob);
  } else if (n.type === "use_wildcard") {
    let last: string | undefined;
    if (n.namedChildren[0]) ids(n.namedChildren[0], (id) => (last = id));
    if (last !== undefined) onGlob(last);
  } else if (n.type === "use_list")
    for (const c of n.namedChildren) useIds(c, out, onGlob);
};

type Ctx = "root" | "mod" | "impl" | "trait-impl" | "trait" | "other";
type SFn = {
  readonly id: string;
  readonly shortName: string;
  readonly filePath: string;
  readonly modId: string;
  readonly vis: Vis;
  readonly ctx: Ctx;
  readonly isTest: boolean;
  readonly body: ReadonlySet<string>;
};
type SMod = {
  readonly modId: string;
  readonly name: string;
  readonly filePath: string;
  readonly vis: Vis;
  readonly isTest: boolean;
};
type PUse = {
  readonly parent: string;
  readonly idents: ReadonlyArray<string>;
  readonly glob: string | undefined;
};
type Ref = { readonly modId: string; readonly ident: string };
type SA = ReadonlyArray<string>;

const scanFile = (file: CrateScopeFile) =>
  withRustTree({
    src: file.code,
    fn: (tree) => {
      const fns: Array<SFn> = [];
      const mods: Array<SMod> = [];
      const uses: Array<PUse> = [];
      const refs: Array<Ref> = [];
      const rootMod = A.join(file.module, "::");
      const addRef = (n: RustNode) =>
        ids(n, (ident) => refs.push({ modId: rootMod, ident }));
      const kids = (n: RustNode, sg: SA, ctx: Ctx, ts: boolean, fn = false) => {
        let pend = false;
        for (const c of n.namedChildren) {
          if (TRIV_N.has(c.type)) continue;
          if (c.type === "attribute_item") {
            if (isTestAttribute(c)) pend = true;
            continue;
          }
          walk(c, sg, ctx, ts || pend, fn);
          pend = false;
        }
      };
      const walk = (n: RustNode, sg: SA, ctx: Ctx, ts: boolean, fn = false) => {
        const ty = n.type;
        if (ty === "use_declaration") {
          const okC = ctx === "root" || ctx === "mod";
          const arg = okC ? n.childForFieldName("argument") : null;
          if (arg && visOf(n) === "pub") {
            const out: Array<string> = [];
            let glob: string | undefined;
            useIds(arg, out, (g) => (glob = g));
            uses.push({ parent: A.join(sg, "::"), idents: out, glob });
          }
          return;
        }
        if (ty === "mod_item") {
          const nmN = n.childForFieldName("name");
          if (!nmN) return;
          const nm = unraw(nmN.text);
          const next = [...sg, nm];
          mods.push({
            modId: A.join(next, "::"),
            name: nm,
            filePath: file.path,
            vis: visOf(n),
            isTest: ts,
          });
          const body = n.childForFieldName("body");
          if (body) kids(body, next, "mod", ts, fn);
          return;
        }
        if (ty === "impl_item" || ty === "trait_item") {
          const body = n.childForFieldName("body");
          if (!fn)
            for (const c of n.namedChildren) if (c.id !== body?.id) addRef(c);
          let nc: Ctx = "impl";
          if (ty === "trait_item") nc = "trait";
          else if (n.childForFieldName("trait")) nc = "trait-impl";
          if (body) kids(body, sg, nc, ts, fn);
          return;
        }
        if (ty === "function_item" || ty === "function_signature_item") {
          const nmN = n.childForFieldName("name");
          if (!nmN) return;
          const nm = unraw(nmN.text);
          let pfx: SA = [];
          if (ctx === "impl" || ctx === "trait-impl") pfx = ["impl"];
          else if (ctx === "trait") pfx = ["trait"];
          else if (ctx === "other") pfx = ["nested"];
          const body = n.childForFieldName("body");
          if (!fn)
            for (const c of n.namedChildren)
              if (c.id !== body?.id && c.id !== nmN.id) addRef(c);
          const bs = new Set<string>();
          if (body) {
            ids(body, (id) => {
              if (id !== nm) bs.add(id);
            });
            kids(body, sg, "other", ts, true);
          }
          const modId = A.join(sg, "::");
          fns.push({
            id: A.join([...sg, ...pfx, nm], "::"),
            shortName: nm,
            filePath: file.path,
            modId,
            vis: visOf(n),
            ctx,
            isTest: ts,
            body: bs,
          });
          return;
        }
        if (SKIP_N.has(ty)) return;
        if (ID_N.has(ty)) {
          if (!fn) refs.push({ modId: rootMod, ident: unraw(n.text) });
          return;
        }
        if (ty === "attribute_item" || ty === "inner_attribute_item") {
          if (!fn) addRef(n);
          return;
        }
        kids(n, sg, "other", ts, fn);
      };
      kids(tree.rootNode, file.module, "root", false);
      return { fns, mods, uses, refs };
    },
  });

const testIdentsOf = (files: ReadonlyArray<CrateScopeFile>) => {
  const out = new Set<string>();
  const tok = /r#[A-Za-z_][A-Za-z0-9_]*|[A-Za-z_][A-Za-z0-9_]*/gu;
  for (const f of files) {
    if (f.source === f.code) continue;
    const ms = mask({ src: f.source, allowErrors: true }) ?? f.source;
    const mc = mask({ src: f.code, allowErrors: true }) ?? f.code;
    const len = Math.min(ms.length, mc.length);
    const ch: Array<string> = [];
    for (let i = 0; i < len; i += 1)
      ch.push(ms[i] !== mc[i] && mc[i] === " " ? (ms[i] ?? " ") : " ");
    if (ms.length > len) ch.push(Str.slice(len)(ms));
    for (const m of Str.matchAll(tok)(A.join(ch, "")))
      if (ID_RE.test(m[0])) out.add(unraw(m[0]));
  }
  return out;
};

export interface DeadCodeAnalysisInput {
  readonly scope: CrateScope;
  readonly targetFunctions?: ReadonlyArray<string> | undefined;
  readonly excludeCfgTest?: boolean | undefined;
}

export const analyzeCrateDeadCode = (
  i: DeadCodeAnalysisInput
): ReadonlyArray<CrateDiagnostic> => {
  const [fns, mods, uses, refs]: [
    Array<SFn>,
    Array<SMod>,
    Array<PUse>,
    Array<Ref>,
  ] = [[], [], [], []];
  for (const f of i.scope.files) {
    const s = scanFile(f);
    fns.push(...s.fns);
    mods.push(...s.mods);
    uses.push(...s.uses);
    refs.push(...s.refs);
  }
  const modMap = new Map(A.map(mods, (m) => [m.modId, m] as const));
  const roots = new Set(A.map(i.scope.owners, (o) => A.join(o.prefix, "::")));
  const modPub = (id: string): boolean => {
    if (roots.has(id) || id === "") return true;
    const ps = Str.split("::")(id);
    for (let k = 1; k <= ps.length; k += 1) {
      const c = A.join(ps.slice(0, k), "::");
      const d = roots.has(c) ? undefined : modMap.get(c);
      if (d && d.vis !== "pub") return false;
    }
    return true;
  };
  const rxId = new Set<string>();
  const rxGl = new Set<string>();
  for (const u of uses) {
    if (!modPub(u.parent)) continue;
    for (const id of u.idents) rxId.add(id);
    if (u.glob !== undefined) {
      rxGl.add(u.parent === "" ? u.glob : `${u.parent}::${u.glob}`);
      rxGl.add(u.glob);
    }
  }
  const isExp = (fn: SFn) =>
    fn.ctx === "trait" ||
    fn.ctx === "trait-impl" ||
    (fn.ctx !== "other" &&
      fn.vis === "pub" &&
      (modPub(fn.modId) ||
        rxId.has(fn.shortName) ||
        rxGl.has(fn.modId) ||
        A.some(Str.split("::")(fn.modId), (s) => rxGl.has(s))));
  const byShort = new Map<string, Array<SFn>>();
  for (const fn of fns) {
    const a = byShort.get(fn.shortName) ?? [];
    a.push(fn);
    byShort.set(fn.shortName, a);
  }
  const live = new Set<string>();
  const q: Array<SFn> = [];
  const mark = (fn: SFn) => {
    if (!live.has(fn.id)) {
      live.add(fn.id);
      q.push(fn);
    }
  };
  for (const fn of fns) if (isExp(fn) || fn.isTest) mark(fn);
  for (const r of refs)
    if (modPub(r.modId)) for (const fn of byShort.get(r.ident) ?? []) mark(fn);
  for (let c = q.shift(); c; c = q.shift())
    for (const id of c.body) for (const t of byShort.get(id) ?? []) mark(t);

  const testIds = testIdentsOf(i.scope.files);
  const excl = i.excludeCfgTest === true;
  const diags: Array<CrateDiagnostic> = [];
  const w = (
    code: Code,
    path: string,
    symbol: string,
    visibility: Vis,
    context: string,
    message: string
  ) =>
    diags.push(
      codeDiag({
        code,
        severity: "warning",
        path,
        symbol,
        visibility,
        context,
        message,
      })
    );
  for (const fn of fns) {
    if (fn.isTest || fn.ctx === "trait" || fn.ctx === "trait-impl") continue;
    if (live.has(fn.id)) continue;
    const tOnly = excl && testIds.has(fn.shortName);
    const code = tOnly
      ? "CRATE_DEAD_CODE_TEST_ONLY_HELPER"
      : "CRATE_DEAD_CODE_UNUSED_HELPER";
    const ctx = tOnly ? "test-only-caller" : "unused-internal-helper";
    const msg = tOnly
      ? `Internal helper ${fn.id} (${fn.vis}) in ${fn.filePath} is only referenced inside #[cfg(test)]`
      : `Unused internal helper ${fn.id} (${fn.vis}) in ${fn.filePath} triggers dead_code`;
    w(code, fn.filePath, fn.id, fn.vis, ctx, msg);
  }
  for (const m of mods) {
    if (m.isTest || m.vis === "pub") continue;
    const inM = (id: string) =>
      id === m.modId || Str.startsWith(`${m.modId}::`)(id);
    const mFns = A.filter(fns, (fn) => inM(fn.modId));
    const used =
      A.some(mFns, (fn) => live.has(fn.id)) ||
      rxId.has(m.name) ||
      rxGl.has(m.modId) ||
      rxGl.has(m.name) ||
      A.some(fns, (f) => live.has(f.id) && !inM(f.modId) && f.body.has(m.name));
    if (used) continue;
    const tOnly =
      excl &&
      (testIds.has(m.name) || A.some(mFns, (f) => testIds.has(f.shortName)));
    const ctx = tOnly ? "test-only-caller" : "unused-internal-module";
    const msg = tOnly
      ? `Internal module ${m.modId} (${m.vis}) in ${m.filePath} is only used by #[cfg(test)]`
      : `Unused ${m.vis} module ${m.modId} in ${m.filePath} has no live callers`;
    w("CRATE_DEAD_CODE_INTERNAL_MODULE", m.filePath, m.modId, m.vis, ctx, msg);
  }
  const byId = new Map(A.map(fns, (fn) => [fn.id, fn] as const));
  for (const tid of A.sort(A.dedupe(i.targetFunctions ?? []), Order.String)) {
    const fn = byId.get(tid);
    if (!fn || isExp(fn)) continue;
    const mp = modPub(fn.modId);
    const ctx = mp ? "non-public-function" : "non-public-module";
    const msg = mp
      ? `Target function ${fn.id} has ${fn.vis} visibility in ${fn.filePath}`
      : `Target function ${fn.id} in ${fn.filePath} resides in non-public module ${fn.modId}`;
    w("CRATE_NON_PUBLIC_TARGET", fn.filePath, fn.id, fn.vis, ctx, msg);
  }
  return sortCrateDiagnostics(diags);
};
