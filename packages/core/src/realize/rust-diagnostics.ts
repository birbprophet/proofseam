import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import type { CrateScope, CrateScopeFile } from "./rust-crate.ts";
import {
  extractSchemaIssueFieldPath as errPath,
  formatSchemaIssueSummary as errSum,
} from "./rust-spec.ts";
import {
  isTestAttribute,
  maskRustSource as mask,
  type RustNode,
  unrawIdent as unraw,
  withRustTree,
} from "./rust-syntax.ts";

export const CrateDiagnosticSeverity = S.Literals(["error", "warning"]);
export type CrateDiagnosticSeverity = typeof CrateDiagnosticSeverity.Type;
export const CrateDiagnosticCategory = S.Literals([
  "schema",
  "layout",
  "manifest",
  "source",
  "coverage",
  "dead-code",
  "lean-bundle",
  "toolchain",
  "replay",
  "vectors",
  "wasm",
]);
export type CrateDiagnosticCategory = typeof CrateDiagnosticCategory.Type;
export const CrateDiagnosticVisibility = S.Literals([
  "pub",
  "pub(crate)",
  "pub(super)",
  "pub(in)",
  "private",
]);
export type CrateDiagnosticVisibility = typeof CrateDiagnosticVisibility.Type;
export const CrateDiagnosticCode = S.Literals([
  "CRATE_INVALID_REQUEST",
  "CRATE_INVALID_MANIFEST",
  "CRATE_INVALID_SIGNATURE",
  "CRATE_INVALID_VECTOR",
  "CRATE_DUPLICATE_ENTRY",
  "CRATE_SIGNATURE_TARGET_MISMATCH",
  "CRATE_MISSING_CARGO_TOML",
  "CRATE_MISSING_SRC_DIR",
  "CRATE_MISSING_LIB_RS",
  "CRATE_INVALID_CARGO_TOML",
  "CRATE_WORKSPACE_INVALID",
  "CRATE_WORKSPACE_TRIM_REFUSED",
  "CRATE_SYMLINK_REJECTED",
  "CRATE_PATH_ESCAPE",
  "CRATE_BUDGET_EXCEEDED",
  "CRATE_DISALLOWED_ENTRY",
  "CRATE_DEPENDENCY_REJECTED",
  "CRATE_FEATURE_REJECTED",
  "CRATE_FORBIDDEN_RUST",
  "CRATE_INVALID_RUST_SYNTAX",
  "CRATE_CFG_TEST_MALFORMED",
  "CRATE_DISALLOWED_USE",
  "CRATE_FORBIDDEN_ATTRIBUTE",
  "CRATE_CROSS_OWNER_COLLISION",
  "CRATE_NO_TARGET_FUNCTION",
  "CRATE_MISSING_TARGET_FUNCTION",
  "CRATE_UNCOVERED_FUNCTION",
  "CRATE_UNOWNED_TARGET_FUNCTION",
  "CRATE_DEAD_CODE_UNUSED_HELPER",
  "CRATE_DEAD_CODE_TEST_ONLY_HELPER",
  "CRATE_DEAD_CODE_INTERNAL_MODULE",
  "CRATE_NON_PUBLIC_TARGET",
  "CRATE_CLIPPY_DEAD_CODE",
  "CRATE_LEAN_BUNDLE_INVALID",
  "CRATE_LEAN_DEPENDENCY_CYCLE",
  "CRATE_TOOLCHAIN_UNAVAILABLE",
  "CRATE_TOOLCHAIN_PROVENANCE_DRIFT",
  "CRATE_REPLAY_FAILED",
  "CRATE_VECTOR_DISAGREEMENT",
  "CRATE_WASM_CHECK_FAILED",
]);
export type CrateDiagnosticCode = typeof CrateDiagnosticCode.Type;

export const CrateDiagnostic = S.Struct({
  code: CrateDiagnosticCode,
  severity: CrateDiagnosticSeverity,
  category: CrateDiagnosticCategory,
  message: C.WellFormedString,
  path: S.optionalKey(C.WellFormedString),
  symbol: S.optionalKey(C.WellFormedString),
  fieldPath: S.optionalKey(C.WellFormedString),
  visibility: S.optionalKey(CrateDiagnosticVisibility),
  context: S.optionalKey(C.WellFormedString),
  hint: S.optionalKey(C.WellFormedString),
});
export type CrateDiagnostic = typeof CrateDiagnostic.Type;

type Cat = CrateDiagnosticCategory;
type Code = CrateDiagnosticCode;
type Vis = CrateDiagnosticVisibility;
const META: Record<Code, readonly [Cat, string]> = {
  CRATE_INVALID_REQUEST: ["schema", "Fix the schema field at fieldPath."],
  CRATE_INVALID_MANIFEST: ["schema", "Inspect layout, Cargo.toml, and source."],
  CRATE_INVALID_SIGNATURE: ["schema", "Fix signature params/returnType."],
  CRATE_INVALID_VECTOR: ["vectors", "Match vector args to signature."],
  CRATE_DUPLICATE_ENTRY: ["manifest", "Deduplicate target/dep/module entries."],
  CRATE_SIGNATURE_TARGET_MISMATCH: [
    "schema",
    "Match signatures to targetFunctions 1-to-1.",
  ],
  CRATE_MISSING_CARGO_TOML: ["layout", "Add a valid Cargo.toml manifest."],
  CRATE_MISSING_SRC_DIR: ["layout", "Create src/ containing lib.rs."],
  CRATE_MISSING_LIB_RS: ["layout", "Add #![no_std] src/lib.rs."],
  CRATE_INVALID_CARGO_TOML: ["manifest", "Use valid [package]/[lib] metadata."],
  CRATE_WORKSPACE_INVALID: ["manifest", "Include retained crates in members."],
  CRATE_WORKSPACE_TRIM_REFUSED: [
    "manifest",
    "Use standard [workspace] members array syntax.",
  ],
  CRATE_SYMLINK_REJECTED: ["layout", "Replace symlinks with real entries."],
  CRATE_PATH_ESCAPE: ["layout", "Keep paths inside workspace root."],
  CRATE_BUDGET_EXCEEDED: ["layout", "Reduce crate size or raise bounds."],
  CRATE_DISALLOWED_ENTRY: [
    "layout",
    "Remove build.rs, bins, symlinks, oversize files.",
  ],
  CRATE_DEPENDENCY_REJECTED: [
    "manifest",
    "Pin no_std deps with =X.Y.Z or workspace paths.",
  ],
  CRATE_FEATURE_REJECTED: ["manifest", "Allowlist feature in allowedFeatures."],
  CRATE_FORBIDDEN_RUST: [
    "source",
    "Keep #![no_std], #![forbid(unsafe_code)], no std/extern.",
  ],
  CRATE_INVALID_RUST_SYNTAX: [
    "source",
    "Use ASCII and closed strings/comments.",
  ],
  CRATE_CFG_TEST_MALFORMED: [
    "source",
    "Attach #[cfg(test)] to balanced items.",
  ],
  CRATE_DISALLOWED_USE: ["source", "Import only core, local, or allowed mods."],
  CRATE_FORBIDDEN_ATTRIBUTE: [
    "source",
    "Remove lint escapes, cfg_attr, FFI attrs.",
  ],
  CRATE_CROSS_OWNER_COLLISION: ["coverage", "Rename colliding module/crate."],
  CRATE_NO_TARGET_FUNCTION: ["coverage", "Expose a non-generic free fn."],
  CRATE_MISSING_TARGET_FUNCTION: [
    "coverage",
    "Check qualified module::fn target path.",
  ],
  CRATE_UNCOVERED_FUNCTION: [
    "coverage",
    "Cover target or use disclose policy.",
  ],
  CRATE_UNOWNED_TARGET_FUNCTION: [
    "coverage",
    "Ensure target belongs to retained crate.",
  ],
  CRATE_DEAD_CODE_UNUSED_HELPER: [
    "dead-code",
    "Remove, call, or expose unused helper.",
  ],
  CRATE_DEAD_CODE_TEST_ONLY_HELPER: [
    "dead-code",
    "Gate with #[cfg(test)], expose, or remove.",
  ],
  CRATE_DEAD_CODE_INTERNAL_MODULE: [
    "dead-code",
    "Remove, gate, or pub-use unused module.",
  ],
  CRATE_NON_PUBLIC_TARGET: [
    "dead-code",
    "Export target and enclosing mods as pub.",
  ],
  CRATE_CLIPPY_DEAD_CODE: [
    "dead-code",
    "Remove/gate/expose item; no allow(dead_code).",
  ],
  CRATE_LEAN_BUNDLE_INVALID: [
    "lean-bundle",
    "Keep Lean clean and imports allowed.",
  ],
  CRATE_LEAN_DEPENDENCY_CYCLE: ["lean-bundle", "Break cyclic Lean imports."],
  CRATE_TOOLCHAIN_UNAVAILABLE: [
    "toolchain",
    "Install pinned Lean, cargo, Charon, Aeneas.",
  ],
  CRATE_TOOLCHAIN_PROVENANCE_DRIFT: [
    "toolchain",
    "Re-provision matching pinned toolchain.",
  ],
  CRATE_REPLAY_FAILED: ["replay", "Pass leanchecker replay within bound."],
  CRATE_VECTOR_DISAGREEMENT: [
    "vectors",
    "Reconcile Rust output and pub visibility.",
  ],
  CRATE_WASM_CHECK_FAILED: [
    "wasm",
    "Build cleanly for wasm32-unknown-unknown.",
  ],
};

const isHi = Num.between({ minimum: 0xd800, maximum: 0xdbff });
const isLo = Num.between({ minimum: 0xdc00, maximum: 0xdfff });
const chAt = (s: string, i: number) =>
  Option.getOrElse(Str.charCodeAt(i)(s), () => 0);
const toWf = (v: string): string => {
  let out = "";
  for (let i = 0; i < v.length; i += 1) {
    const c = chAt(v, i);
    if (isHi(c) && i + 1 < v.length && isLo(chAt(v, i + 1)))
      out += Str.slice(i, (i += 1) + 1)(v);
    else out += isHi(c) || isLo(c) ? "\uFFFD" : (v[i] ?? "");
  }
  return out;
};
const clip = (raw: string, max: number): string => {
  const wf = toWf(Str.trim(Str.replace(/[\r\n\t]+/gu, " ")(raw)));
  if (wf.length <= max) return wf;
  const cap = Math.max(0, max - 3);
  let out = "";
  for (const ch of wf) {
    if (out.length + ch.length > cap) break;
    out += ch;
  }
  return `${out}...`;
};
const optT = (s: string | undefined, max = 240) => {
  const v = s === undefined ? "" : clip(s, max);
  return v === "" ? undefined : v;
};

export interface CrateDiagnosticInput {
  readonly code: CrateDiagnosticCode;
  readonly severity: CrateDiagnosticSeverity;
  readonly category: CrateDiagnosticCategory;
  readonly message: string;
  readonly path?: string | undefined;
  readonly symbol?: string | undefined;
  readonly fieldPath?: string | undefined;
  readonly visibility?: CrateDiagnosticVisibility | undefined;
  readonly context?: string | undefined;
  readonly hint?: string | undefined;
}

type Extra = Partial<
  Pick<
    CrateDiagnosticInput,
    "path" | "symbol" | "fieldPath" | "context" | "category" | "visibility"
  >
>;

export const makeCrateDiagnostic = (
  i: CrateDiagnosticInput
): CrateDiagnostic => {
  const [p, sym, fp, ctx, hint] = [
    optT(i.path),
    optT(i.symbol),
    optT(i.fieldPath),
    optT(i.context),
    optT(i.hint, 320),
  ];
  const msg = clip(i.message, 360);
  return Object.freeze({
    code: i.code,
    severity: i.severity,
    category: i.category,
    message: msg === "" ? "Diagnostic detail unavailable" : msg,
    ...(p === undefined ? {} : { path: p }),
    ...(sym === undefined ? {} : { symbol: sym }),
    ...(fp === undefined ? {} : { fieldPath: fp }),
    ...(i.visibility === undefined ? {} : { visibility: i.visibility }),
    ...(ctx === undefined ? {} : { context: ctx }),
    ...(hint === undefined ? {} : { hint }),
  });
};

export const codeDiag = (
  i: {
    readonly code: Code;
    readonly message: string;
    readonly severity?: CrateDiagnosticSeverity;
    readonly hint?: string | undefined;
  } & Extra
): CrateDiagnostic => {
  const [cat, hint] = META[i.code];
  return makeCrateDiagnostic({
    ...i,
    severity: i.severity ?? "error",
    category: i.category ?? cat,
    hint: i.hint ?? hint,
  });
};

const dKey = (d: CrateDiagnostic) =>
  `${d.severity === "error" ? "0" : "1"}\0${d.code}\0${d.path ?? ""}\0${d.symbol ?? ""}\0${d.fieldPath ?? ""}\0${d.message}`;
export const sortCrateDiagnostics = (
  xs: ReadonlyArray<CrateDiagnostic>
): ReadonlyArray<CrateDiagnostic> =>
  A.dedupeWith(
    A.sort(xs, Order.mapInput(Order.String, dKey)),
    (a, b) => dKey(a) === dKey(b)
  );

export const schemaErrorDiagnostic = (i: {
  readonly code:
    | "CRATE_INVALID_REQUEST"
    | "CRATE_INVALID_MANIFEST"
    | "CRATE_INVALID_SIGNATURE"
    | "CRATE_INVALID_VECTOR";
  readonly prefix: string;
  readonly error: S.SchemaError;
  readonly hint?: string | undefined;
}): { readonly summary: string; readonly diagnostic: CrateDiagnostic } => {
  const d = errSum(i.error);
  const summary = d === "" ? i.prefix : `${i.prefix}: ${d}`;
  return {
    summary,
    diagnostic: codeDiag({
      code: i.code,
      category: "schema",
      message: summary,
      fieldPath: errPath(i.error),
      hint: i.hint,
    }),
  };
};

const after = (s: string) => /^[^:]+:\s*(.+)$/u.exec(s)?.[1];
const AUDIT_RE =
  /^(?:File exceeds byte limit|Unreadable file|Not a file|File changed during audit|Entry vanished during audit):/u;
const COLL_RE =
  /^Cross-owner function collision:\s+(\S+)\s+defined by crates\s+(\S+)\s+and\s+(\S+)$/u;
const BUDGET_RE = /^(BUDGET_MAX_[A-Z_]+):\s*(.+?):\s*(.+)$/u;
export const classifyAuditIssue = (issue: string): CrateDiagnostic => {
  const d = (code: Code, x?: Extra) => codeDiag({ code, message: issue, ...x });
  const a = after(issue);
  if (Str.startsWith("NO_TARGET_FUNCTION:")(issue))
    return d("CRATE_NO_TARGET_FUNCTION");
  if (Str.startsWith("Symlink rejected:")(issue))
    return d("CRATE_SYMLINK_REJECTED", { path: a });
  if (Str.startsWith("Path escapes")(issue))
    return d("CRATE_PATH_ESCAPE", { path: a });
  if (Str.startsWith("BUDGET_MAX_")(issue)) {
    const m = BUDGET_RE.exec(issue);
    return d("CRATE_BUDGET_EXCEEDED", { path: m?.[3], context: m?.[1] });
  }
  if (Str.startsWith("Missing Cargo.toml")(issue))
    return d("CRATE_MISSING_CARGO_TOML", {
      path: a ? `${a}/Cargo.toml` : "Cargo.toml",
    });
  if (Str.startsWith("Missing src directory")(issue))
    return d("CRATE_MISSING_SRC_DIR", { path: a ? `${a}/src` : "src" });
  if (Str.startsWith("Unable to resolve crate name")(issue))
    return d("CRATE_INVALID_CARGO_TOML", {
      path: "Cargo.toml",
      fieldPath: "package.name",
    });
  if (Str.startsWith("Path dependency rejected:")(issue))
    return d("CRATE_DEPENDENCY_REJECTED", { symbol: a });
  if (issue === "Workspace trim refused")
    return d("CRATE_WORKSPACE_TRIM_REFUSED", { path: "Cargo.toml" });
  if (Str.startsWith("cfg(test) strip refused:")(issue))
    return d("CRATE_CFG_TEST_MALFORMED", { path: a });
  if (Str.startsWith("Cross-owner function collision:")(issue)) {
    const m = COLL_RE.exec(issue);
    return d("CRATE_CROSS_OWNER_COLLISION", {
      symbol: m?.[1],
      context: m ? `${m[2]}, ${m[3]}` : undefined,
    });
  }
  if (AUDIT_RE.test(issue))
    return d(
      Str.startsWith("File exceeds byte limit:")(issue)
        ? "CRATE_BUDGET_EXCEEDED"
        : "CRATE_DISALLOWED_ENTRY",
      { path: a }
    );
  return d("CRATE_INVALID_MANIFEST", { category: "layout" });
};

const DC_HDR =
  /^(?:error|warning)(?:\[[^\]]*\])?:\s+(function|associated function|method|module|struct|enum|constant|static|type alias|trait|variant|field)\s+`([^`]+)`\s+is never (?:used|constructed|read)/u;
const DC_LOC = /^\s*-->\s+([^:\n]+):(\d+):(\d+)/u;
export const classifyRustCompilerDiagnostics = (
  stderr: string
): ReadonlyArray<CrateDiagnostic> => {
  const lines = Str.split("\n")(stderr);
  const out: Array<CrateDiagnostic> = [];
  for (let i = 0; i < lines.length; i += 1) {
    const h = DC_HDR.exec(lines[i] ?? "");
    if (!h) continue;
    let path: string | undefined;
    for (let j = i + 1; j < Math.min(lines.length, i + 5) && !path; j += 1) {
      const m = DC_LOC.exec(lines[j] ?? "");
      if (m) path = `${m[1] ?? ""}:${m[2] ?? ""}`;
    }
    const sym = h[2] ?? "";
    out.push(
      codeDiag({
        code: "CRATE_CLIPPY_DEAD_CODE",
        message: `Strict #![deny(warnings)] / Clippy dead_code lint rejected unused ${h[1] ?? "item"} \`${sym}\``,
        path,
        symbol: sym,
        context: "strict-deny-warnings",
      })
    );
  }
  return sortCrateDiagnostics(out);
};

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
