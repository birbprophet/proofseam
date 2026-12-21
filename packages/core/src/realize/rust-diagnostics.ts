import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import type { CrateScope, CrateScopeFile } from "./rust-crate.ts";
import {
  extractSchemaIssueFieldPath,
  formatSchemaIssueSummary,
} from "./rust-spec.ts";
import {
  isTestAttribute,
  maskRustSource,
  type RustNode,
  unrawIdent,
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

const isHighSurrogate = Num.between({ minimum: 0xd800, maximum: 0xdbff });
const isLowSurrogate = Num.between({ minimum: 0xdc00, maximum: 0xdfff });
const codeAt = (value: string, idx: number): number =>
  Option.getOrElse(Str.charCodeAt(idx)(value), () => 0);

const toWellFormed = (value: string): string => {
  let out = "";
  for (let i = 0; i < value.length; i += 1) {
    const code = codeAt(value, i);
    if (isHighSurrogate(code)) {
      const next = i + 1 < value.length ? codeAt(value, i + 1) : 0;
      if (isLowSurrogate(next)) {
        out += Str.slice(i, i + 2)(value);
        i += 1;
      } else {
        out += "\uFFFD";
      }
    } else if (isLowSurrogate(code)) {
      out += "\uFFFD";
    } else {
      out += value[i] ?? "";
    }
  }
  return out;
};

const truncateWellFormed = (value: string, maxLen: number): string => {
  const wf = toWellFormed(value);
  if (wf.length <= maxLen) return wf;
  const budget = Math.max(0, maxLen - 3);
  let out = "";
  for (const ch of wf) {
    if (out.length + ch.length > budget) break;
    out += ch;
  }
  return `${out}...`;
};

const sanitizeText = (raw: string, maxLen = 360): string => {
  const cleaned = Str.trim(Str.replace(/[\r\n\t]+/gu, " ")(raw));
  const safe = cleaned === "" ? "Diagnostic detail unavailable" : cleaned;
  return truncateWellFormed(safe, maxLen);
};

const optText = (raw: string | undefined, maxLen = 240): string | undefined => {
  if (raw === undefined) return undefined;
  const cleaned = Str.trim(Str.replace(/[\r\n\t]+/gu, " ")(raw));
  if (cleaned === "") return undefined;
  return truncateWellFormed(cleaned, maxLen);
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

export const makeCrateDiagnostic = (
  i: CrateDiagnosticInput
): CrateDiagnostic => {
  const p = optText(i.path);
  const sym = optText(i.symbol);
  const fp = optText(i.fieldPath);
  const ctx = optText(i.context);
  const hint = optText(i.hint, 320);
  return Object.freeze({
    code: i.code,
    severity: i.severity,
    category: i.category,
    message: sanitizeText(i.message),
    ...(p === undefined ? {} : { path: p }),
    ...(sym === undefined ? {} : { symbol: sym }),
    ...(fp === undefined ? {} : { fieldPath: fp }),
    ...(i.visibility === undefined ? {} : { visibility: i.visibility }),
    ...(ctx === undefined ? {} : { context: ctx }),
    ...(hint === undefined ? {} : { hint }),
  });
};

const diagKey = (d: CrateDiagnostic): string =>
  `${d.severity === "error" ? "0" : "1"}\0${d.code}\0${d.path ?? ""}\0${d.symbol ?? ""}\0${d.fieldPath ?? ""}\0${d.message}`;

const diagOrd = Order.mapInput(Order.String, diagKey);

export const sortCrateDiagnostics = (
  diags: ReadonlyArray<CrateDiagnostic>
): ReadonlyArray<CrateDiagnostic> => {
  const sorted = A.sort(diags, diagOrd);
  const seen = new Set<string>();
  const out: Array<CrateDiagnostic> = [];
  for (const d of sorted) {
    const k = diagKey(d);
    if (seen.has(k)) continue;
    seen.add(k);
    out.push(d);
  }
  return out;
};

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
  const detail = formatSchemaIssueSummary(i.error);
  const fieldPath = extractSchemaIssueFieldPath(i.error);
  const summary = detail === "" ? i.prefix : `${i.prefix}: ${detail}`;
  return {
    summary,
    diagnostic: makeCrateDiagnostic({
      code: i.code,
      severity: "error",
      category: "schema",
      message: summary,
      fieldPath,
      hint:
        i.hint ??
        "Fix the schema field at fieldPath and remove any excess properties.",
    }),
  };
};

const AFTER_COLON = /^[^:]+:\s*(.+)$/u;
const extractAfterColon = (s: string): string | undefined =>
  AFTER_COLON.exec(s)?.[1];

export const classifyAuditIssue = (issue: string): CrateDiagnostic => {
  if (Str.startsWith("NO_TARGET_FUNCTION:")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_NO_TARGET_FUNCTION",
      severity: "error",
      category: "coverage",
      message: issue,
      hint: "Expose at least one non-generic free function in src/lib.rs or a reachable module as a verification target.",
    });
  if (Str.startsWith("Symlink rejected:")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_SYMLINK_REJECTED",
      severity: "error",
      category: "layout",
      path: extractAfterColon(issue),
      message: issue,
      hint: "Replace symlinks inside the crate or workspace path with real files or directories.",
    });
  if (Str.startsWith("Path escapes")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_PATH_ESCAPE",
      severity: "error",
      category: "layout",
      path: extractAfterColon(issue),
      message: issue,
      hint: "Keep crate sources and local path dependencies strictly inside the workspace root.",
    });
  if (Str.startsWith("BUDGET_MAX_")(issue)) {
    const m = /^(BUDGET_MAX_[A-Z_]+):\s*(.+?):\s*(.+)$/u.exec(issue);
    return makeCrateDiagnostic({
      code: "CRATE_BUDGET_EXCEEDED",
      severity: "error",
      category: "layout",
      path: m?.[3],
      context: m?.[1],
      message: issue,
      hint: "Reduce audited crate size/depth or pass explicit bounded limits when auditing a larger workspace.",
    });
  }
  if (Str.startsWith("Missing Cargo.toml")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_MISSING_CARGO_TOML",
      severity: "error",
      category: "layout",
      path: extractAfterColon(issue)
        ? `${extractAfterColon(issue)}/Cargo.toml`
        : "Cargo.toml",
      message: issue,
      hint: "Ensure the target crate directory contains a valid Cargo.toml manifest.",
    });
  if (Str.startsWith("Missing src directory")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_MISSING_SRC_DIR",
      severity: "error",
      category: "layout",
      path: extractAfterColon(issue)
        ? `${extractAfterColon(issue)}/src`
        : "src",
      message: issue,
      hint: "Create src/lib.rs under the crate root to form a valid library crate.",
    });
  if (Str.startsWith("Unable to resolve crate name")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_INVALID_CARGO_TOML",
      severity: "error",
      category: "manifest",
      path: "Cargo.toml",
      fieldPath: "package.name",
      message: issue,
      hint: 'Declare [package] name = "..." in Cargo.toml.',
    });
  if (Str.startsWith("Path dependency rejected:")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_DEPENDENCY_REJECTED",
      severity: "error",
      category: "manifest",
      symbol: extractAfterColon(issue),
      message: issue,
      hint: "Ensure path dependencies stay inside the workspace root without symlinks or special files.",
    });
  if (issue === "Workspace trim refused")
    return makeCrateDiagnostic({
      code: "CRATE_WORKSPACE_TRIM_REFUSED",
      severity: "error",
      category: "manifest",
      path: "Cargo.toml",
      message: issue,
      hint: "Use standard [workspace] members array syntax without quoted, dotted, or conflicting exclude keys.",
    });
  if (Str.startsWith("cfg(test) strip refused:")(issue))
    return makeCrateDiagnostic({
      code: "CRATE_CFG_TEST_MALFORMED",
      severity: "error",
      category: "source",
      path: extractAfterColon(issue),
      message: issue,
      hint: "Place #[cfg(test)] only on well-formed items with balanced delimiters.",
    });
  if (Str.startsWith("Cross-owner function collision:")(issue)) {
    const m =
      /^Cross-owner function collision:\s+(\S+)\s+defined by crates\s+(\S+)\s+and\s+(\S+)$/u.exec(
        issue
      );
    return makeCrateDiagnostic({
      code: "CRATE_CROSS_OWNER_COLLISION",
      severity: "error",
      category: "coverage",
      symbol: m?.[1],
      context: m ? `${m[2]}, ${m[3]}` : undefined,
      message: issue,
      hint: "Rename the colliding module or dependency crate so qualified function IDs are unique across workspace members.",
    });
  }
  if (
    Str.startsWith("File exceeds byte limit:")(issue) ||
    Str.startsWith("Unreadable file:")(issue) ||
    Str.startsWith("Not a file:")(issue) ||
    Str.startsWith("File changed during audit:")(issue) ||
    Str.startsWith("Entry vanished during audit:")(issue)
  )
    return makeCrateDiagnostic({
      code: Str.startsWith("File exceeds byte limit:")(issue)
        ? "CRATE_BUDGET_EXCEEDED"
        : "CRATE_DISALLOWED_ENTRY",
      severity: "error",
      category: "layout",
      path: extractAfterColon(issue),
      message: issue,
      hint: "Ensure every audited source entry is a readable regular file within the configured byte budget.",
    });
  return makeCrateDiagnostic({
    code: "CRATE_INVALID_MANIFEST",
    severity: "error",
    category: "layout",
    message: issue,
    hint: "Inspect the crate layout, Cargo.toml, and Rust sources for policy violations.",
  });
};

const DEAD_CODE_HEADER =
  /^(?:error|warning)(?:\[[^\]]*\])?:\s+(function|associated function|method|module|struct|enum|constant|static|type alias|trait|variant|field)\s+`([^`]+)`\s+is never (?:used|constructed|read)/u;
const RUSTC_LOC = /^\s*-->\s+([^:\n]+):(\d+):(\d+)/u;

export const classifyRustCompilerDiagnostics = (
  stderr: string
): ReadonlyArray<CrateDiagnostic> => {
  const lines = Str.split("\n")(stderr);
  const out: Array<CrateDiagnostic> = [];
  for (let idx = 0; idx < lines.length; idx += 1) {
    const line = lines[idx] ?? "";
    const hit = DEAD_CODE_HEADER.exec(line);
    if (hit === null) continue;
    const itemKind = hit[1] ?? "item";
    const sym = hit[2] ?? "";
    let loc: string | undefined;
    for (
      let j = idx + 1;
      j < Math.min(lines.length, idx + 5) && loc === undefined;
      j += 1
    ) {
      const m = RUSTC_LOC.exec(lines[j] ?? "");
      if (m !== null) loc = `${m[1] ?? ""}:${m[2] ?? ""}`;
    }
    out.push(
      makeCrateDiagnostic({
        code: "CRATE_CLIPPY_DEAD_CODE",
        severity: "error",
        category: "dead-code",
        path: loc,
        symbol: sym,
        context: "strict-deny-warnings",
        message: `Strict #![deny(warnings)] / Clippy dead_code lint rejected unused ${itemKind} \`${sym}\``,
        hint: "Do not add #[allow(dead_code)]; remove unused helpers, gate test-only helpers with #[cfg(test)], or expose verified entry points as pub.",
      })
    );
  }
  return sortCrateDiagnostics(out);
};

const IDENT_RE = /^(?:r#)?[A-Za-z_][A-Za-z0-9_]*$/u;
const IDENT_NODE_TYPES = new Set([
  "identifier",
  "type_identifier",
  "field_identifier",
  "shorthand_field_identifier",
]);

const collectAstIdents = (
  node: RustNode,
  visit: (ident: string) => void
): void => {
  if (IDENT_NODE_TYPES.has(node.type)) {
    visit(unrawIdent(node.text));
    return;
  }
  for (const child of node.namedChildren) collectAstIdents(child, visit);
};

const visibilityOfNode = (node: RustNode): CrateDiagnosticVisibility => {
  const vis = Option.getOrUndefined(
    A.findFirst(node.namedChildren, (c) => c.type === "visibility_modifier")
  );
  if (vis === undefined) return "private";
  const text = Str.trim(vis.text);
  if (text === "pub") return "pub";
  const m = /^pub\s*\(\s*([\s\S]*?)\s*\)$/u.exec(text);
  if (m === null) return "pub(crate)";
  const inner = Str.trim(m[1] ?? "");
  if (inner === "crate") return "pub(crate)";
  if (inner === "super") return "pub(super)";
  if (inner === "self") return "private";
  if (Str.startsWith("in ")(inner) || inner === "in") return "pub(in)";
  return "pub(crate)";
};

const lastPathIdent = (node: RustNode): string | undefined => {
  let found: string | undefined;
  collectAstIdents(node, (id) => {
    found = id;
  });
  return found;
};

const collectUseTargets = (
  node: RustNode,
  idents: Array<string>,
  onGlob: (mod: string) => void
): void => {
  if (node.type === "identifier") {
    idents.push(unrawIdent(node.text));
  } else if (node.type === "scoped_identifier") {
    const name = node.childForFieldName("name");
    if (name !== null) idents.push(unrawIdent(name.text));
  } else if (node.type === "use_as_clause") {
    const path = node.childForFieldName("path");
    if (path !== null) collectUseTargets(path, idents, onGlob);
  } else if (node.type === "use_wildcard") {
    const path = node.namedChildren[0];
    const mod = path === undefined ? undefined : lastPathIdent(path);
    if (mod !== undefined) onGlob(mod);
  } else if (node.type === "scoped_use_list") {
    const list = node.childForFieldName("list");
    if (list !== null) collectUseTargets(list, idents, onGlob);
  } else if (node.type === "use_list") {
    for (const child of node.namedChildren)
      collectUseTargets(child, idents, onGlob);
  }
};

interface ScannedFn {
  readonly id: string;
  readonly shortName: string;
  readonly filePath: string;
  readonly owner: string;
  readonly modId: string;
  readonly visibility: CrateDiagnosticVisibility;
  readonly inImpl: boolean;
  readonly inTraitImpl: boolean;
  readonly inTrait: boolean;
  readonly nested: boolean;
  readonly isTest: boolean;
  readonly bodyIdents: ReadonlySet<string>;
}

interface ScannedMod {
  readonly modId: string;
  readonly name: string;
  readonly filePath: string;
  readonly owner: string;
  readonly parentModId: string;
  readonly visibility: CrateDiagnosticVisibility;
  readonly isTest: boolean;
}

interface ScannedFileItems {
  readonly fns: ReadonlyArray<ScannedFn>;
  readonly mods: ReadonlyArray<ScannedMod>;
  readonly pubUseIdents: ReadonlyArray<{
    readonly parentModId: string;
    readonly idents: ReadonlyArray<string>;
    readonly globMod: string | undefined;
  }>;
  readonly nonFnIdents: ReadonlyArray<{
    readonly modId: string;
    readonly ident: string;
  }>;
}

type ScanCtx = "root" | "mod" | "impl" | "trait-impl" | "trait" | "other";

const scanCrateFile = (file: CrateScopeFile): ScannedFileItems =>
  withRustTree({
    src: file.code,
    fn: (tree) => {
      const fns: Array<ScannedFn> = [];
      const mods: Array<ScannedMod> = [];
      const pubUseIdents: Array<{
        readonly parentModId: string;
        readonly idents: ReadonlyArray<string>;
        readonly globMod: string | undefined;
      }> = [];
      const nonFnIdents: Array<{
        readonly modId: string;
        readonly ident: string;
      }> = [];
      const rootModId = A.join(file.module, "::");
      const addNonFn = (node: RustNode): void => {
        collectAstIdents(node, (ident) => {
          nonFnIdents.push({ modId: rootModId, ident });
        });
      };

      const visitChildren = (
        container: RustNode,
        modSegs: ReadonlyArray<string>,
        ctx: ScanCtx,
        inTest: boolean,
        inFnBody = false
      ): void => {
        let pendingTest = false;
        for (const child of container.namedChildren) {
          if (
            child.type === "line_comment" ||
            child.type === "block_comment" ||
            child.type === "inner_attribute_item"
          )
            continue;
          if (child.type === "attribute_item") {
            if (isTestAttribute(child)) pendingTest = true;
            continue;
          }
          const itemTest = inTest || pendingTest;
          pendingTest = false;
          visitNode(child, modSegs, ctx, itemTest, inFnBody);
        }
      };

      const visitNode = (
        node: RustNode,
        modSegs: ReadonlyArray<string>,
        ctx: ScanCtx,
        inTest: boolean,
        inFnBody = false
      ): void => {
        if (node.type === "use_declaration") {
          if (ctx === "root" || ctx === "mod") {
            const arg = node.childForFieldName("argument");
            if (arg !== null && visibilityOfNode(node) === "pub") {
              const idents: Array<string> = [];
              let globMod: string | undefined;
              collectUseTargets(arg, idents, (g) => {
                globMod = g;
              });
              pubUseIdents.push({
                parentModId: A.join(modSegs, "::"),
                idents,
                globMod,
              });
            }
          }
          return;
        }
        if (node.type === "mod_item") {
          const nameNode = node.childForFieldName("name");
          if (nameNode !== null) {
            const nm = unrawIdent(nameNode.text);
            const modId = A.join([...modSegs, nm], "::");
            mods.push({
              modId,
              name: nm,
              filePath: file.path,
              owner: file.owner,
              parentModId: A.join(modSegs, "::"),
              visibility: visibilityOfNode(node),
              isTest: inTest,
            });
            const body = node.childForFieldName("body");
            if (body !== null)
              visitChildren(body, [...modSegs, nm], "mod", inTest, inFnBody);
          }
          return;
        }
        if (node.type === "impl_item" || node.type === "trait_item") {
          let nextCtx: ScanCtx = "impl";
          if (node.type === "trait_item") nextCtx = "trait";
          else if (node.childForFieldName("trait") !== null)
            nextCtx = "trait-impl";
          const body = node.childForFieldName("body");
          if (!inFnBody)
            for (const child of node.namedChildren) {
              if (child.id !== body?.id) addNonFn(child);
            }
          if (body !== null)
            visitChildren(body, modSegs, nextCtx, inTest, inFnBody);
          return;
        }
        if (
          node.type === "function_item" ||
          node.type === "function_signature_item"
        ) {
          const nameNode = node.childForFieldName("name");
          if (nameNode !== null) {
            const nm = unrawIdent(nameNode.text);
            const modId = A.join(modSegs, "::");
            const inImpl = ctx === "impl";
            const inTraitImpl = ctx === "trait-impl";
            const inTrait = ctx === "trait";
            const nested =
              !inImpl &&
              !inTraitImpl &&
              !inTrait &&
              ctx !== "root" &&
              ctx !== "mod";
            let pfx = "";
            if (inImpl || inTraitImpl) pfx = "impl";
            else if (inTrait) pfx = "trait";
            else if (nested) pfx = "nested";
            const id =
              pfx === ""
                ? A.join([...modSegs, nm], "::")
                : A.join([...modSegs, pfx, nm], "::");
            const body = node.childForFieldName("body");
            if (!inFnBody)
              for (const child of node.namedChildren) {
                if (child.id !== body?.id && child.id !== nameNode.id)
                  addNonFn(child);
              }
            const bodyIdents = new Set<string>();
            if (body !== null) {
              collectAstIdents(body, (ident) => {
                if (ident !== nm) bodyIdents.add(ident);
              });
              visitChildren(body, modSegs, "other", inTest, true);
            }
            fns.push({
              id,
              shortName: nm,
              filePath: file.path,
              owner: file.owner,
              modId,
              visibility: visibilityOfNode(node),
              inImpl,
              inTraitImpl,
              inTrait,
              nested,
              isTest: inTest,
              bodyIdents,
            });
          }
          return;
        }
        if (
          node.type === "line_comment" ||
          node.type === "block_comment" ||
          node.type === "string_literal" ||
          node.type === "raw_string_literal" ||
          node.type === "char_literal"
        )
          return;
        if (IDENT_NODE_TYPES.has(node.type)) {
          if (!inFnBody)
            nonFnIdents.push({
              modId: rootModId,
              ident: unrawIdent(node.text),
            });
          return;
        }
        if (
          node.type === "attribute_item" ||
          node.type === "inner_attribute_item"
        ) {
          if (!inFnBody) addNonFn(node);
          return;
        }
        visitChildren(node, modSegs, "other", inTest, inFnBody);
      };

      visitChildren(tree.rootNode, file.module, "root", false);
      return { fns, mods, pubUseIdents, nonFnIdents };
    },
  });

const DIFF_IDENT_RE = /r#[A-Za-z_][A-Za-z0-9_]*|[A-Za-z_][A-Za-z0-9_]*/gu;

const extractStrippedTestIdents = (
  files: ReadonlyArray<CrateScopeFile>
): ReadonlySet<string> => {
  const out = new Set<string>();
  for (const f of files) {
    if (f.source === f.code) continue;
    const maskedSource =
      maskRustSource({ src: f.source, allowErrors: true }) ?? f.source;
    const maskedCode =
      maskRustSource({ src: f.code, allowErrors: true }) ?? f.code;
    const len = Math.min(maskedSource.length, maskedCode.length);
    const diffChars: Array<string> = [];
    for (let i = 0; i < len; i += 1) {
      const sc = maskedSource[i] ?? " ";
      const cc = maskedCode[i] ?? " ";
      diffChars.push(sc !== cc && cc === " " ? sc : " ");
    }
    if (maskedSource.length > len) {
      diffChars.push(Str.slice(len)(maskedSource));
    }
    const diffStr = A.join(diffChars, "");
    for (const m of Str.matchAll(DIFF_IDENT_RE)(diffStr)) {
      if (IDENT_RE.test(m[0])) out.add(unrawIdent(m[0]));
    }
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
  const allFns: Array<ScannedFn> = [];
  const allMods: Array<ScannedMod> = [];
  const allPubUses: Array<{
    readonly parentModId: string;
    readonly idents: ReadonlyArray<string>;
    readonly globMod: string | undefined;
  }> = [];
  const allNonFnIdents: Array<{
    readonly modId: string;
    readonly ident: string;
  }> = [];

  for (const f of i.scope.files) {
    const scanned = scanCrateFile(f);
    allFns.push(...scanned.fns);
    allMods.push(...scanned.mods);
    allPubUses.push(...scanned.pubUseIdents);
    allNonFnIdents.push(...scanned.nonFnIdents);
  }

  const modById = new Map<string, ScannedMod>();
  for (const m of allMods) modById.set(m.modId, m);

  const rootModIds = new Set<string>(
    A.map(i.scope.owners, (o) => A.join(o.prefix, "::"))
  );

  const isModPublic = (modId: string): boolean => {
    if (rootModIds.has(modId) || modId === "") return true;
    const parts = Str.split("::")(modId);
    for (let k = 1; k <= parts.length; k += 1) {
      const cur = A.join(parts.slice(0, k), "::");
      if (rootModIds.has(cur)) continue;
      const decl = modById.get(cur);
      if (decl !== undefined && decl.visibility !== "pub") return false;
    }
    return true;
  };

  const reexportedIdents = new Set<string>();
  const reexportedGlobMods = new Set<string>();
  for (const u of allPubUses) {
    if (!isModPublic(u.parentModId)) continue;
    for (const id of u.idents) reexportedIdents.add(id);
    if (u.globMod !== undefined) {
      const full =
        u.parentModId === "" ? u.globMod : `${u.parentModId}::${u.globMod}`;
      reexportedGlobMods.add(full);
      reexportedGlobMods.add(u.globMod);
    }
  }

  const isFnPubliclyExported = (fn: ScannedFn): boolean => {
    if (fn.inTrait || fn.inTraitImpl) return true;
    if (fn.nested) return false;
    if (fn.visibility === "pub" && isModPublic(fn.modId)) return true;
    if (
      fn.visibility === "pub" &&
      (reexportedIdents.has(fn.shortName) ||
        reexportedGlobMods.has(fn.modId) ||
        A.some(Str.split("::")(fn.modId), (seg) => reexportedGlobMods.has(seg)))
    )
      return true;
    return false;
  };

  const fnsByShortName = new Map<string, Array<ScannedFn>>();
  for (const fn of allFns) {
    const arr = fnsByShortName.get(fn.shortName) ?? [];
    arr.push(fn);
    fnsByShortName.set(fn.shortName, arr);
  }

  const liveFnIds = new Set<string>();
  const queue: Array<ScannedFn> = [];
  const markLive = (fn: ScannedFn) => {
    if (liveFnIds.has(fn.id)) return;
    liveFnIds.add(fn.id);
    queue.push(fn);
  };

  for (const fn of allFns) {
    if (isFnPubliclyExported(fn) || fn.isTest) markLive(fn);
  }

  for (const ref of allNonFnIdents) {
    const candidates = fnsByShortName.get(ref.ident);
    if (candidates === undefined) continue;
    for (const fn of candidates) {
      if (isModPublic(ref.modId)) markLive(fn);
    }
  }

  for (let cur = queue.shift(); cur !== undefined; cur = queue.shift()) {
    for (const ident of cur.bodyIdents) {
      const candidates = fnsByShortName.get(ident);
      if (candidates === undefined) continue;
      for (const target of candidates) markLive(target);
    }
  }

  const strippedTestIdents = extractStrippedTestIdents(i.scope.files);
  const diagnostics: Array<CrateDiagnostic> = [];

  for (const fn of allFns) {
    if (fn.isTest || fn.inTrait || fn.inTraitImpl || liveFnIds.has(fn.id))
      continue;
    const testOnly =
      i.excludeCfgTest === true && strippedTestIdents.has(fn.shortName);
    diagnostics.push(
      makeCrateDiagnostic({
        code: testOnly
          ? "CRATE_DEAD_CODE_TEST_ONLY_HELPER"
          : "CRATE_DEAD_CODE_UNUSED_HELPER",
        severity: "warning",
        category: "dead-code",
        path: fn.filePath,
        symbol: fn.id,
        visibility: fn.visibility,
        context: testOnly ? "test-only-caller" : "unused-internal-helper",
        message: testOnly
          ? `Internal helper ${fn.id} (${fn.visibility}) in ${fn.filePath} is only referenced inside #[cfg(test)] and triggers dead_code under strict -D warnings when tests are excluded`
          : `Unused internal helper ${fn.id} (${fn.visibility}) in ${fn.filePath} triggers dead_code under strict #![deny(warnings)] / Clippy`,
        hint: testOnly
          ? "Gate the helper with #[cfg(test)], promote it to pub if it is part of the verified API, or remove it without adding #[allow(dead_code)]."
          : "Remove the unused helper, call it from a verified pub entry point, or promote its visibility without adding #[allow(dead_code)].",
      })
    );
  }

  for (const m of allMods) {
    if (m.isTest || m.visibility === "pub") continue;
    const modFns = A.filter(
      allFns,
      (fn) => fn.modId === m.modId || Str.startsWith(`${m.modId}::`)(fn.modId)
    );
    const hasLiveFn = A.some(modFns, (fn) => liveFnIds.has(fn.id));
    const reexported =
      reexportedIdents.has(m.name) ||
      reexportedGlobMods.has(m.modId) ||
      reexportedGlobMods.has(m.name);
    const referencedOutside = A.some(
      allFns,
      (fn) =>
        liveFnIds.has(fn.id) &&
        fn.modId !== m.modId &&
        !Str.startsWith(`${m.modId}::`)(fn.modId) &&
        fn.bodyIdents.has(m.name)
    );
    if (hasLiveFn || reexported || referencedOutside) continue;
    const testOnly =
      i.excludeCfgTest === true &&
      (strippedTestIdents.has(m.name) ||
        A.some(modFns, (fn) => strippedTestIdents.has(fn.shortName)));
    diagnostics.push(
      makeCrateDiagnostic({
        code: "CRATE_DEAD_CODE_INTERNAL_MODULE",
        severity: "warning",
        category: "dead-code",
        path: m.filePath,
        symbol: m.modId,
        visibility: m.visibility,
        context: testOnly ? "test-only-caller" : "unused-internal-module",
        message: testOnly
          ? `Internal module ${m.modId} (${m.visibility}) declared in ${m.filePath} is only used by #[cfg(test)] code and triggers dead_code when tests are excluded`
          : `Unused ${m.visibility} module ${m.modId} declared in ${m.filePath} has no live callers outside the module`,
        hint: testOnly
          ? "Gate the module declaration with #[cfg(test)] or export verified items via pub instead of adding #[allow(dead_code)]."
          : "Remove the unused internal module, call its helpers from a verified pub entry point, or re-export its API with pub use without adding #[allow(dead_code)].",
      })
    );
  }

  if (i.targetFunctions !== undefined && i.targetFunctions.length > 0) {
    const fnById = new Map<string, ScannedFn>();
    for (const fn of allFns) fnById.set(fn.id, fn);
    for (const targetId of A.sort(A.dedupe(i.targetFunctions), Order.String)) {
      const fn = fnById.get(targetId);
      if (fn === undefined) continue;
      if (isFnPubliclyExported(fn)) continue;
      const modPub = isModPublic(fn.modId);
      diagnostics.push(
        makeCrateDiagnostic({
          code: "CRATE_NON_PUBLIC_TARGET",
          severity: "warning",
          category: "dead-code",
          path: fn.filePath,
          symbol: fn.id,
          visibility: fn.visibility,
          context: modPub ? "non-public-function" : "non-public-module",
          message: modPub
            ? `Target function ${fn.id} has ${fn.visibility} visibility in ${fn.filePath} and is not reachable by external harnesses or public crate exports`
            : `Target function ${fn.id} in ${fn.filePath} resides in non-public module ${fn.modId} and is not publicly re-exported`,
          hint: "Export the target function and its enclosing module chain as pub (or re-export with pub use) so external vector harnesses and strict Clippy --lib checks succeed without #[allow(dead_code)].",
        })
      );
    }
  }

  return sortCrateDiagnostics(diagnostics);
};
