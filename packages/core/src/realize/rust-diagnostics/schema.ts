import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import {
  extractSchemaIssueFieldPath as errPath,
  formatSchemaIssueSummary as errSum,
} from "../rust-spec.ts";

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

export type CrateDiagnosticExtra = Partial<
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
  } & CrateDiagnosticExtra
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
