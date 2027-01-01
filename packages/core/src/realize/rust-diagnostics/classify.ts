import * as Str from "effect/String";

import {
  codeDiag,
  type CrateDiagnostic,
  type CrateDiagnosticCode,
  type CrateDiagnosticExtra,
  sortCrateDiagnostics,
} from "./schema.ts";

const after = (s: string) => /^[^:]+:\s*(.+)$/u.exec(s)?.[1];
const AUDIT_RE =
  /^(?:File exceeds byte limit|Unreadable file|Not a file|File changed during audit|Entry vanished during audit):/u;
const COLL_RE =
  /^Cross-owner function collision:\s+(\S+)\s+defined by crates\s+(\S+)\s+and\s+(\S+)$/u;
const BUDGET_RE = /^(BUDGET_MAX_[A-Z_]+):\s*(.+?):\s*(.+)$/u;
export const classifyAuditIssue = (issue: string): CrateDiagnostic => {
  const d = (code: CrateDiagnosticCode, x?: CrateDiagnosticExtra) =>
    codeDiag({ code, message: issue, ...x });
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
