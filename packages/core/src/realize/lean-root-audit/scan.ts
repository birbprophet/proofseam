import * as fs from "node:fs";
import { join, relative } from "node:path";

import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as R from "effect/Result";
import * as Str from "effect/String";

import { readUtf8Strict } from "../../strict-utf8.ts";
import { lst } from "../proc.ts";
import { fileToMod } from "../rust-crate-lean-scripts.ts";
import {
  LEAN_IDENT_RE,
  type LeanRootAuditErrorCode,
  type LeanSourceFinding,
} from "./types.ts";

const FORBIDDEN_SINGLE_TOKENS = new Set([
  "sorry",
  "sorryAx",
  "admit",
  "axiom",
  "opaque",
  "unsafe",
  "partial",
  "native_decide",
  "ofReduceBool",
  "ofReduceNat",
  "trustCompiler",
]);

const isIdentStart = (ch: string): boolean =>
  (ch >= "A" && ch <= "Z") || (ch >= "a" && ch <= "z") || ch === "_";

const isIdentChar = (ch: string): boolean =>
  isIdentStart(ch) || (ch >= "0" && ch <= "9") || ch === "'" || ch === ".";

const isForbiddenToken = (tok: string): boolean => {
  if (FORBIDDEN_SINGLE_TOKENS.has(tok) || tok === "debug.skipKernelTC")
    return true;
  const parts = Str.split(".")(tok);
  return A.some(parts, (p) => FORBIDDEN_SINGLE_TOKENS.has(p));
};

export interface LeanSourceScanResult {
  readonly findings: ReadonlyArray<LeanSourceFinding>;
  readonly imports: ReadonlyArray<string>;
  readonly aeneasImports: ReadonlyArray<string>;
}

export const scanLeanSourceStrict = (i: {
  readonly path: string;
  readonly source: string;
}): LeanSourceScanResult => {
  const { path, source } = i;
  const findings: Array<LeanSourceFinding> = [];
  const imports: Array<string> = [];
  if (Str.includes("\0")(source))
    return {
      findings: [{ path, line: 1, token: "\\0" }],
      imports: [],
      aeneasImports: [],
    };
  const tokens: Array<{ readonly text: string; readonly line: number }> = [];
  const len = source.length;
  let idx = 0;
  let line = 1;
  while (idx < len) {
    const ch = source[idx] ?? "";
    const next = source[idx + 1] ?? "";
    if (ch === "\n") {
      line += 1;
      idx += 1;
      continue;
    }
    if (ch === " " || ch === "\t" || ch === "\r") {
      idx += 1;
      continue;
    }
    if (ch === "-" && next === "-") {
      idx += 2;
      while (idx < len && source[idx] !== "\n") idx += 1;
      continue;
    }
    if (ch === "/" && next === "-") {
      const startLine = line;
      let depth = 1;
      idx += 2;
      while (idx < len && depth > 0) {
        const c = source[idx] ?? "";
        const n = source[idx + 1] ?? "";
        if (c === "\n") {
          line += 1;
          idx += 1;
        } else if (c === "/" && n === "-") {
          depth += 1;
          idx += 2;
        } else if (c === "-" && n === "/") {
          depth -= 1;
          idx += 2;
        } else {
          idx += 1;
        }
      }
      if (depth > 0)
        findings.push({
          path,
          line: startLine,
          token: "unterminated-block-comment",
        });
      continue;
    }
    if (ch === '"') {
      const startLine = line;
      idx += 1;
      let closed = false;
      while (idx < len) {
        const c = source[idx] ?? "";
        if (c === "\\") {
          idx += 2;
          continue;
        }
        if (c === "\n") line += 1;
        if (c === '"') {
          idx += 1;
          closed = true;
          break;
        }
        idx += 1;
      }
      if (!closed)
        findings.push({ path, line: startLine, token: "unterminated-string" });
      continue;
    }
    if (ch === "«") {
      const startLine = line;
      idx += 1;
      const start = idx;
      let closed = false;
      while (idx < len) {
        const c = source[idx] ?? "";
        if (c === "\n") line += 1;
        if (c === "»") {
          const inner = Str.slice(start, idx)(source);
          idx += 1;
          closed = true;
          if (isForbiddenToken(inner))
            findings.push({ path, line: startLine, token: inner });
          tokens.push({ text: inner, line: startLine });
          break;
        }
        idx += 1;
      }
      if (!closed)
        findings.push({
          path,
          line: startLine,
          token: "unterminated-guillemet",
        });
      continue;
    }
    if (isIdentStart(ch)) {
      const start = idx;
      const startLine = line;
      idx += 1;
      while (idx < len && isIdentChar(source[idx] ?? "")) idx += 1;
      const tok = Str.slice(start, idx)(source);
      if (isForbiddenToken(tok))
        findings.push({ path, line: startLine, token: tok });
      tokens.push({ text: tok, line: startLine });
      continue;
    }
    idx += 1;
  }
  let inHeader = true;
  for (let k = 0; k < tokens.length; k += 1) {
    const t0 = tokens[k];
    const t1 = tokens[k + 1];
    const t2 = tokens[k + 2];
    if (!t0) continue;
    if (t0.text === "import" && t1 !== undefined && inHeader) {
      imports.push(t1.text);
      k += 1;
      continue;
    }
    if (
      t0.text !== "prelude" &&
      t0.text !== "module" &&
      t0.text !== "public" &&
      t0.text !== "meta"
    )
      inHeader = false;
    if (
      t0.text === "set_option" &&
      t1 !== undefined &&
      t2 !== undefined &&
      ((t1.text === "warningAsError" && t2.text === "false") ||
        (t1.text === "debug.skipKernelTC" && t2.text === "true"))
    )
      findings.push({
        path,
        line: t0.line,
        token: `set_option ${t1.text} ${t2.text}`,
      });
  }
  const uniqueImports = A.sort(A.dedupe(imports), Order.String);
  const aeneasImports = A.filter(
    uniqueImports,
    (m) => m === "Aeneas" || Str.startsWith("Aeneas.")(m)
  );
  return { findings, imports: uniqueImports, aeneasImports };
};

export const scanLeanRootZeroSorry = (
  rootDir: string
): R.Result<
  {
    readonly scannedFiles: number;
    readonly scannedModules: ReadonlyArray<string>;
    readonly findings: ReadonlyArray<LeanSourceFinding>;
    readonly aeneasImports: ReadonlyArray<string>;
  },
  { readonly code: LeanRootAuditErrorCode; readonly message: string }
> => {
  const rootSt = lst(rootDir);
  if (rootSt === undefined)
    return R.fail({
      code: "missing-proof-root",
      message: `Missing Lean proof root: ${rootDir}`,
    });
  if (rootSt.isSymbolicLink())
    return R.fail({
      code: "symlink-rejected",
      message: `Symlink rejected at Lean proof root: ${rootDir}`,
    });
  if (!rootSt.isDirectory())
    return R.fail({
      code: "missing-proof-root",
      message: `Lean proof root is not a directory: ${rootDir}`,
    });
  const findings: Array<LeanSourceFinding> = [];
  const aeneasSet = new Set<string>();
  const localModulesSet = new Set<string>();
  let scannedFiles = 0;
  const walk = (
    dir: string
  ):
    | { readonly code: LeanRootAuditErrorCode; readonly message: string }
    | undefined => {
    const entries = R.try(() => A.sort(fs.readdirSync(dir), Order.String));
    if (R.isFailure(entries))
      return {
        code: "missing-proof-root",
        message: `Unable to list directory: ${dir}`,
      };
    for (const entry of entries.success) {
      if (entry === ".lake" || entry === ".git") continue;
      const full = join(dir, entry);
      const st = lst(full);
      if (st === undefined)
        return {
          code: "missing-proof-root",
          message: `Unreadable entry: ${relative(rootDir, full)}`,
        };
      if (st.isSymbolicLink())
        return {
          code: "symlink-rejected",
          message: `Symlink rejected inside Lean proof root: ${relative(rootDir, full)}`,
        };
      if (st.isDirectory()) {
        const subErr = walk(full);
        if (subErr !== undefined) return subErr;
      } else if (st.isFile() && Str.endsWith(".lean")(entry)) {
        const rel = Str.replaceAll("\\", "/")(relative(rootDir, full));
        const text = R.try(() => readUtf8Strict(full));
        if (R.isFailure(text))
          return {
            code: "invalid-utf8",
            message: `Invalid UTF-8 in Lean source: ${rel}`,
          };
        const scan = scanLeanSourceStrict({ path: rel, source: text.success });
        findings.push(...scan.findings);
        if (rel === "lakefile.lean") continue;
        scannedFiles += 1;
        for (const imp of scan.aeneasImports) aeneasSet.add(imp);
        const mod = fileToMod(rel);
        if (LEAN_IDENT_RE.test(mod)) localModulesSet.add(mod);
      }
    }
    return undefined;
  };
  const walkErr = walk(rootDir);
  if (walkErr !== undefined) return R.fail(walkErr);
  if (scannedFiles === 0 || localModulesSet.size === 0)
    return R.fail({
      code: "empty-proof-root",
      message: `No local .lean source files found in Lean proof root: ${rootDir}`,
    });
  return R.succeed({
    scannedFiles,
    scannedModules: A.sort([...localModulesSet], Order.String),
    findings,
    aeneasImports: A.sort([...aeneasSet], Order.String),
  });
};
