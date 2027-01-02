import * as A from "effect/Array";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { ProcResult } from "../proc.ts";
import { isForbiddenCrateAxiom } from "../rust-crate-lean.ts";
import {
  DEFAULT_ALLOWED_AXIOMS,
  LEAN_IDENT_RE,
  type LeanRootAuditErrorCode,
  type TheoremAxiomsEntry,
} from "./types.ts";

export const buildLakeWfailArgs = (
  targets: ReadonlyArray<string> = []
): R.Result<ReadonlyArray<string>, string> => {
  for (const target of targets) {
    if (!LEAN_IDENT_RE.test(target))
      return R.fail(`Invalid Lake build target: ${target}`);
  }
  return R.succeed(["--wfail", "build", ...targets]);
};

export const checkLakeWfailOutput = (
  result: ProcResult
): R.Result<
  void,
  { readonly code: LeanRootAuditErrorCode; readonly message: string }
> => {
  if (result.timedOut === true)
    return R.fail({
      code: "timeout",
      message: "lake --wfail build timed out",
    });
  if (Str.includes("\0")(result.stdout) || Str.includes("\0")(result.stderr))
    return R.fail({
      code: "protocol-error",
      message: "lake --wfail build output contained NUL byte",
    });
  if (result.code !== 0)
    return R.fail({
      code: "lake-build-failed",
      message: `lake --wfail build failed (exit ${String(result.code)}): ${Str.trim(`${result.stderr}\n${result.stdout}`)}`,
    });
  const combined = `${result.stdout}\n${result.stderr}`;
  if (/\bwarning:/iu.test(combined))
    return R.fail({
      code: "lake-warning",
      message: `lake --wfail build emitted a warning: ${Str.trim(combined)}`,
    });
  return R.succeed(undefined);
};

const NONCE_RE = /^[A-Za-z0-9_]+$/u;

export const renderPrintAxiomsScript = (i: {
  readonly imports: ReadonlyArray<string>;
  readonly theorems: ReadonlyArray<string>;
  readonly localModules: ReadonlyArray<string>;
  readonly nonce: string;
}): R.Result<string, string> => {
  if (i.imports.length === 0)
    return R.fail("At least one Lean module import is required");
  if (i.theorems.length === 0)
    return R.fail("At least one theorem name is required for #print axioms");
  if (i.localModules.length === 0)
    return R.fail("At least one scanned local Lean module is required");
  if (!NONCE_RE.test(i.nonce))
    return R.fail(`Invalid #print axioms nonce: ${i.nonce}`);
  for (const imp of i.imports)
    if (!LEAN_IDENT_RE.test(imp))
      return R.fail(`Invalid Lean import module name: ${imp}`);
  for (const thm of i.theorems)
    if (!LEAN_IDENT_RE.test(thm))
      return R.fail(`Invalid Lean theorem name: ${thm}`);
  for (const mod of i.localModules)
    if (!LEAN_IDENT_RE.test(mod))
      return R.fail(`Invalid local Lean module name: ${mod}`);
  const metaFn = `psAxMeta${i.nonce}`;
  const lines: Array<string> = [
    "import Lean.CoreM",
    ...A.map(i.imports, (m) => `import ${m}`),
    `def ${metaFn} (idx : _root_.Nat) (thm : _root_.String) : _root_.Lean.Core.CoreM _root_.Unit := do`,
    "  let env ← _root_.Lean.MonadEnv.getEnv",
    '  let nm := (_root_.String.splitOn thm ".").foldl _root_.Lean.Name.str _root_.Lean.Name.anonymous',
    "  let kind := match _root_.Lean.Environment.find? env nm with",
    '    | _root_.Option.some (.thmInfo _) => "theorem"',
    '    | _root_.Option.some _ => "non-theorem"',
    '    | _root_.Option.none => "missing"',
    "  let mod := match _root_.Lean.Environment.getModuleIdxFor? env nm with",
    "    | _root_.Option.some midx =>",
    "      if h : midx.toNat < env.header.moduleNames.size then",
    "        _root_.ToString.toString (env.header.moduleNames[midx.toNat])",
    '      else ""',
    '    | _root_.Option.none => ""',
    `  _root_.IO.println s!"AX_META:${i.nonce}:{idx}:{thm}:{kind}:{mod}"`,
  ];
  for (const [idx, thm] of i.theorems.entries()) {
    lines.push(
      `#eval _root_.IO.println "AX_BEGIN:${i.nonce}:${String(idx)}:${thm}"`
    );
    lines.push(`#eval ${metaFn} ${String(idx)} "${thm}"`);
    lines.push(`#print axioms _root_.${thm}`);
    lines.push(`#eval _root_.IO.println "AX_END:${i.nonce}:${String(idx)}"`);
  }
  lines.push(
    `#eval _root_.IO.println "AX_DONE:${i.nonce}:${String(i.theorems.length)}"`
  );
  return R.succeed(`${A.join(lines, "\n")}\n`);
};

export const parsePrintAxiomsOutput = (i: {
  readonly result: ProcResult;
  readonly nonce: string;
  readonly theorems: ReadonlyArray<string>;
  readonly localModules: ReadonlyArray<string>;
  readonly allowedAxioms?: ReadonlyArray<string> | undefined;
}): R.Result<
  ReadonlyArray<TheoremAxiomsEntry>,
  { readonly code: LeanRootAuditErrorCode; readonly message: string }
> => {
  const err = (code: LeanRootAuditErrorCode, message: string) =>
    R.fail({ code, message });
  const r = i.result;
  if (i.theorems.length === 0)
    return err("missing-theorem", "At least one theorem is required");
  if (i.localModules.length === 0)
    return err(
      "empty-proof-root",
      "At least one scanned local Lean module is required"
    );
  if (r.timedOut === true) return err("timeout", "#print axioms timed out");
  if (Str.includes("\0")(r.stdout) || Str.includes("\0")(r.stderr))
    return err("protocol-error", "#print axioms output contained NUL byte");
  if (r.code !== 0) {
    const detail = Str.trim(`${r.stderr}\n${r.stdout}`);
    return err(
      /unknown (?:constant|identifier)/iu.test(detail)
        ? "missing-theorem"
        : "print-axioms-failed",
      `#print axioms failed: ${detail}`
    );
  }
  if (Str.trim(r.stderr) !== "")
    return err(
      "print-axioms-failed",
      `#print axioms emitted stderr: ${Str.trim(r.stderr)}`
    );
  const norm = Str.replace(/\r\n/gu, "\n")(r.stdout);
  if (!Str.endsWith("\n")(norm))
    return err("protocol-error", "#print axioms output is truncated");
  const lines: ReadonlyArray<string> = Str.split("\n")(Str.slice(0, -1)(norm));
  const totalLines = lines.length;
  if (A.some(lines, (line) => /\bwarning:/iu.test(line)))
    return err("lake-warning", "#print axioms emitted a warning");
  const localSet = new Set(i.localModules);
  const allowed = new Set(i.allowedAxioms ?? DEFAULT_ALLOWED_AXIOMS);
  const entries: Array<TheoremAxiomsEntry> = [];
  let cursor = 0;
  for (let idx = 0; idx < i.theorems.length; idx += 1) {
    const thm = i.theorems[idx] ?? "";
    const beginMarker = `AX_BEGIN:${i.nonce}:${String(idx)}:${thm}`;
    const metaPrefix = `AX_META:${i.nonce}:${String(idx)}:${thm}:`;
    const endMarker = `AX_END:${i.nonce}:${String(idx)}`;
    if (lines[cursor] !== beginMarker)
      return err(
        "protocol-error",
        `#print axioms missing or out-of-order BEGIN marker for ${thm}`
      );
    cursor += 1;
    const metaLine = lines[cursor] ?? "";
    if (!Str.startsWith(metaPrefix)(metaLine))
      return err(
        "protocol-error",
        `#print axioms missing or out-of-order META marker for ${thm}`
      );
    const metaParts = Str.split(":")(Str.slice(metaPrefix.length)(metaLine));
    if (metaParts.length !== 2)
      return err(
        "protocol-error",
        `#print axioms malformed META marker for ${thm}: ${metaLine}`
      );
    const kind = metaParts[0];
    const definingMod = metaParts[1] ?? "";
    if (kind === "missing")
      return err("missing-theorem", `Theorem ${thm} missing from environment`);
    if (kind === "non-theorem")
      return err(
        "not-a-theorem",
        `Declaration ${thm} is not a Lean theorem or lemma`
      );
    if (kind !== "theorem")
      return err(
        "protocol-error",
        `#print axioms unexpected declaration kind for ${thm}: ${kind}`
      );
    if (!LEAN_IDENT_RE.test(definingMod))
      return err(
        "protocol-error",
        `#print axioms reported invalid defining module for ${thm}: ${definingMod}`
      );
    if (!localSet.has(definingMod))
      return err(
        "non-local-theorem",
        `Theorem ${thm} is defined in non-local module ${definingMod}`
      );
    cursor += 1;
    const bodyLines: Array<string> = [];
    while (cursor < totalLines) {
      const current = lines[cursor] ?? "";
      if (current === endMarker) break;
      bodyLines.push(Str.trim(current));
      cursor += 1;
    }
    if (cursor >= totalLines || lines[cursor] !== endMarker)
      return err(
        "protocol-error",
        `#print axioms missing END marker for ${thm}`
      );
    cursor += 1;
    const body = Str.trim(A.join(bodyLines, " "));
    const noneLine = `'${thm}' does not depend on any axioms`;
    if (body === noneLine) {
      entries.push({ theorem: thm, axioms: [] });
      continue;
    }
    const depPrefix = `'${thm}' depends on axioms: [`;
    if (!Str.startsWith(depPrefix)(body) || !Str.endsWith("]")(body))
      return err(
        "protocol-error",
        `#print axioms unparseable output for ${thm}: ${body}`
      );
    const inner = Str.trim(Str.slice(depPrefix.length, -1)(body));
    if (inner === "")
      return err(
        "protocol-error",
        `#print axioms reported empty axiom list for ${thm}`
      );
    const seen = new Set<string>();
    const axioms: Array<string> = [];
    for (const rawAx of Str.split(",")(inner)) {
      const ax = Str.trim(rawAx);
      if (!LEAN_IDENT_RE.test(ax))
        return err(
          "protocol-error",
          `#print axioms reported invalid axiom identifier: ${ax}`
        );
      if (seen.has(ax))
        return err(
          "protocol-error",
          `#print axioms reported duplicate axiom: ${ax}`
        );
      if (isForbiddenCrateAxiom(ax))
        return err(
          "forbidden-axiom",
          `#print axioms reported forbidden axiom ${ax} for ${thm}`
        );
      if (!allowed.has(ax))
        return err(
          "disallowed-axiom",
          `#print axioms reported disallowed axiom ${ax} for ${thm}`
        );
      seen.add(ax);
      axioms.push(ax);
    }
    entries.push({ theorem: thm, axioms });
  }
  const doneMarker = `AX_DONE:${i.nonce}:${String(i.theorems.length)}`;
  if (cursor !== totalLines - 1 || lines[cursor] !== doneMarker)
    return err(
      "protocol-error",
      "#print axioms missing or unexpected trailing output"
    );
  return R.succeed(entries);
};
