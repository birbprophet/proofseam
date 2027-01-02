import { Buffer } from "node:buffer";
import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import { homedir } from "node:os";
import { join, relative } from "node:path";

import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { decodeStrictUtf8, readUtf8Strict } from "../strict-utf8.ts";
import { LIVE_CLOCK, SPAWN_CTX } from "./proc-watchdog.ts";
import { lst, type ProcResult, sanitizedEnv } from "./proc.ts";
import { fileToMod } from "./rust-crate-lean-scripts.ts";
import { isForbiddenCrateAxiom, STRICT_LEAN_FLAGS } from "./rust-crate-lean.ts";

const MAX_TOOL_OUTPUT_BYTES = 16 * 1024 * 1024;

const collectStream = (
  s: Stream.Stream<Uint8Array, unknown>
): E.Effect<string, string> =>
  E.suspend(() => {
    let total = 0;
    const chunks: Array<Buffer> = [];
    return s.pipe(
      Stream.mapError((e) => (e instanceof Error ? e.message : String(e))),
      Stream.tap((c) => {
        total += c.byteLength;
        if (total > MAX_TOOL_OUTPUT_BYTES)
          return E.fail("Toolchain output exceeded maxBuffer");
        chunks.push(Buffer.from(c));
        return E.void;
      }),
      Stream.runDrain,
      E.flatMap(() =>
        E.try({
          try: () => decodeStrictUtf8(Buffer.concat(chunks)),
          catch: () => "Toolchain output contained invalid UTF-8",
        })
      )
    );
  });

export const runToolchainProc = (i: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string> | undefined;
  readonly input?: string | undefined;
  readonly timeoutMs?: number | undefined;
}): E.Effect<ProcResult> => {
  const timeoutMs = i.timeoutMs ?? 90_000;
  const stdin =
    i.input === undefined
      ? ("ignore" as const)
      : {
          stream: Stream.make(Buffer.from(i.input, "utf8")),
          endOnDone: true,
        };
  const run = E.scoped(
    E.gen(function* () {
      const sp = yield* ChildProcessSpawner.ChildProcessSpawner;
      const cmd = ChildProcess.make(i.cmd, [...i.args], {
        cwd: i.cwd,
        env: sanitizedEnv(i.env),
        extendEnv: false,
        windowsHide: true,
        killSignal: "SIGTERM",
        forceKillAfter: "150 millis",
        stdin,
        stdout: "pipe",
        stderr: "pipe",
      });
      const h = yield* sp
        .spawn(cmd)
        .pipe(E.mapError((e) => (e instanceof Error ? e.message : String(e))));
      const [stdout, stderr, status] = yield* E.all(
        [
          collectStream(h.stdout),
          collectStream(h.stderr),
          h.exitStatus.pipe(
            E.mapError((e) => (e instanceof Error ? e.message : String(e)))
          ),
        ],
        { concurrency: 3 }
      );
      if (status._tag === "Signaled")
        return {
          code: 1,
          stdout,
          stderr: `${stderr}\nterminated by signal ${String(status.signal)}`,
        };
      return { code: Number(status.code), stdout, stderr };
    })
  );
  return SPAWN_CTX.pipe(
    E.flatMap((ctx) =>
      E.provideContext(
        run.pipe(
          E.timeoutOption(timeoutMs),
          E.map((opt): ProcResult =>
            Option.isNone(opt)
              ? {
                  code: 1,
                  stdout: "",
                  stderr: `Timed out after ${String(timeoutMs)}ms`,
                  timedOut: true,
                }
              : opt.value
          ),
          E.catch((message) =>
            E.succeed<ProcResult>({ code: 1, stdout: "", stderr: message })
          )
        ),
        ctx
      )
    ),
    E.provideService(Clock.Clock, LIVE_CLOCK)
  );
};

export const DEFAULT_ALLOWED_AXIOMS = [
  "propext",
  "Classical.choice",
  "Quot.sound",
] as const;

export const LeanRootAuditErrorCode = S.Literals([
  "missing-proof-root",
  "empty-proof-root",
  "missing-lakefile",
  "symlink-rejected",
  "invalid-utf8",
  "forbidden-token",
  "lake-build-failed",
  "lake-warning",
  "print-axioms-failed",
  "forbidden-axiom",
  "disallowed-axiom",
  "missing-theorem",
  "non-local-theorem",
  "not-a-theorem",
  "protocol-error",
  "timeout",
]);
export type LeanRootAuditErrorCode = typeof LeanRootAuditErrorCode.Type;

export const LeanSourceFinding = S.Struct({
  path: S.String,
  line: S.Int,
  token: S.String,
});
export type LeanSourceFinding = typeof LeanSourceFinding.Type;

export const TheoremAxiomsEntry = S.Struct({
  theorem: S.String,
  axioms: S.Array(S.String),
});
export type TheoremAxiomsEntry = typeof TheoremAxiomsEntry.Type;

export const LeanProofRootAuditReport = S.Struct({
  ok: S.Boolean,
  rootDir: S.String,
  aeneasImports: S.Array(S.String),
  scannedFiles: S.Int,
  buildArgs: S.Array(S.String),
  theoremAxioms: S.Array(TheoremAxiomsEntry),
  findings: S.Array(LeanSourceFinding),
  errorCode: S.optionalKey(LeanRootAuditErrorCode),
  error: S.optionalKey(S.String),
});
export type LeanProofRootAuditReport = typeof LeanProofRootAuditReport.Type;

const LEAN_IDENT_RE =
  /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/u;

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

export const auditLeanProofRoot = (i: {
  readonly rootDir: string;
  readonly buildTargets?: ReadonlyArray<string> | undefined;
  readonly imports: ReadonlyArray<string>;
  readonly theorems: ReadonlyArray<string>;
  readonly allowedAxioms?: ReadonlyArray<string> | undefined;
  readonly lakeBin?: string | undefined;
  readonly timeoutMs?: number | undefined;
}): E.Effect<LeanProofRootAuditReport> =>
  E.gen(function* () {
    const buildArgsRes = buildLakeWfailArgs(i.buildTargets ?? []);
    const makeFail = (args: {
      readonly code: LeanRootAuditErrorCode;
      readonly error: string;
      readonly aeneasImports?: ReadonlyArray<string>;
      readonly scannedFiles?: number;
      readonly buildArgs?: ReadonlyArray<string>;
      readonly findings?: ReadonlyArray<LeanSourceFinding>;
    }): LeanProofRootAuditReport => ({
      ok: false,
      rootDir: i.rootDir,
      aeneasImports: [...(args.aeneasImports ?? [])],
      scannedFiles: args.scannedFiles ?? 0,
      buildArgs: [...(args.buildArgs ?? [])],
      theoremAxioms: [],
      findings: [...(args.findings ?? [])],
      errorCode: args.code,
      error: args.error,
    });
    if (R.isFailure(buildArgsRes))
      return makeFail({ code: "protocol-error", error: buildArgsRes.failure });
    const buildArgs = buildArgsRes.success;
    const rootSt = lst(i.rootDir);
    if (rootSt === undefined)
      return makeFail({
        code: "missing-proof-root",
        error: `Missing Lean proof root: ${i.rootDir}`,
        buildArgs,
      });
    if (rootSt.isSymbolicLink())
      return makeFail({
        code: "symlink-rejected",
        error: `Symlink rejected at Lean proof root: ${i.rootDir}`,
        buildArgs,
      });
    if (!rootSt.isDirectory())
      return makeFail({
        code: "missing-proof-root",
        error: `Lean proof root is not a directory: ${i.rootDir}`,
        buildArgs,
      });
    const tomlSt = lst(join(i.rootDir, "lakefile.toml"));
    const leanSt = lst(join(i.rootDir, "lakefile.lean"));
    if (tomlSt?.isSymbolicLink() === true || leanSt?.isSymbolicLink() === true)
      return makeFail({
        code: "symlink-rejected",
        error: `Symlink rejected for lakefile in ${i.rootDir}`,
        buildArgs,
      });
    const hasLakefile =
      (tomlSt !== undefined && tomlSt.isFile()) ||
      (leanSt !== undefined && leanSt.isFile());
    if (!hasLakefile)
      return makeFail({
        code: "missing-lakefile",
        error: `Missing lakefile.toml or lakefile.lean in ${i.rootDir}`,
        buildArgs,
      });
    const scan = scanLeanRootZeroSorry(i.rootDir);
    if (R.isFailure(scan))
      return makeFail({
        code: scan.failure.code,
        error: scan.failure.message,
        buildArgs,
      });
    if (
      scan.success.scannedFiles === 0 ||
      scan.success.scannedModules.length === 0
    )
      return makeFail({
        code: "empty-proof-root",
        error: `No local .lean source files found in Lean proof root: ${i.rootDir}`,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
      });
    if (scan.success.findings.length > 0) {
      const first = scan.success.findings[0];
      return makeFail({
        code: "forbidden-token",
        error: `Forbidden Lean token "${first?.token ?? ""}" in ${first?.path ?? ""}:${String(first?.line ?? 1)}`,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
        findings: scan.success.findings,
      });
    }
    const nonce = randomBytes(8).toString("hex");
    const scriptRes = renderPrintAxiomsScript({
      imports: i.imports,
      theorems: i.theorems,
      localModules: scan.success.scannedModules,
      nonce,
    });
    if (R.isFailure(scriptRes))
      return makeFail({
        code: "protocol-error",
        error: scriptRes.failure,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
      });
    const elanHome = sanitizedEnv()["ELAN_HOME"] ?? join(homedir(), ".elan");
    const lakeBin = i.lakeBin ?? join(elanHome, "bin", "lake");
    const timeoutMs = i.timeoutMs ?? 90_000;
    const tcPath = join(i.rootDir, "lean-toolchain");
    const tcRes = R.try(() => Str.trim(readUtf8Strict(tcPath)));
    const env =
      R.isSuccess(tcRes) && tcRes.success !== ""
        ? { ELAN_TOOLCHAIN: tcRes.success }
        : undefined;
    const buildRes = yield* runToolchainProc({
      cmd: lakeBin,
      args: buildArgs,
      cwd: i.rootDir,
      ...(env === undefined ? {} : { env }),
      timeoutMs,
    });
    const buildCheck = checkLakeWfailOutput(buildRes);
    if (R.isFailure(buildCheck))
      return makeFail({
        code: buildCheck.failure.code,
        error: buildCheck.failure.message,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
      });
    const axiomsRes = yield* runToolchainProc({
      cmd: lakeBin,
      args: ["env", "lean", ...STRICT_LEAN_FLAGS, "--stdin"],
      cwd: i.rootDir,
      ...(env === undefined ? {} : { env }),
      input: scriptRes.success,
      timeoutMs,
    });
    const parsed = parsePrintAxiomsOutput({
      result: axiomsRes,
      nonce,
      theorems: i.theorems,
      localModules: scan.success.scannedModules,
      allowedAxioms: i.allowedAxioms,
    });
    if (R.isFailure(parsed))
      return makeFail({
        code: parsed.failure.code,
        error: parsed.failure.message,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
      });
    return {
      ok: true,
      rootDir: i.rootDir,
      aeneasImports: [...scan.success.aeneasImports],
      scannedFiles: scan.success.scannedFiles,
      buildArgs: [...buildArgs],
      theoremAxioms: [...parsed.success],
      findings: [],
    };
  });
