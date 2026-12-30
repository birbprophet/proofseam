import {
  accessSync,
  closeSync,
  constants,
  existsSync,
  mkdirSync,
  openSync,
  readSync,
  realpathSync,
  statSync,
} from "node:fs";
import { homedir } from "node:os";
import {
  delimiter,
  dirname,
  isAbsolute,
  join,
  relative,
  resolve,
  sep,
} from "node:path";

import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/String";

import {
  appendFallbackToolPath,
  fallbackToolDirs,
  resolveStagedExec,
} from "../staged-exec.ts";
import { lst, sanitizedEnv, sortedUnique } from "./proc.ts";
import {
  extractFunctionNamesAst,
  inspectCrateRootAttrsAst,
  maskRustSource,
  type RustCrateRootAttrs,
} from "./rust-syntax.ts";

export { sanitizedEnv };
export const RUST_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const RUST_TOOLCHAIN_CHANNEL = "1.100.1";

export const isolatedTempRoot = (): string => {
  const env = sanitizedEnv();
  const fb = join(homedir(), ".cache", "proofseam-stage");
  for (const d of [env["TMPDIR"], env["TEMP"], env["TMP"], "/tmp", fb])
    if (d && existsSync(d) && statSync(d).isDirectory()) return realpathSync(d);
  mkdirSync(fb, { recursive: true, mode: 0o700 });
  return realpathSync(fb);
};

const MACHO = new Set([
  0xcffaedfe, 0xfeedfacf, 0xcefaedfe, 0xfeedface, 0xcafebabe, 0xbebafeca,
]);
export const isExecFile = (p: string): boolean => {
  const op = R.try(() => {
    accessSync(p, constants.X_OK);
    const real = realpathSync(p);
    return statSync(real).isFile() ? openSync(real, "r") : undefined;
  });
  if (R.isFailure(op) || op.success === undefined) return false;
  const fd = op.success;
  const rd = R.try(() => {
    const b = Buffer.alloc(4);
    if (readSync(fd, b, 0, 4, 0) < 4) return false;
    const m = b.readUInt32BE(0);
    return m === 0x7f454c46 || MACHO.has(m) || b.readUInt16BE(0) === 0x4d5a;
  });
  R.try(() => closeSync(fd));
  return (
    R.isSuccess(rd) && rd.success && R.isSuccess(resolveStagedExec(resolve(p)))
  );
};

export const resolveExecutable = (nm: string): string | undefined => {
  if (S.includes("/")(nm) || S.includes("\\")(nm))
    return isExecFile(nm) ? resolve(nm) : undefined;
  const env = sanitizedEnv();
  const search = appendFallbackToolPath({
    pathEnv: env["PATH"],
    home: env["HOME"],
  });
  for (const d of A.filter(S.split(delimiter)(search), Boolean))
    if (isExecFile(join(d, nm))) return resolve(join(d, nm));
  return undefined;
};

export const elanBin = (nm: string): string => {
  const onPath = resolveExecutable(nm);
  if (onPath !== undefined) return onPath;
  const [, elanDir] = fallbackToolDirs(sanitizedEnv()["HOME"]);
  if (elanDir !== undefined) {
    const p = join(elanDir, nm);
    if (existsSync(p)) return p;
  }
  return nm;
};

const BAD_SEG = /(?:^|[/\\])(?:\.git|node_modules)(?:[/\\]|$)/iu;
const inRel = (rel: string) =>
  rel !== "" &&
  rel !== ".." &&
  !S.startsWith(`..${sep}`)(rel) &&
  !isAbsolute(rel) &&
  !BAD_SEG.test(rel);

export const resolveInsideWorkspace = (i: {
  readonly root: string;
  readonly relPath: string;
}): string | undefined => {
  if (
    isAbsolute(i.relPath) ||
    S.includes("\0")(i.relPath) ||
    !existsSync(i.root)
  )
    return undefined;
  const rr = realpathSync(i.root);
  const lex = resolve(rr, i.relPath);
  if (!inRel(relative(rr, lex))) return undefined;
  const tail: Array<string> = [];
  let cur = lex;
  while (!lst(cur)) {
    const par = dirname(cur);
    if (par === cur) return undefined;
    tail.unshift(relative(par, cur));
    cur = par;
  }
  return R.getOrUndefined(
    R.try(() => {
      const full = join(realpathSync(cur), ...tail);
      return inRel(relative(rr, full)) ? full : undefined;
    })
  );
};

const firstBadRustAttr = (
  s: string,
  bad: (attr: string) => boolean
): string | undefined => {
  for (const m of S.matchAll(/#\s*!?\s*\[/gu)(s)) {
    const st = (m.index ?? 0) + m[0].length;
    let [j, d] = [st, 1];
    while (j < s.length && d > 0)
      d += (s[j] === "[" ? 1 : 0) - (s[j++] === "]" ? 1 : 0);
    if (d !== 0) return "";
    const a = S.slice(st, j - 1)(s);
    if (bad(a)) return a;
  }
  return undefined;
};

const BAD_ATTR =
  /\b(?:allow|expect|path|cfg|cfg_attr|derive|link|export_name|no_mangle|proc_macro|global_asm)\b/u;
const BAD_BODY =
  /(?:^|[^\w])(?:unsafe|mod|extern|macro_rules|use)\b|(?:r#|(?<![\w#])(?!(?:if|while|match|return|break|yield|in|for|loop)\b))[A-Za-z_][A-Za-z0-9_]*\s*!\s*[[({]/u;
const NON_ASCII = /[^\t\n\r\x20-\x7E]/u;

export type RustCrateScopeReport = RustCrateRootAttrs;

export const inspectRustCrateScope = (code: string): RustCrateScopeReport =>
  NON_ASCII.test(code)
    ? Object.freeze({
        parseOk: false,
        hasNoStd: false,
        hasForbidUnsafeCode: false,
        headerAttributes: Object.freeze([]),
      })
    : inspectCrateRootAttrsAst(code);

export const validateRustCrateScope = (i: {
  readonly code: string;
  readonly requireNoStd?: boolean | undefined;
  readonly requireForbidUnsafeCode?: boolean | undefined;
}): string | undefined => {
  const scope = inspectRustCrateScope(i.code);
  if (!scope.parseOk) return "Malformed Rust crate root";
  if ((i.requireNoStd ?? true) && !scope.hasNoStd)
    return "Rust source must declare #![no_std]";
  if ((i.requireForbidUnsafeCode ?? true) && !scope.hasForbidUnsafeCode)
    return "Rust source must declare #![forbid(unsafe_code)]";
  return undefined;
};

export const validateRustSource = (code: string): string | undefined => {
  if (NON_ASCII.test(code))
    return "Forbidden non-ASCII or control character in Rust source";
  if (/\/\/|\/\*/u.test(code)) return "Forbidden Rust comment";
  const scopeErr = validateRustCrateScope({ code });
  if (scopeErr !== undefined) return scopeErr;
  const st =
    maskRustSource({ src: code, allowErrors: true, keepQuotes: true }) ?? code;
  const body = S.replace(
    /^(?:\s*#!\[(?:no_std|forbid\(unsafe_code\))\][ \t]*(?:\r?\n|$))+/u,
    ""
  )(st);
  const attr = firstBadRustAttr(st, (a) => BAD_ATTR.test(a));
  if (attr === "") return "Malformed Rust attribute";
  if (attr !== undefined)
    return "Forbidden Rust attribute, cfg, or lint escape";
  return BAD_BODY.test(body)
    ? "Forbidden Rust unsafe, cfg, macro, or module escape"
    : undefined;
};

export interface RustFunctionCoverage {
  readonly policy: "strict" | "disclose";
  readonly definedFunctions: ReadonlyArray<string>;
  readonly provenFunctions: ReadonlyArray<string>;
  readonly uncoveredFunctions: ReadonlyArray<string>;
  readonly missingProvenFunctions: ReadonlyArray<string>;
}

const buildCoverage = (
  policy: "strict" | "disclose",
  def: ReadonlyArray<string>,
  exp: ReadonlyArray<string>
): RustFunctionCoverage => {
  const [ds, es] = [new Set(def), new Set(exp)];
  return Object.freeze({
    policy,
    definedFunctions: Object.freeze(def),
    provenFunctions: Object.freeze(A.filter(def, (n) => es.has(n))),
    uncoveredFunctions: Object.freeze(A.filter(def, (n) => !es.has(n))),
    missingProvenFunctions: Object.freeze(A.filter(exp, (n) => !ds.has(n))),
  });
};

export const guardOps = { firstBadRustAttr, buildCoverage };

export const extractRustFunctionNames = (code: string): ReadonlyArray<string> =>
  sortedUnique(extractFunctionNamesAst({ code }));
export const extractQualifiedRustFunctionNames = (i: {
  readonly code: string;
  readonly modulePath: ReadonlyArray<string>;
}): ReadonlyArray<string> => sortedUnique(extractFunctionNamesAst(i));
export const auditRustFunctionCoverage = (i: {
  readonly code: string;
  readonly provenFunctions: ReadonlyArray<string>;
  readonly policy?: "strict" | "disclose";
}): RustFunctionCoverage =>
  buildCoverage(
    i.policy ?? "strict",
    extractRustFunctionNames(i.code),
    sortedUnique(i.provenFunctions)
  );
