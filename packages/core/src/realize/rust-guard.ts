import {
  accessSync,
  closeSync,
  constants,
  existsSync,
  lstatSync,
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

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { sanitizedEnv } from "./proc.ts";
import { extractFunctionNamesAst, maskRustSource } from "./rust-syntax.ts";

export { sanitizedEnv };

export const RUST_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const RUST_TOOLCHAIN_CHANNEL = "1.98.0";

export const isolatedTempRoot = (): string => {
  const env = sanitizedEnv();
  const candidates = Arr.filter(
    [
      env["TMPDIR"],
      env["TEMP"],
      env["TMP"],
      "/tmp",
      join(homedir(), ".cache", "proofseam-stage"),
    ],
    (d): d is string => d !== undefined && d !== ""
  );
  for (const dir of candidates) {
    if (existsSync(dir) && statSync(dir).isDirectory())
      return realpathSync(dir);
  }
  const fallback = join(homedir(), ".cache", "proofseam-stage");
  mkdirSync(fallback, { recursive: true, mode: 0o700 });
  return realpathSync(fallback);
};

export const isExecFile = (p: string): boolean => {
  const opened = Result.try(() => {
    accessSync(p, constants.X_OK);
    const real = realpathSync(p);
    if (!statSync(real).isFile()) return undefined;
    return openSync(real, "r");
  });
  if (Result.isFailure(opened) || opened.success === undefined) return false;
  const fd = opened.success;
  const read = Result.try(() => {
    const buf = Buffer.alloc(4);
    if (readSync(fd, buf, 0, 4, 0) < 4) return false;
    const b0 = buf[0] ?? 0;
    const b1 = buf[1] ?? 0;
    const b2 = buf[2] ?? 0;
    const b3 = buf[3] ?? 0;
    const isElf = b0 === 0x7f && b1 === 0x45 && b2 === 0x4c && b3 === 0x46;
    const isMachO =
      (b0 === 0xcf && b1 === 0xfa && b2 === 0xed && b3 === 0xfe) ||
      (b0 === 0xfe && b1 === 0xed && b2 === 0xfa && b3 === 0xcf) ||
      (b0 === 0xce && b1 === 0xfa && b2 === 0xed && b3 === 0xfe) ||
      (b0 === 0xfe && b1 === 0xed && b2 === 0xfa && b3 === 0xce) ||
      (b0 === 0xca && b1 === 0xfe && b2 === 0xba && b3 === 0xbe) ||
      (b0 === 0xbe && b1 === 0xba && b2 === 0xfe && b3 === 0xca);
    const isPe = b0 === 0x4d && b1 === 0x5a;
    return isElf || isMachO || isPe;
  });
  Result.try(() => {
    closeSync(fd);
  });
  return Result.isSuccess(read) ? read.success : false;
};

export const resolveExecutable = (nameOrPath: string): string | undefined => {
  if (Str.includes("/")(nameOrPath) || Str.includes("\\")(nameOrPath))
    return isExecFile(nameOrPath) ? resolve(nameOrPath) : undefined;
  const pathStr = sanitizedEnv()["PATH"] ?? "";
  for (const dir of Arr.filter(Str.split(delimiter)(pathStr), Boolean)) {
    const candidate = join(dir, nameOrPath);
    if (isExecFile(candidate)) return resolve(candidate);
  }
  return undefined;
};

export const elanBin = (name: string): string => {
  const p = join(homedir(), ".elan", "bin", name);
  return existsSync(p) ? p : name;
};

const FORBIDDEN_PATH_SEG = /(?:^|[/\\])(?:\.git|node_modules)(?:[/\\]|$)/iu;

const insideRel = (rel: string): boolean =>
  rel !== "" &&
  rel !== ".." &&
  !Str.startsWith(`..${sep}`)(rel) &&
  !isAbsolute(rel) &&
  !FORBIDDEN_PATH_SEG.test(rel);

export const resolveInsideWorkspace = (i: {
  readonly root: string;
  readonly relPath: string;
}): string | undefined => {
  if (isAbsolute(i.relPath) || Str.includes("\0")(i.relPath)) return undefined;
  if (!existsSync(i.root)) return undefined;
  const realRoot = realpathSync(i.root);
  const lexical = resolve(realRoot, i.relPath);
  if (!insideRel(relative(realRoot, lexical))) return undefined;
  const tail: Array<string> = [];
  let cursor = lexical;
  while (lstatSync(cursor, { throwIfNoEntry: false }) === undefined) {
    const parent = dirname(cursor);
    if (parent === cursor) return undefined;
    tail.unshift(relative(parent, cursor));
    cursor = parent;
  }
  return Result.getOrUndefined(
    Result.try(() => {
      const resolvedBase = realpathSync(cursor);
      const realFull = join(resolvedBase, ...tail);
      return insideRel(relative(realRoot, realFull)) ? realFull : undefined;
    })
  );
};

const stripRustStrings = (src: string): string =>
  maskRustSource({ src, allowErrors: true, keepQuotes: true }) ?? src;

const FORBIDDEN_RUST_ATTR =
  /\b(?:allow|expect|path|cfg|cfg_attr|derive|link|export_name|no_mangle|proc_macro|global_asm)\b/u;
const FORBIDDEN_RUST_BODY =
  /(?:^|[^\w])(?:unsafe|mod|extern|macro_rules|use)\b|(?:r#|(?<![\w#])(?!(?:if|while|match|return|break|yield|in|for|loop)\b))[A-Za-z_][A-Za-z0-9_]*\s*!\s*[[({]/u;

const NON_PRINTABLE_ASCII = /[^\t\n\r\x20-\x7E]/u;

export const validateRustSource = (code: string): string | undefined => {
  if (NON_PRINTABLE_ASCII.test(code))
    return "Forbidden non-ASCII or control character in Rust source";
  if (/\/\/|\/\*/u.test(code)) return "Forbidden Rust comment";
  const stripped = stripRustStrings(code);
  const lead = Str.replace(/^(?:[ \t]*\r?\n)*/u, "")(stripped);
  if (!/^#!\[no_std\][ \t]*(?:\r?\n|$)/u.test(lead))
    return "Rust source must declare #![no_std]";
  const afterNoStd = Str.replace(
    /^#!\[no_std\][ \t]*\r?\n(?:[ \t]*\r?\n)*/u,
    ""
  )(lead);
  if (!/^#!\[forbid\(unsafe_code\)\][ \t]*(?:\r?\n|$)/u.test(afterNoStd))
    return "Rust source must declare #![forbid(unsafe_code)]";
  const body = Str.replace(
    /^#!\[forbid\(unsafe_code\)\][ \t]*(?:\r?\n|$)/u,
    ""
  )(afterNoStd);
  for (let i = 0; i < stripped.length; i += 1) {
    if (stripped[i] !== "#") continue;
    let j = i + 1;
    while (/\s/u.test(stripped[j] ?? "")) j += 1;
    if (stripped[j] === "!") j += 1;
    while (/\s/u.test(stripped[j] ?? "")) j += 1;
    if (stripped[j] !== "[") continue;
    let depth = 0;
    const start = j + 1;
    while (j < stripped.length) {
      if (stripped[j] === "[") depth += 1;
      else if (stripped[j] === "]") {
        depth -= 1;
        if (depth === 0) break;
      }
      j += 1;
    }
    if (depth !== 0) return "Malformed Rust attribute";
    if (FORBIDDEN_RUST_ATTR.test(Str.slice(start, j)(stripped)))
      return "Forbidden Rust attribute, cfg, or lint escape";
    i = j;
  }
  if (FORBIDDEN_RUST_BODY.test(body))
    return "Forbidden Rust unsafe, cfg, macro, or module escape";
  return undefined;
};

export interface RustFunctionCoverage {
  readonly policy: "strict" | "disclose";
  readonly definedFunctions: ReadonlyArray<string>;
  readonly provenFunctions: ReadonlyArray<string>;
  readonly uncoveredFunctions: ReadonlyArray<string>;
  readonly missingProvenFunctions: ReadonlyArray<string>;
}

export const extractRustFunctionNames = (code: string): ReadonlyArray<string> =>
  Arr.dedupe(Arr.sort(extractFunctionNamesAst({ code }), Order.String));

export const extractQualifiedRustFunctionNames = (i: {
  readonly code: string;
  readonly modulePath: ReadonlyArray<string>;
}): ReadonlyArray<string> =>
  Arr.dedupe(Arr.sort(extractFunctionNamesAst(i), Order.String));

export const auditRustFunctionCoverage = (i: {
  readonly code: string;
  readonly provenFunctions: ReadonlyArray<string>;
  readonly policy?: "strict" | "disclose";
}): RustFunctionCoverage => {
  const def = extractRustFunctionNames(i.code);
  const defSet = new Set(def);
  const exp = Arr.dedupe(Arr.sort(i.provenFunctions, Order.String));
  const expSet = new Set(exp);
  return Object.freeze({
    policy: i.policy ?? "strict",
    definedFunctions: Object.freeze(def),
    provenFunctions: Object.freeze(Arr.filter(def, (n) => expSet.has(n))),
    uncoveredFunctions: Object.freeze(Arr.filter(def, (n) => !expSet.has(n))),
    missingProvenFunctions: Object.freeze(
      Arr.filter(exp, (n) => !defSet.has(n))
    ),
  });
};
