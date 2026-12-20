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
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { runProcAsync, sanitizedEnv } from "./proc.ts";
import { extractFunctionNamesAst, maskRustSource } from "./rust-syntax.ts";

export { sanitizedEnv };

export const RUST_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const RUST_TOOLCHAIN_CHANNEL = "1.98.0";

export interface ProbedLeanBinary {
  readonly binary: string;
  readonly commit: string;
  readonly kernelVersion: string;
}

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

export const probeLeanBinary = (i: {
  readonly leanSpec: string;
  readonly cwd: string;
}): Effect.Effect<ProbedLeanBinary | undefined> =>
  Effect.gen(function* () {
    const binary = resolveExecutable(i.leanSpec);
    if (binary === undefined) return undefined;
    const ver = yield* runProcAsync({
      cmd: binary,
      args: ["--version"],
      cwd: i.cwd,
      env: { ELAN_TOOLCHAIN: RUST_LEAN_TOOLCHAIN },
      envMode: "sanitized",
      timeoutMs: 90_000,
    }).pipe(
      Effect.catch((err) =>
        Effect.succeed({ code: 1, stdout: "", stderr: err.message })
      )
    );
    const m =
      /^Lean \(version 4\.36\.0,[^)]*\bcommit ([0-9a-f]{7,40})\b/mu.exec(
        ver.stdout
      );
    if (ver.code !== 0 || m === null) return undefined;
    const commit = m[1] ?? "unknown";
    return {
      binary,
      commit,
      kernelVersion: `leanchecker:4.36.0+${Str.slice(0, 12)(commit)}`,
    };
  });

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

export const findAncestorCargoConfig = (dir: string): string | undefined => {
  let cursor = existsSync(dir) ? realpathSync(dir) : resolve(dir);
  for (;;) {
    for (const name of ["config.toml", "config"]) {
      const candidate = join(cursor, ".cargo", name);
      if (lstatSync(candidate, { throwIfNoEntry: false }) !== undefined)
        return candidate;
    }
    const parent = dirname(cursor);
    if (parent === cursor) return undefined;
    cursor = parent;
  }
};

const FORBIDDEN_LEAN =
  /(?<!(?:^|[^\w.'])\d+)#|#(?!\d+(?:$|[^\w.']))|--|\/-|[«»]|\b(?:sorry|sorryAx|admit|axiom|opaque|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|trustCompiler|run_cmd|run_elab|run_meta|run_tac|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|notation|notation3|binder_predicate|infix|infixl|infixr|prefix|postfix|local|scoped|instance|export|initialize|builtin_initialize|set_option|extern|implemented_by|init|builtin_init|addDecl|include_str|by_elab|IO|System|FilePath|Lean)\b/u;

export const validateLeanProofSource = (i: {
  readonly proofSrc: string;
  readonly aeneasModuleName: string;
}): string | undefined => {
  if (FORBIDDEN_LEAN.test(i.proofSrc)) return "Forbidden Lean syntax in proof";
  if (/^\s*(?:prelude|module)\b/u.test(i.proofSrc))
    return "Forbidden Lean import in proof: prelude/module header rejected";
  const allowed = new Set<string>([
    i.aeneasModuleName,
    "proofseam.arith",
    "Aeneas",
  ]);
  const headerImports = new Set<string>();
  let cursor = i.proofSrc;
  for (;;) {
    cursor = Str.replace(/^\s+/u, "")(cursor);
    if (/^(?:prelude|module|public|meta)\b/u.test(cursor))
      return "Forbidden Lean import in proof: prelude/module header rejected";
    if (!/^import\b/u.test(cursor)) break;
    cursor = Str.slice("import".length)(cursor);
    const target =
      /^\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?=\s|$)/u.exec(
        cursor
      );
    if (target === null) return "Forbidden Lean import in proof";
    const mod = target[1] ?? "";
    if (!allowed.has(mod)) return "Forbidden Lean import in proof";
    headerImports.add(mod);
    cursor = Str.slice(target[0].length)(cursor);
  }
  if (/\bimport\b/u.test(cursor)) return "Forbidden Lean import in proof";
  if (
    !headerImports.has(i.aeneasModuleName) ||
    !headerImports.has("proofseam.arith")
  )
    return "Missing required Lean import in proof";
  return undefined;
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
