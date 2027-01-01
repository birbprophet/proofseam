import * as Order from "effect/Order";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";

export const AnalyzeLang = S.Literals(["ts", "rust", "auto"]);
export type AnalyzeLang = typeof AnalyzeLang.Type;

export const RustStdFindingKind = S.Literals([
  "hashmap-nondeterminism",
  "wall-clock-or-os-rng",
  "float-equality-or-nan",
  "global-mutable-state",
  "unclosed-rust-token",
]);
export type RustStdFindingKind = typeof RustStdFindingKind.Type;

export interface RustStdFinding {
  readonly kind: RustStdFindingKind;
  readonly code: C.ProofseamDiagnosticCode;
  readonly file: string;
  readonly line: number;
  readonly column: number;
  readonly symbol: string;
  readonly message: string;
}

export type RustTokenKind =
  | "ident"
  | "number"
  | "str"
  | "char"
  | "lifetime"
  | "punct";

export interface RustToken {
  readonly kind: RustTokenKind;
  readonly text: string;
  readonly line: number;
  readonly column: number;
  readonly isFloat?: boolean | undefined;
  readonly isRaw?: boolean | undefined;
}

export interface RustLexResult {
  readonly tokens: ReadonlyArray<RustToken>;
  readonly closed: boolean;
  readonly unclosedLine?: number | undefined;
  readonly unclosedColumn?: number | undefined;
  readonly unclosedReason?: string | undefined;
}

const TS_SRC_RE = /\.(?:lean|[cm]?[jt]sx?)$/u;
const RUST_SRC_RE = /\.rs$/u;
const AUTO_SRC_RE = /\.(?:lean|rs|[cm]?[jt]sx?)$/u;

const TS_SKIP_DIRS: ReadonlySet<string> = new Set([
  ".git",
  ".lake",
  "node_modules",
  "dist",
]);
const RUST_SKIP_DIRS: ReadonlySet<string> = new Set([
  ".git",
  ".lake",
  "node_modules",
  "dist",
  "target",
]);
const TS_SKIP_RE = /(?:^|[\\/])(?:\.git|\.lake|node_modules|dist)(?:[\\/]|$)/u;
const RUST_SKIP_RE =
  /(?:^|[\\/])(?:\.git|\.lake|node_modules|dist|target)(?:[\\/]|$)/u;


export interface TypeAliasDef {
  readonly rhs: ReadonlyArray<RustToken>;
  readonly scopeId: number;
}

export type VarKind = "hash" | "float" | "nonfloat" | "other";

interface VarBinding {
  readonly pos: number;
  readonly kind: VarKind;
}

export interface ScopeNode {
  readonly parent: number;
  readonly aliases: Map<string, ReadonlyArray<string>>;
  readonly wildcards: Set<string>;
  readonly typeAliases: Map<string, TypeAliasDef>;
  readonly vars: Map<string, Array<VarBinding>>;
  readonly hashFields: Set<string>;
}

export interface ScopeTable {
  readonly nodes: ReadonlyArray<ScopeNode>;
  readonly tokenScope: ReadonlyArray<number>;
  readonly useRanges: ReadonlyArray<readonly [number, number]>;
}

export interface UseContext {
  readonly scopes: ScopeTable;
  readonly scopeId: number;
  readonly usePos?: number | undefined;
}

export interface RustPathHit {
  readonly segments: ReadonlyArray<string>;
  readonly end: number;
  readonly line: number;
  readonly column: number;
}

const MAX_TYPE_ALIAS_DEPTH = 16;

const HASH_CONTAINERS = new Set(["HashMap", "HashSet"]);
const HASH_CTORS = new Set(["new", "with_capacity", "default", "from"]);
const HASH_HASHER_CTORS = new Set(["with_hasher", "with_capacity_and_hasher"]);
const HASH_ITER_METHODS = new Set([
  "iter",
  "iter_mut",
  "into_iter",
  "into_keys",
  "into_values",
  "keys",
  "values",
  "values_mut",
  "drain",
]);
const SORT_METHODS = new Set([
  "sort",
  "sort_by",
  "sort_by_key",
  "sort_unstable",
  "sort_unstable_by",
  "sort_unstable_by_key",
]);
const SERIALIZE_FNS = new Set([
  "to_string",
  "to_string_pretty",
  "to_vec",
  "to_vec_pretty",
  "to_writer",
  "to_writer_pretty",
  "to_value",
  "serialize",
]);

const INTERIOR_MUT_TYPES = new Set([
  "Mutex",
  "RwLock",
  "RefCell",
  "Cell",
  "UnsafeCell",
  "AtomicBool",
  "AtomicI8",
  "AtomicI16",
  "AtomicI32",
  "AtomicI64",
  "AtomicIsize",
  "AtomicU8",
  "AtomicU16",
  "AtomicU32",
  "AtomicU64",
  "AtomicUsize",
  "AtomicPtr",
]);

const FLOAT_METHODS = new Set([
  "sqrt",
  "cbrt",
  "sin",
  "cos",
  "tan",
  "asin",
  "acos",
  "atan",
  "atan2",
  "sinh",
  "cosh",
  "tanh",
  "asinh",
  "acosh",
  "atanh",
  "ln",
  "ln_1p",
  "log",
  "log2",
  "log10",
  "exp",
  "exp2",
  "exp_m1",
  "powf",
  "powi",
  "floor",
  "ceil",
  "round",
  "trunc",
  "fract",
  "recip",
  "hypot",
  "to_radians",
  "to_degrees",
  "mul_add",
  "copysign",
]);

const NON_FLOAT_METHODS = new Set([
  "to_bits",
  "total_cmp",
  "partial_cmp",
  "cmp",
  "is_nan",
  "is_finite",
  "is_infinite",
  "is_normal",
  "is_subnormal",
  "is_sign_positive",
  "is_sign_negative",
  "classify",
  "len",
  "count",
  "is_empty",
  "to_string",
  "as_str",
  "as_bytes",
  "is_some",
  "is_none",
  "is_ok",
  "is_err",
]);

const FLOAT_NON_FLOAT_CAST_TYPES = new Set([
  "i8",
  "i16",
  "i32",
  "i64",
  "i128",
  "isize",
  "u8",
  "u16",
  "u32",
  "u64",
  "u128",
  "usize",
  "bool",
  "char",
]);

const FLOAT_HAZARD_CONSTS = new Set(["NAN", "INFINITY", "NEG_INFINITY"]);


const ARITH_OPS = new Set(["+", "-", "*", "/", "%"]);

const INT_SUFFIX_RE = /(?:[iu](?:8|16|32|64|128|size))$/u;

const CMP_BOUNDARY_PUNCT = new Set([
  ";",
  "{",
  "}",
  ",",
  "&&",
  "||",
  "=",
  "=>",
  "?",
  "..",
  "..=",
]);
const CMP_BOUNDARY_KEYWORDS = new Set([
  "if",
  "while",
  "return",
  "match",
  "else",
  "let",
  "in",
  "assert",
  "where",
]);


const SORT_FLOW_KEYWORDS = new Set([
  "if",
  "else",
  "match",
  "loop",
  "while",
  "for",
  "return",
  "break",
  "continue",
]);


const SAFE_SORT_ITER_METHODS = new Set([
  "keys",
  "values",
  "iter",
  "into_iter",
  "into_keys",
  "into_values",
]);

const SAFE_COLLECT_ADAPTERS = new Set([
  "copied",
  "cloned",
  "map",
  "filter",
  "filter_map",
  "inspect",
]);

const FORMAT_IDENT_DOLLAR_RE =
  /(?<![A-Za-z0-9_])(?:r#)?([A-Za-z_][A-Za-z0-9_]*)\$/gu;


const byCanonicalFinding = Order.combine(
  Order.mapInput(Order.Number, (f: RustStdFinding) => f.line),
  Order.combine(
    Order.mapInput(Order.String, (f: RustStdFinding) => f.code),
    Order.combine(
      Order.mapInput(Order.String, (f: RustStdFinding) => f.kind),
      Order.mapInput(Order.String, (f: RustStdFinding) => f.symbol)
    )
  )
);


export const rustStdConst = {
  ARITH_OPS,
  AUTO_SRC_RE,
  CMP_BOUNDARY_KEYWORDS,
  CMP_BOUNDARY_PUNCT,
  FLOAT_HAZARD_CONSTS,
  FLOAT_METHODS,
  FLOAT_NON_FLOAT_CAST_TYPES,
  FORMAT_IDENT_DOLLAR_RE,
  HASH_CONTAINERS,
  HASH_CTORS,
  HASH_HASHER_CTORS,
  HASH_ITER_METHODS,
  INT_SUFFIX_RE,
  INTERIOR_MUT_TYPES,
  MAX_TYPE_ALIAS_DEPTH,
  NON_FLOAT_METHODS,
  RUST_SKIP_DIRS,
  RUST_SKIP_RE,
  RUST_SRC_RE,
  SAFE_COLLECT_ADAPTERS,
  SAFE_SORT_ITER_METHODS,
  SERIALIZE_FNS,
  SORT_FLOW_KEYWORDS,
  SORT_METHODS,
  TS_SKIP_DIRS,
  TS_SKIP_RE,
  TS_SRC_RE,
  byCanonicalFinding,
};
