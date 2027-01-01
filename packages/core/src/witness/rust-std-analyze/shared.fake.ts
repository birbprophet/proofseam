import {
  analyzeRustStdSource,
  type RustStdFindingKind,
} from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

export const TIMEOUT = 60_000;

export const kindsOf = (source: string) =>
  Arr.map(
    analyzeRustStdSource({ source, filename: "src/lib.rs" }),
    (f) => [f.line, f.kind, f.code] as const
  );

export const HAZARD_SNIPPETS: ReadonlyArray<{
  readonly name: string;
  readonly snippet: string;
  readonly kind: RustStdFindingKind;
  readonly code: "PROOFSEAM_NONDETERMINISM" | "PROOFSEAM_UNSAFE_CODE";
}> = [
  {
    name: "hashmap-new",
    snippet: "let _m = HashMap::new();",
    kind: "hashmap-nondeterminism",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "hashset-with-capacity",
    snippet: "let _s = HashSet::with_capacity(8);",
    kind: "hashmap-nondeterminism",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "system-time",
    snippet: "let _t = std::time::SystemTime::now();",
    kind: "wall-clock-or-os-rng",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "instant-now",
    snippet: "let _t = std::time::Instant::now();",
    kind: "wall-clock-or-os-rng",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "thread-rng",
    snippet: "let _r = rand::thread_rng();",
    kind: "wall-clock-or-os-rng",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "rand-rng",
    snippet: "let _r = rand::rng();",
    kind: "wall-clock-or-os-rng",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "os-rng",
    snippet: "let _r = OsRng;",
    kind: "wall-clock-or-os-rng",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "getrandom",
    snippet: "let _ = getrandom(&mut buf);",
    kind: "wall-clock-or-os-rng",
    code: "PROOFSEAM_NONDETERMINISM",
  },
  {
    name: "float-eq",
    snippet: "let _eq = x == 0.0;",
    kind: "float-equality-or-nan",
    code: "PROOFSEAM_UNSAFE_CODE",
  },
  {
    name: "partial-cmp-unwrap",
    snippet: "let _o = a.partial_cmp(&b).unwrap();",
    kind: "float-equality-or-nan",
    code: "PROOFSEAM_UNSAFE_CODE",
  },
  {
    name: "f64-nan",
    snippet: "let _n = f64::NAN;",
    kind: "float-equality-or-nan",
    code: "PROOFSEAM_UNSAFE_CODE",
  },
  {
    name: "static-mut",
    snippet: "static mut COUNTER: u64 = 0;",
    kind: "global-mutable-state",
    code: "PROOFSEAM_UNSAFE_CODE",
  },
  {
    name: "lazy-static-mutex",
    snippet: "lazy_static! { static ref M: Mutex<u64> = Mutex::new(0); }",
    kind: "global-mutable-state",
    code: "PROOFSEAM_UNSAFE_CODE",
  },
  {
    name: "thread-local-refcell",
    snippet: "thread_local! { static C: RefCell<u64> = RefCell::new(0); }",
    kind: "global-mutable-state",
    code: "PROOFSEAM_UNSAFE_CODE",
  },
];

export const COMMENT_AND_LITERAL_WRAPPERS: ReadonlyArray<{
  readonly name: string;
  readonly wrap: (s: string) => string;
}> = [
  { name: "line-comment", wrap: (s) => `// ${s}\nfn ok() {}` },
  { name: "doc-comment", wrap: (s) => `/// ${s}\nfn ok() {}` },
  { name: "block-comment", wrap: (s) => `/* ${s} */\nfn ok() {}` },
  {
    name: "nested-block-comment",
    wrap: (s) => `/* outer /* inner */ ${s} */\nfn ok() {}`,
  },
  {
    name: "string-literal",
    wrap: (s) => `const S: &str = "${Str.replaceAll('"', '\\"')(s)}";`,
  },
  {
    name: "byte-string",
    wrap: (s) => `const B: &[u8] = b"${Str.replaceAll('"', '\\"')(s)}";`,
  },
  {
    name: "c-string",
    wrap: (s) =>
      `const C: &std::ffi::CStr = c"${Str.replaceAll('"', '\\"')(s)}";`,
  },
  { name: "raw-string", wrap: (s) => `const R: &str = r#"${s}"#;` },
  {
    name: "raw-string-multi-hash",
    wrap: (s) => `const R: &str = r##" "# ${s} "# "##;`,
  },
  { name: "raw-byte-string", wrap: (s) => `const R: &[u8] = br#"${s}"#;` },
  {
    name: "raw-c-string",
    wrap: (s) => `const R: &std::ffi::CStr = cr#"${s}"#;`,
  },
];
