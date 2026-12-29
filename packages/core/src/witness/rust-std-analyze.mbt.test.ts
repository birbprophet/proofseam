import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  analyzeRustStdSource,
  collectDiagnostics,
  collectRustStdDiagnostics,
  type RustStdFindingKind,
  tokenizeRustSource,
} from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";

const TIMEOUT = 60_000;

const kindsOf = (source: string) =>
  Arr.map(
    analyzeRustStdSource({ source, filename: "src/lib.rs" }),
    (f) => [f.line, f.kind, f.code] as const
  );

const HAZARD_SNIPPETS: ReadonlyArray<{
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

const COMMENT_AND_LITERAL_WRAPPERS: ReadonlyArray<{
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

it.effect(
  "ignores hazards inside comments and string/raw-string/char literals and fails closed on unclosed constructs",
  () =>
    Effect.gen(function* () {
      const ignored = yield* exhaustive({
        axes: {
          hazard: HAZARD_SNIPPETS,
          wrapper: COMMENT_AND_LITERAL_WRAPPERS,
        },
        prop: ({ hazard, wrapper }) =>
          Effect.sync(() => {
            const source = wrapper.wrap(hazard.snippet);
            const findings = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(
              findings,
              [],
              `${wrapper.name} / ${hazard.name}: ${source}`
            );
          }),
      });
      assert.strictEqual(ignored._tag, "Passed", JSON.stringify(ignored));

      const lineAccuracy = yield* checkTape({
        seed: 0x564_1e4e,
        runs: 60,
        gen: (t) => ({
          pad: t.int(0, 20),
          crlf: t.int(0, 1) === 1,
          idx: t.int(0, HAZARD_SNIPPETS.length - 1),
          withCharNoise: t.int(0, 1) === 1,
        }),
        prop: ({ pad, crlf, idx, withCharNoise }) =>
          Effect.sync(() => {
            const nl = crlf ? "\r\n" : "\n";
            const hazard = HAZARD_SNIPPETS[idx] ?? HAZARD_SNIPPETS[0];
            if (hazard === undefined) return;
            const noise = withCharNoise
              ? `const Q: char = '"'; const E: char = '\\''; const U: char = '🦀'; const B: u8 = b'"'; fn id<'a>(v: &'a u64) -> &'a u64 { v }${nl}`
              : "";
            const prefix = `${Str.repeat(pad)(`const PAD: u64 = 1;${nl}`)}${noise}`;
            const expectedLine = pad + (withCharNoise ? 1 : 0) + 1;
            const source = `${prefix}${hazard.snippet}${nl}`;
            const findings = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            assert.isAbove(findings.length, 0, source);
            assert.strictEqual(findings[0]?.line, expectedLine, source);
            assert.strictEqual(findings[0]?.kind, hazard.kind, source);
            assert.strictEqual(findings[0]?.code, hazard.code, source);
          }),
      });
      assert.strictEqual(
        lineAccuracy._tag,
        "Passed",
        JSON.stringify(lineAccuracy)
      );

      const unclosedCases = [
        { name: "block-comment", text: "/* unclosed comment" },
        { name: "nested-block-comment", text: "/* outer /* inner */ still" },
        { name: "string", text: 'let s = "unclosed;' },
        { name: "raw-string", text: 'let s = r##"unclosed"#;' },
        { name: "byte-char", text: "let b = b'a;" },
        { name: "char-escape", text: "let c = '\\n;" },
      ] as const;
      const unclosed = yield* exhaustive({
        axes: {
          pad: [0, 3, 7] as const,
          item: unclosedCases,
        },
        prop: ({ pad, item }) =>
          Effect.sync(() => {
            const source = `${Str.repeat(pad)("const OK: u64 = 1;\n")}${item.text}`;
            const lex = tokenizeRustSource(source);
            assert.isFalse(lex.closed, item.name);
            assert.strictEqual(lex.unclosedLine, pad + 1, item.name);
            const findings = analyzeRustStdSource({
              source,
              filename: "src/bad.rs",
            });
            assert.strictEqual(findings.length, 1, item.name);
            assert.strictEqual(
              findings[0]?.code,
              "PROOFSEAM_ANALYZER_REFUSAL",
              item.name
            );
            assert.strictEqual(
              findings[0]?.kind,
              "unclosed-rust-token",
              item.name
            );
            assert.strictEqual(findings[0]?.line, pad + 1, item.name);
          }),
      });
      assert.strictEqual(unclosed._tag, "Passed", JSON.stringify(unclosed));
    }),
  TIMEOUT
);

it.effect(
  "detects HashMap and HashSet nondeterminism accurately while permitting BTreeMap, BTreeSet, lookups, and sorted keys",
  () =>
    Effect.gen(function* () {
      const flagged = [
        {
          name: "hashmap-new",
          source:
            "use std::collections::HashMap;\nfn f() { let _m = HashMap::new(); }\n",
          line: 2,
        },
        {
          name: "hashmap-with-capacity",
          source:
            "fn f() {\n  let _m = std::collections::HashMap::with_capacity(16);\n}\n",
          line: 2,
        },
        {
          name: "hashmap-turbofish",
          source:
            "use std::collections::HashMap;\nfn f() { let _m = HashMap::<String, u64>::new(); }\n",
          line: 2,
        },
        {
          name: "hashmap-alias",
          source:
            "use std::collections::HashMap as Dict;\nfn f() { let _m = Dict::new(); }\n",
          line: 2,
        },
        {
          name: "hashset-new",
          source:
            "use std::collections::HashSet;\nfn f() { let _s = HashSet::new(); }\n",
          line: 2,
        },
        {
          name: "with-hasher-random-state",
          source:
            "use std::collections::{HashMap, hash_map::RandomState};\nfn f() { let _m = HashMap::with_hasher(RandomState::new()); }\n",
          line: 2,
        },
        {
          name: "collect-turbofish",
          source:
            "use std::collections::HashMap;\nfn f(v: Vec<(u64, u64)>) { let _m = v.into_iter().collect::<HashMap<_, _>>(); }\n",
          line: 2,
        },
        {
          name: "collect-typed",
          source:
            "use std::collections::HashSet;\nfn f(v: Vec<u64>) { let _s: HashSet<u64> = v.into_iter().collect(); }\n",
          line: 2,
        },
        {
          name: "for-in-param",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u64, u64>) {\n  for (k, v) in m { let _ = (k, v); }\n}\n",
          line: 3,
        },
        {
          name: "unsorted-keys",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u64, u64>) -> Vec<u64> {\n  m.keys().copied().collect()\n}\n",
          line: 3,
        },
        {
          name: "derive-serialize",
          source:
            "use std::collections::HashMap;\n#[derive(Debug, Serialize)]\npub struct State {\n  pub scores: HashMap<u64, u64>,\n}\n",
          line: 4,
        },
        {
          name: "serde-to-string",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u64, u64>) {\n  let _ = serde_json::to_string(m);\n}\n",
          line: 3,
        },
      ] as const;

      const clean = [
        {
          name: "btreemap",
          source:
            "use std::collections::BTreeMap;\nfn f() {\n  let mut m = BTreeMap::new();\n  m.insert(1, 2);\n  for (k, v) in &m { let _ = (k, v); }\n}\n",
        },
        {
          name: "btreeset",
          source:
            "use std::collections::BTreeSet;\nfn f() { let _s = BTreeSet::<u64>::new(); }\n",
        },
        {
          name: "lookup-only",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u64, u64>, k: u64) -> Option<u64> { m.get(&k).copied() }\n",
        },
        {
          name: "sorted-keys",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u64, u64>) -> Vec<u64> {\n  let mut keys: Vec<u64> = m.keys().copied().collect();\n  keys.sort();\n  keys\n}\n",
        },
        {
          name: "collect-into-btreemap",
          source:
            "use std::collections::{BTreeMap, HashMap};\nfn f(m: &HashMap<u64, u64>) -> BTreeMap<u64, u64> {\n  m.iter().map(|(&k, &v)| (k, v)).collect::<BTreeMap<_, _>>()\n}\n",
        },
        {
          name: "custom-deterministic-hasher-lookup",
          source:
            "use std::collections::HashMap;\nfn f(h: FixedHasher) -> Option<u64> {\n  let m: HashMap<u64, u64, FixedHasher> = HashMap::with_hasher(h);\n  m.get(&1).copied()\n}\n",
        },
        {
          name: "user-defined-hashmap-import",
          source:
            "use my_crate::HashMap;\nfn f() { let _m = HashMap::new(); }\n",
        },
      ] as const;

      const flagVerdict = yield* exhaustive({
        axes: { item: flagged },
        prop: ({ item }) =>
          Effect.sync(() => {
            const findings = analyzeRustStdSource({
              source: item.source,
              filename: "src/lib.rs",
            });
            const hits = Arr.map(
              findings,
              (f) => [f.line, f.kind, f.code] as const
            );
            assert.isTrue(
              Arr.some(
                hits,
                ([ln, kind, code]) =>
                  ln === item.line &&
                  kind === "hashmap-nondeterminism" &&
                  code === "PROOFSEAM_NONDETERMINISM"
              ),
              `${item.name}: ${JSON.stringify(hits)}`
            );
            if (item.name === "with-hasher-random-state") {
              assert.isTrue(
                Arr.some(findings, (f) => f.symbol === "HashMap::with_hasher"),
                JSON.stringify(findings)
              );
            }
          }),
      });
      assert.strictEqual(
        flagVerdict._tag,
        "Passed",
        JSON.stringify(flagVerdict)
      );

      const cleanVerdict = yield* exhaustive({
        axes: { item: clean },
        prop: ({ item }) =>
          Effect.sync(() => {
            assert.deepStrictEqual(kindsOf(item.source), [], item.name);
          }),
      });
      assert.strictEqual(
        cleanVerdict._tag,
        "Passed",
        JSON.stringify(cleanVerdict)
      );
    }),
  TIMEOUT
);

it.effect(
  "detects wall-clock and OS RNG nondeterminism while permitting Duration and seeded PRNGs",
  () =>
    Effect.gen(function* () {
      const flagged = [
        {
          name: "system-time-qualified",
          source: "fn f() { let _ = std::time::SystemTime::now(); }\n",
          line: 1,
        },
        {
          name: "system-time-alias",
          source:
            "use std::time::SystemTime as Clk;\nfn f() { let _ = Clk::now(); }\n",
          line: 2,
        },
        {
          name: "instant-imported",
          source:
            "use std::time::Instant;\nfn f() { let _ = Instant::now(); }\n",
          line: 2,
        },
        {
          name: "thread-rng",
          source: "use rand::thread_rng;\nfn f() { let _ = thread_rng(); }\n",
          line: 2,
        },
        {
          name: "rand-random-turbofish",
          source: "fn f() -> u64 { rand::random::<u64>() }\n",
          line: 1,
        },
        {
          name: "rand-rng-09",
          source: "use rand::rng;\nfn f() { let _ = rng(); }\n",
          line: 2,
        },
        {
          name: "rand-wildcard-rng",
          source: "use rand::*;\nfn f() { let _ = rng(); }\n",
          line: 2,
        },
        {
          name: "os-rng-alias",
          source:
            "use rand::rngs::OsRng as SysRng;\nfn f(b: &mut [u8]) { SysRng.fill_bytes(b); }\n",
          line: 2,
        },
        {
          name: "getrandom",
          source: "fn f(b: &mut [u8]) { let _ = getrandom::getrandom(b); }\n",
          line: 1,
        },
        {
          name: "from-entropy",
          source: "fn f() { let _ = StdRng::from_entropy(); }\n",
          line: 1,
        },
        {
          name: "from-os-rng",
          source: "fn f() { let _ = SmallRng::from_os_rng(); }\n",
          line: 1,
        },
      ] as const;

      const clean = [
        {
          name: "duration",
          source:
            "use std::time::Duration;\nfn f() -> Duration { Duration::from_millis(50) }\n",
        },
        {
          name: "seeded-prng-param",
          source:
            "use rand::SeedableRng;\nfn step(rng: &mut ChaCha8Rng) -> u64 { let _s = ChaCha8Rng::seed_from_u64(42); rng.next_u64() }\n",
        },
        {
          name: "local-rng-var-even-with-import",
          source:
            "use rand::rng;\nfn step(rng: &mut ChaCha8Rng) -> u64 { rng.next_u64() }\n",
        },
      ] as const;

      const flagVerdict = yield* exhaustive({
        axes: { item: flagged },
        prop: ({ item }) =>
          Effect.sync(() => {
            const hits = kindsOf(item.source);
            assert.isTrue(
              Arr.some(
                hits,
                ([ln, kind, code]) =>
                  ln === item.line &&
                  kind === "wall-clock-or-os-rng" &&
                  code === "PROOFSEAM_NONDETERMINISM"
              ),
              `${item.name}: ${JSON.stringify(hits)}`
            );
          }),
      });
      assert.strictEqual(
        flagVerdict._tag,
        "Passed",
        JSON.stringify(flagVerdict)
      );

      const cleanVerdict = yield* exhaustive({
        axes: { item: clean },
        prop: ({ item }) =>
          Effect.sync(() => {
            assert.deepStrictEqual(kindsOf(item.source), [], item.name);
          }),
      });
      assert.strictEqual(
        cleanVerdict._tag,
        "Passed",
        JSON.stringify(cleanVerdict)
      );
    }),
  TIMEOUT
);

it.effect(
  "detects float equality, partial_cmp().unwrap(), and NaN/INFINITY hazards while permitting integer equality and total_cmp/to_bits",
  () =>
    Effect.gen(function* () {
      const flagged = [
        {
          name: "literal-eq",
          source: "fn f(x: f64) -> bool {\n  x == 0.0\n}\n",
          line: 2,
        },
        {
          name: "literal-neq",
          source: "fn f(x: f32) -> bool {\n  x != 1.5f32\n}\n",
          line: 2,
        },
        {
          name: "typed-float-vars",
          source: "fn f(a: f64, b: f64) -> bool {\n  a == b\n}\n",
          line: 2,
        },
        {
          name: "inferred-float-vars",
          source:
            "fn f() -> bool {\n  let a = 1.0;\n  let b = a + 2.0;\n  a == b\n}\n",
          line: 4,
        },
        {
          name: "float-cast-eq",
          source: "fn f(a: u64, b: f64) -> bool {\n  (a as f64) == b\n}\n",
          line: 2,
        },
        {
          name: "partial-cmp-unwrap",
          source:
            "fn f(xs: &mut [f64]) {\n  xs.sort_by(|a, b| a.partial_cmp(b).unwrap());\n}\n",
          line: 2,
        },
        {
          name: "partial-cmp-expect",
          source:
            'fn f(a: f64, b: f64) -> Ordering {\n  a.partial_cmp(&b).expect("nan")\n}\n',
          line: 2,
        },
        {
          name: "partial-ord-qualified",
          source:
            "fn f(a: f64, b: f64) -> Ordering {\n  PartialOrd::partial_cmp(&a, &b).unwrap()\n}\n",
          line: 2,
        },
        {
          name: "f64-nan",
          source: "fn f() -> f64 {\n  f64::NAN\n}\n",
          line: 2,
        },
        {
          name: "f32-neg-infinity",
          source: "fn f() -> f32 {\n  f32::NEG_INFINITY\n}\n",
          line: 2,
        },
        {
          name: "div-by-float-zero",
          source: "fn f(x: f64) -> f64 {\n  x / 0.0\n}\n",
          line: 2,
        },
      ] as const;

      const clean = [
        {
          name: "total-cmp",
          source:
            "fn f(a: f64, b: f64) -> bool { a.total_cmp(&b) == Ordering::Equal }\n",
        },
        {
          name: "to-bits",
          source:
            "fn f(a: f64, b: f64) -> bool { a.to_bits() == b.to_bits() }\n",
        },
        {
          name: "is-nan-guard",
          source:
            "fn f(a: f64) -> bool { a.is_nan() == false && a.is_finite() }\n",
        },
        {
          name: "epsilon-bound",
          source: "fn f(a: f64, b: f64) -> bool { (a - b).abs() < 1e-9 }\n",
        },
        {
          name: "int-cast",
          source: "fn f(a: f64) -> bool { (a as i64) == 0 }\n",
        },
        {
          name: "integer-eq-and-range",
          source:
            "fn f(n: usize) -> bool { for i in 0..10 { if i == n { return true; } } false }\n",
        },
        {
          name: "string-zero-point-zero",
          source: 'fn f(s: &str) -> bool { s == "0.0" }\n',
        },
      ] as const;

      const flagVerdict = yield* exhaustive({
        axes: { item: flagged },
        prop: ({ item }) =>
          Effect.sync(() => {
            const hits = kindsOf(item.source);
            assert.isTrue(
              Arr.some(
                hits,
                ([ln, kind, code]) =>
                  ln === item.line &&
                  kind === "float-equality-or-nan" &&
                  code === "PROOFSEAM_UNSAFE_CODE"
              ),
              `${item.name}: ${JSON.stringify(hits)}`
            );
          }),
      });
      assert.strictEqual(
        flagVerdict._tag,
        "Passed",
        JSON.stringify(flagVerdict)
      );

      const cleanVerdict = yield* exhaustive({
        axes: { item: clean },
        prop: ({ item }) =>
          Effect.sync(() => {
            assert.deepStrictEqual(kindsOf(item.source), [], item.name);
          }),
      });
      assert.strictEqual(
        cleanVerdict._tag,
        "Passed",
        JSON.stringify(cleanVerdict)
      );
    }),
  TIMEOUT
);

it.effect(
  "detects cross-module mutable global state while permitting immutable statics and &'static mut lifetimes",
  () =>
    Effect.gen(function* () {
      const flagged = [
        {
          name: "static-mut",
          source: "pub static mut GLOBAL_TICK: u64 = 0;\n",
          line: 1,
        },
        {
          name: "once-lock-mutex",
          source:
            "use std::sync::{Mutex, OnceLock};\nstatic STATE: OnceLock<Mutex<Vec<u8>>> = OnceLock::new();\n",
          line: 2,
        },
        {
          name: "lazy-lock-rwlock",
          source:
            "use std::sync::{LazyLock, RwLock};\nstatic CACHE: LazyLock<RwLock<u64>> = LazyLock::new(|| RwLock::new(0));\n",
          line: 2,
        },
        {
          name: "once-lock-aliased-mutex",
          source:
            "use std::sync::{Mutex as Lock, OnceLock};\nstatic STATE: OnceLock<Lock<u64>> = OnceLock::new();\n",
          line: 2,
        },
        {
          name: "static-atomic",
          source:
            "use std::sync::atomic::AtomicU64;\nstatic SEQ: AtomicU64 = AtomicU64::new(0);\n",
          line: 2,
        },
        {
          name: "lazy-static-mutex",
          source:
            "lazy_static! {\n  static ref STORE: Mutex<Vec<u64>> = Mutex::new(Vec::new());\n}\n",
          line: 2,
        },
        {
          name: "thread-local-refcell",
          source:
            "thread_local! {\n  static SCRATCH: RefCell<Vec<u8>> = RefCell::new(Vec::new());\n}\n",
          line: 2,
        },
        {
          name: "thread-local-cell-const",
          source:
            "thread_local! {\n  static COUNT: Cell<u64> = const { Cell::new(0) };\n}\n",
          line: 2,
        },
      ] as const;

      const clean = [
        {
          name: "immutable-static",
          source: "pub static MAX_BATCH: usize = 64;\n",
        },
        {
          name: "immutable-lazy-lock",
          source:
            'use std::sync::LazyLock;\nstatic CFG: LazyLock<String> = LazyLock::new(|| String::from("ok"));\n',
        },
        {
          name: "static-mut-lifetime",
          source: "fn borrow(x: &'static mut u64) -> &'static mut u64 { x }\n",
        },
        {
          name: "immutable-thread-local",
          source: 'thread_local! { static LABEL: &\'static str = "sim"; }\n',
        },
      ] as const;

      const flagVerdict = yield* exhaustive({
        axes: { item: flagged },
        prop: ({ item }) =>
          Effect.sync(() => {
            const hits = kindsOf(item.source);
            assert.strictEqual(
              hits.length,
              1,
              `${item.name}: ${JSON.stringify(hits)}`
            );
            assert.deepStrictEqual(
              hits[0],
              [item.line, "global-mutable-state", "PROOFSEAM_UNSAFE_CODE"],
              item.name
            );
          }),
      });
      assert.strictEqual(
        flagVerdict._tag,
        "Passed",
        JSON.stringify(flagVerdict)
      );

      const cleanVerdict = yield* exhaustive({
        axes: { item: clean },
        prop: ({ item }) =>
          Effect.sync(() => {
            assert.deepStrictEqual(kindsOf(item.source), [], item.name);
          }),
      });
      assert.strictEqual(
        cleanVerdict._tag,
        "Passed",
        JSON.stringify(cleanVerdict)
      );
    }),
  TIMEOUT
);

it.effect(
  "produces deterministic canonical findings and gates collectDiagnostics on lang rust or auto",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x564_cafe,
        runs: 40,
        gen: (t) => {
          const count = t.int(1, 5);
          return Arr.makeBy(count, () => t.int(0, HAZARD_SNIPPETS.length - 1));
        },
        prop: (indices) =>
          Effect.sync(() => {
            const lines = Arr.map(
              indices,
              (idx) =>
                (HAZARD_SNIPPETS[idx] ?? HAZARD_SNIPPETS[0])?.snippet ?? ""
            );
            const source = `${Arr.join(lines, "\n")}\n`;
            const first = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            const second = analyzeRustStdSource({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(first, second);
            const sortedLines = Arr.sort(
              Arr.map(first, (f) => f.line),
              Order.Number
            );
            assert.deepStrictEqual(
              Arr.map(first, (f) => f.line),
              sortedLines
            );
            const asDefault = collectDiagnostics({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(asDefault, []);
            const asRust = collectDiagnostics({
              source,
              filename: "src/lib.rs",
              lang: "rust",
            });
            const asAuto = collectDiagnostics({
              source,
              filename: "src/lib.rs",
              lang: "auto",
            });
            const direct = collectRustStdDiagnostics({
              source,
              filename: "src/lib.rs",
            });
            assert.deepStrictEqual(asRust, direct);
            assert.deepStrictEqual(asAuto, direct);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "isolates lexical scopes, handles raw identifiers, checks sort ordering, and closes R1 precision gaps",
  () =>
    Effect.gen(function* () {
      const fnHash =
        "fn f() {\n  use std::collections::HashMap as M;\n  let _ = M::<u8, u8>::new();\n}\n";
      const fnBTree =
        "fn g() {\n  use std::collections::BTreeMap as M;\n  let _ = M::<u8, u8>::new();\n}\n";
      const aliasOrderVerdict = yield* exhaustive({
        axes: {
          order: [
            { name: "f-then-g", source: `${fnHash}${fnBTree}`, line: 3 },
            { name: "g-then-f", source: `${fnBTree}${fnHash}`, line: 7 },
          ] as const,
        },
        prop: ({ order }) =>
          Effect.sync(() => {
            const hits = kindsOf(order.source);
            assert.deepStrictEqual(
              hits,
              [
                [
                  order.line,
                  "hashmap-nondeterminism",
                  "PROOFSEAM_NONDETERMINISM",
                ],
              ],
              order.name
            );
          }),
      });
      assert.strictEqual(
        aliasOrderVerdict._tag,
        "Passed",
        JSON.stringify(aliasOrderVerdict)
      );

      const flaggedCases = [
        {
          name: "observe-before-sort-println",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  println!("{:?}", v);\n  v.sort();\n}\n',
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "observe-before-sort-borrow",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  let _r = &v;\n  v.sort();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "conditional-sort",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>, flag: bool) {\n  let mut v: Vec<_> = m.keys().collect();\n  if flag { v.sort(); }\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "sort-by-observes-self",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  v.sort_by(|a, _b| v.len().cmp(a));\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "raw-ident-r-use-instant",
          source: "fn f() {\n  let r#use = std::time::Instant::now();\n}\n",
          line: 2,
          kind: "wall-clock-or-os-rng" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "raw-ident-r-use-hashmap",
          source:
            "use std::collections::HashMap;\nfn f() {\n  let r#use = HashMap::new();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "pub-crate-use-alias",
          source:
            "pub(crate) use std::collections::HashMap as M;\nfn f() {\n  let _ = M::<u8, u8>::new();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "hashmap-default-trait",
          source:
            "use std::collections::HashMap;\nfn f() {\n  let _m: HashMap<u8, u8> = Default::default();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "hashset-default-trait",
          source:
            "use std::collections::HashSet;\nfn f() {\n  let _s: HashSet<u8> = std::default::Default::default();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "hashmap-default-method",
          source:
            "use std::collections::HashMap;\nfn f() {\n  let _m: HashMap<u8, u8> = HashMap::default();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "hashset-default-method",
          source:
            "use std::collections::HashSet;\nfn f() {\n  let _s: HashSet<u8> = HashSet::default();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "hashmap-into-keys",
          source:
            "use std::collections::HashMap;\nfn f(m: HashMap<u8, u8>) -> Vec<u8> {\n  m.into_keys().collect()\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "hashmap-into-values",
          source:
            "use std::collections::HashMap;\nfn f(m: HashMap<u8, u8>) -> Vec<u8> {\n  m.into_values().collect()\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "f64-partial-cmp-unwrap",
          source:
            "fn f(a: f64, b: f64) -> std::cmp::Ordering {\n  f64::partial_cmp(&a, &b).unwrap()\n}\n",
          line: 2,
          kind: "float-equality-or-nan" as const,
          code: "PROOFSEAM_UNSAFE_CODE" as const,
        },
        {
          name: "f32-partial-cmp-unwrap",
          source:
            "fn f(a: f32, b: f32) -> std::cmp::Ordering {\n  f32::partial_cmp(&a, &b).unwrap()\n}\n",
          line: 2,
          kind: "float-equality-or-nan" as const,
          code: "PROOFSEAM_UNSAFE_CODE" as const,
        },
        {
          name: "partial-ord-float-unwrap",
          source:
            "fn f(x: f64, y: f64) -> std::cmp::Ordering {\n  PartialOrd::partial_cmp(&x, &y).unwrap()\n}\n",
          line: 2,
          kind: "float-equality-or-nan" as const,
          code: "PROOFSEAM_UNSAFE_CODE" as const,
        },
        {
          name: "std-rng-try-from-os-rng",
          source: "fn f() {\n  let _ = StdRng::try_from_os_rng();\n}\n",
          line: 2,
          kind: "wall-clock-or-os-rng" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "small-rng-try-from-os-rng",
          source: "fn f() {\n  let _ = SmallRng::try_from_os_rng();\n}\n",
          line: 2,
          kind: "wall-clock-or-os-rng" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "seedable-rng-try-from-os-rng",
          source: "fn f() {\n  let _ = SeedableRng::try_from_os_rng();\n}\n",
          line: 2,
          kind: "wall-clock-or-os-rng" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "type-alias-oncelock-mutex",
          source:
            "type Lock = std::sync::Mutex<u32>;\nstatic S: std::sync::OnceLock<Lock> = std::sync::OnceLock::new();\n",
          line: 2,
          kind: "global-mutable-state" as const,
          code: "PROOFSEAM_UNSAFE_CODE" as const,
        },
        {
          name: "nested-type-alias-oncelock-mutex",
          source:
            "type Inner = std::sync::Mutex<u32>;\ntype Outer = std::sync::OnceLock<Inner>;\nstatic S: Outer = std::sync::OnceLock::new();\n",
          line: 3,
          kind: "global-mutable-state" as const,
          code: "PROOFSEAM_UNSAFE_CODE" as const,
        },
        {
          name: "fn-body-import-does-not-override-param-type",
          source:
            "use std::collections::HashMap as M;\nfn f(m: M<u8, u8>) {\n  use std::collections::BTreeMap as M;\n  let _ = m.keys();\n}\n",
          line: 4,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "observe-before-sort-implicit-format-capture",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  println!("{v:?}");\n  v.sort();\n}\n',
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "observe-before-sort-raw-format-capture",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  eprintln!(r#"{v:#?}"#);\n  v.sort();\n}\n',
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "observe-before-sort-format-width-capture",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>, x: u8) {\n  let mut v: Vec<_> = m.keys().collect();\n  let _ = format!("{x:v$}");\n  v.sort();\n}\n',
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "observe-before-sort-custom-macro-format-capture",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  log_it!("{v}");\n  v.sort();\n}\n',
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "sort-after-take-does-not-repair-order-selection",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().take(1).collect();\n  v.sort();\n  println!("{v:?}");\n}\n',
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "sort-after-skip-does-not-repair-order-selection",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().skip(1).collect();\n  v.sort();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "sort-after-enumerate-does-not-repair-order",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().enumerate().collect();\n  v.sort();\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "btree-collect-after-take-is-order-dependent",
          source:
            "use std::collections::{BTreeSet, HashMap};\nfn f(m: &HashMap<u8, u8>) -> BTreeSet<&u8> {\n  m.keys().take(1).collect::<BTreeSet<_>>()\n}\n",
          line: 3,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "struct-field-hashmap-iteration",
          source:
            "struct S {\n  m: std::collections::HashMap<u8, u8>,\n}\nfn f(s: S) {\n  for _ in &s.m {}\n}\n",
          line: 5,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "shadow-hashmap-after-use",
          source:
            "fn f(m: std::collections::HashMap<u8, u8>) {\n  let _ = m.keys();\n  let m: std::collections::BTreeMap<u8, u8> = Default::default();\n}\n",
          line: 2,
          kind: "hashmap-nondeterminism" as const,
          code: "PROOFSEAM_NONDETERMINISM" as const,
        },
        {
          name: "shadow-float-after-eq",
          source:
            "fn f(x: f64, y: f64) {\n  let _ = x == y;\n  let x: u32 = 0;\n  let y: u32 = 0;\n}\n",
          line: 2,
          kind: "float-equality-or-nan" as const,
          code: "PROOFSEAM_UNSAFE_CODE" as const,
        },
        {
          name: "shadow-float-used-in-own-initializer",
          source: "fn f(x: f64) {\n  let x: u32 = (x == 0.0) as u32;\n}\n",
          line: 2,
          kind: "float-equality-or-nan" as const,
          code: "PROOFSEAM_UNSAFE_CODE" as const,
        },
      ] as const;

      const flagVerdict = yield* exhaustive({
        axes: { item: flaggedCases },
        prop: ({ item }) =>
          Effect.sync(() => {
            const hits = kindsOf(item.source);
            assert.isTrue(
              Arr.some(
                hits,
                ([ln, kind, code]) =>
                  ln === item.line && kind === item.kind && code === item.code
              ),
              `${item.name}: ${JSON.stringify(hits)}`
            );
          }),
      });
      assert.strictEqual(
        flagVerdict._tag,
        "Passed",
        JSON.stringify(flagVerdict)
      );

      const cleanCases = [
        {
          name: "sort-before-println",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  v.sort();\n  println!("{:?}", v);\n}\n',
        },
        {
          name: "sort-by-before-println",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  v.sort_by(|a, b| a.cmp(b));\n  println!("{:?}", v);\n}\n',
        },
        {
          name: "sort-unstable-before-println",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  v.sort_unstable();\n  println!("{:?}", v);\n}\n',
        },
        {
          name: "into-keys-sorted",
          source:
            "use std::collections::HashMap;\nfn f(m: HashMap<u8, u8>) -> Vec<u8> {\n  let mut v: Vec<u8> = m.into_keys().collect();\n  v.sort();\n  v\n}\n",
        },
        {
          name: "btreemap-default-trait",
          source:
            "use std::collections::BTreeMap;\nfn f() { let _m: BTreeMap<u8, u8> = Default::default(); }\n",
        },
        {
          name: "option-hashmap-default-none",
          source:
            "use std::collections::HashMap;\nfn f() { let _m: Option<HashMap<u8, u8>> = Default::default(); }\n",
        },
        {
          name: "scoped-float-param-does-not-poison-int",
          source:
            "fn f(x: f64) { let _ = x; }\nfn g(x: u32, y: u32) -> bool { x == y }\n",
        },
        {
          name: "scoped-hashmap-param-does-not-poison-btreemap",
          source:
            "use std::collections::{BTreeMap, HashMap};\nfn f(m: &HashMap<u8, u8>) -> Option<u8> { m.get(&1).copied() }\nfn g(m: &BTreeMap<u8, u8>) { for (k, v) in m { let _ = (k, v); } }\n",
        },
        {
          name: "shadowed-float-param-with-int",
          source: "fn f(x: f64) { let x: u32 = 1; let _ = x == 2; }\n",
        },
        {
          name: "int-literal-partial-cmp-unwrap",
          source:
            "fn f() -> std::cmp::Ordering { 1i32.partial_cmp(&2).unwrap() }\n",
        },
        {
          name: "int-param-partial-cmp-unwrap",
          source:
            "fn f(a: u32, b: u32) -> std::cmp::Ordering { a.partial_cmp(&b).unwrap() }\n",
        },
        {
          name: "partial-ord-int-literal-unwrap",
          source:
            "fn f() -> std::cmp::Ordering { PartialOrd::partial_cmp(&1i32, &2i32).unwrap() }\n",
        },
        {
          name: "system-time-unix-epoch",
          source:
            "use std::time::{Duration, SystemTime};\nfn f() -> SystemTime { SystemTime::UNIX_EPOCH + Duration::from_secs(5) }\n",
        },
        {
          name: "cyclic-type-alias-terminates",
          source: "type A = B;\ntype B = A;\nstatic S: A = 0;\n",
        },
        {
          name: "scoped-type-alias-isolated",
          source:
            "fn f() { type Lock = std::sync::Mutex<u32>; }\nfn g() { type Lock = u32; static S: Lock = 0; }\n",
        },
        {
          name: "fn-body-hashmap-import-does-not-override-btreemap-param",
          source:
            "use std::collections::BTreeMap as M;\nfn f(m: M<u8, u8>) {\n  use std::collections::HashMap as M;\n  let _ = m.keys();\n}\n",
        },
        {
          name: "escaped-braces-in-format-before-sort",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  println!("{{v:?}}");\n  v.sort();\n}\n',
        },
        {
          name: "plain-string-with-braces-before-sort",
          source:
            'use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) {\n  let mut v: Vec<_> = m.keys().collect();\n  let _label = "{v:?}";\n  v.sort();\n}\n',
        },
        {
          name: "safe-adapters-before-sort",
          source:
            "use std::collections::HashMap;\nfn f(m: &HashMap<u8, u8>) -> Vec<u8> {\n  let mut v: Vec<u8> = m.keys().copied().filter(|k| *k > 0).map(|k| k + 1).inspect(|_| {}).collect();\n  v.sort();\n  v\n}\n",
        },
        {
          name: "shadowed-float-params-before-eq",
          source:
            "fn f(x: f64, y: f64) {\n  let x: u32 = 0;\n  let y: u32 = 0;\n  let _ = x == y;\n}\n",
        },
        {
          name: "mut-float-param-does-not-leak-to-sibling-fn",
          source:
            "fn f(mut x: f64) {}\nfn g() {\n  let x = 1u32;\n  let _ = x == 2;\n}\n",
        },
        {
          name: "mut-float-param-does-not-leak-unsuffixed-sibling",
          source:
            "fn f(mut x: f64) {}\nfn g() {\n  let x = 1;\n  let _ = x == 2;\n}\n",
        },
        {
          name: "inferred-suffixed-int-partial-cmp-unwrap",
          source:
            "fn f() {\n  let x = 1i32;\n  let _ = x.partial_cmp(&2).unwrap();\n}\n",
        },
        {
          name: "inferred-negative-isize-partial-cmp-unwrap",
          source:
            "fn f() {\n  let x = -5isize;\n  let _ = PartialOrd::partial_cmp(&x, &2).unwrap();\n}\n",
        },
      ] as const;

      const cleanVerdict = yield* exhaustive({
        axes: { item: cleanCases },
        prop: ({ item }) =>
          Effect.sync(() => {
            assert.deepStrictEqual(kindsOf(item.source), [], item.name);
          }),
      });
      assert.strictEqual(
        cleanVerdict._tag,
        "Passed",
        JSON.stringify(cleanVerdict)
      );

      const lex = tokenizeRustSource("let r#use = use;");
      assert.isTrue(lex.closed);
      assert.strictEqual(lex.tokens[1]?.text, "use");
      assert.strictEqual(lex.tokens[1]?.isRaw, true);
      assert.strictEqual(lex.tokens[3]?.text, "use");
      assert.strictEqual(lex.tokens[3]?.isRaw, undefined);
    }),
  TIMEOUT
);
