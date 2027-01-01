export const PRECISION_FLAGGED_CASES = [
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

export const PRECISION_CLEAN_CASES = [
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
    source: "fn f() -> std::cmp::Ordering { 1i32.partial_cmp(&2).unwrap() }\n",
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
