import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../exhaustive.fake.ts";
import { kindsOf, TIMEOUT } from "./shared.fake.ts";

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
