import { assert, it } from "@effect/vitest";
import { analyzeRustStdSource } from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../exhaustive.fake.ts";
import { kindsOf, TIMEOUT } from "./shared.fake.ts";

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
