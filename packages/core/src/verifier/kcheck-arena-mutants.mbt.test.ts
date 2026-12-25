import { describeRustSuite } from "./kcheck-mutant-harness.fake.ts";

describeRustSuite({
  title: "proofseam-kcheck-core arena, DAG, and Nat Rust boundary suite",
  behavior:
    "passes every Rust arena_boundary vector and multi-seed differential test",
  suite: "arena_boundary",
  optLevel: "0",
  tests: [
    "lean_arena_boundary_vectors",
    "multi_seed_differential_dag_and_ndjson_reader",
    "multi_seed_differential_canonical_nat_limbs",
    "multi_seed_differential_arena_limits_and_rollback",
  ],
  seeded: "multi_seed_differential_canonical_nat_limbs",
});
