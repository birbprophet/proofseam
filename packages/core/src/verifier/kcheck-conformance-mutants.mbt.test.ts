import { describeRustSuite } from "./kcheck-mutant-harness.fake.ts";

describeRustSuite({
  title: "proofseam-kcheck-core kernel conformance Rust suite",
  behavior:
    "passes every Rust conformance vector and multi-seed kernel invariant test",
  suite: "conformance",
  optLevel: "1",
  tests: [
    "lean_conformance_vectors",
    "seeded_invariants",
    "big_number_costs_are_exact_or_out_of_steps",
    "big_number_steps_follow_the_work_done",
  ],
  seeded: "seeded_invariants",
});
