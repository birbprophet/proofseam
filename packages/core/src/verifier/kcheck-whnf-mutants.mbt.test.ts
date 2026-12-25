import { describeRustSuite } from "./kcheck-mutant-harness.fake.ts";

describeRustSuite({
  title: "proofseam-kcheck-core WHNF and DefEq Rust boundary suite",
  behavior:
    "passes every Rust whnf_boundary vector and multi-seed differential test",
  suite: "whnf_boundary",
  optLevel: "0",
  tests: ["lean_whnf_boundary_vectors", "whnf_defeq_differential_multi_seed"],
  seeded: "whnf_defeq_differential_multi_seed",
});
