import { describeRustSuite } from "./kcheck-mutant-harness.fake.ts";

describeRustSuite({
  title: "proofseam-kcheck-core cache, session, and rollback Rust suite",
  behavior:
    "passes every Rust session_boundary multi-seed cache and rollback test",
  suite: "session_boundary",
  optLevel: "0",
  tests: [
    "multi_seed_declaration_stream_differential",
    "multi_seed_step_and_depth_exhaustion_rollback",
    "multi_seed_persistent_checker_cache_and_spec_isolation",
  ],
  seeded: "multi_seed_persistent_checker_cache_and_spec_isolation",
});
