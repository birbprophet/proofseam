import { describeRustSuite } from "./kcheck-mutant-harness.ts";

describeRustSuite({
  title: "proofseam-kcheck-core kernel rule-law Rust suite",
  behavior: "passes every Rust multi-seed kernel rule-law property test",
  suite: "conformance",
  optLevel: "0",
  tests: [
    "rules::values_use_declared_levels_and_honest_annotations",
    "rules::values_have_their_stated_types",
    "rules::native_arithmetic_matches_machine_integers",
    "rules::eta_and_proof_irrelevance_compare_types",
    "rules::definitions_unfold_and_opaques_do_not",
    "rules::projections_reach_their_field_unless_it_leaks_from_a_proof",
    "rules::refusals_leave_the_checker_usable",
    "rules::quotients_need_their_canonical_types",
    "rules::answers_follow_replaced_local_bindings",
  ],
  seeded: "rules::values_have_their_stated_types",
});
