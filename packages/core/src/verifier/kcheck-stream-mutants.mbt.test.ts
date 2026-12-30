import { describeRustSuite } from "./kcheck-mutant-harness.fake.ts";

describeRustSuite({
  title: "proofseam-kcheck stream conformance",
  behavior: "rejects forged declarations and malformed records through NbE",
  suite: "cli",
  optLevel: "0",
  tests: [
    "accepts_valid_310_and_320_streams_from_stdin",
    "rejects_forged_false_and_ill_typed_and_level_mismatch",
    "accepts_inner_binder_annotations_and_canonical_axioms",
    "rejects_standard_axioms_with_forged_types",
    "rejects_standard_axioms_over_forged_families",
    "rejects_unvalidated_record_fields",
    "byte_array_literals_equal_their_typed_constructor_form",
  ],
});

describeRustSuite({
  title: "proofseam-kcheck JSON conformance",
  behavior: "agrees with the reference reader on generated records",
  suite: "proofseam-kcheck",
  optLevel: "0",
  tests: [
    "ndjson::tests::rejects_duplicate_decoded_keys_invalid_utf8_and_surrogates",
    "json::model::pooled_nested_objects_and_arrays_never_leak_across_errors_or_reuse",
  ],
});
