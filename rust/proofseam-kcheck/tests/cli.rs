use std::io::Write;
use std::process::{Command, Output, Stdio};

#[path = "cli/axioms_and_v320.rs"]
mod axioms_and_v320;
#[path = "cli/builder.rs"]
mod builder;
#[path = "cli/builder_types.rs"]
mod builder_types;
#[path = "cli/limits_and_bench.rs"]
mod limits_and_bench;
#[path = "cli/pipes_and_families.rs"]
mod pipes_and_families;
#[path = "cli/primitives.rs"]
mod primitives;
#[path = "cli/streams.rs"]
mod streams;

fn run_cli(args: &[&str], stdin_data: &str) -> Result<Output, String> {
    let bin = env!("CARGO_BIN_EXE_proofseam-kcheck");
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("spawn failed: {err}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        match stdin.write_all(stdin_data.as_bytes()) {
            Err(err) if err.kind() != std::io::ErrorKind::BrokenPipe => {
                return Err(format!("stdin write failed: {err}"));
            }
            _ => {}
        }
    }
    child
        .wait_with_output()
        .map_err(|err| format!("wait failed: {err}"))
}

const SCALING: &str = include_str!("../vectors/scaling.ndjson");
const SHIFT_RIGHT: &str = include_str!("../vectors/shift-right.ndjson");
const FAMILIES: &str = concat!(
    include_str!("../vectors/families/part-01.ndjson"),
    include_str!("../vectors/families/part-02.ndjson"),
);
const FLAGS_320: &str = include_str!("../vectors/flags320.ndjson");
const NESTED_320: &str = include_str!("../vectors/nested320.ndjson");
const IMPREDICATIVE_320: &str = include_str!("../vectors/impredicative320.ndjson");
const FORGED_IMPREDICATIVE_320: &str = include_str!("../vectors/forged-impredicative320.ndjson");
const CHOICES_320: &str = include_str!("../vectors/choices320.ndjson");
const FORGED_CHOICES_320: &str = include_str!("../vectors/forged-choices320.ndjson");
const PROP_ETA_320: &str = include_str!("../vectors/prop-eta320.ndjson");
const FORGED_NESTED_320: &str = include_str!("../vectors/forged-nested320.ndjson");
const PARAMETER_ONLY_320: &str = include_str!("../vectors/parameter-only320.ndjson");
const FORGED_NESTED_IMPREDICATIVE_320: &str =
    include_str!("../vectors/forged-nested-impredicative320.ndjson");
const NESTED_ELIM_320: &str = include_str!("../vectors/nested-elim320.ndjson");
const FORGED_NESTED_ELIM_320: &str = include_str!("../vectors/forged-nested-elim320.ndjson");
const FORGED_ERASED_NESTED_320: &str = include_str!("../vectors/forged-erased-nested320.ndjson");
const ANNOTATIONS: &str = concat!(
    include_str!("../vectors/annotations/part-01.ndjson"),
    include_str!("../vectors/annotations/part-02.ndjson"),
);
const FORGED: &str = include_str!("../vectors/forged.ndjson");
const LEVELS: &str = include_str!("../vectors/levels.ndjson");
const LEVEL_TYPES: &str = include_str!("../vectors/level-types.ndjson");
const LEVEL_PROJECTIONS: &str = include_str!("../vectors/level-projections.ndjson");
const LEVEL_RECURSORS: &str = include_str!("../vectors/level-recursors.ndjson");
const FORGED_LEVELS: &str = include_str!("../vectors/forged-levels.ndjson");
const FORGED_LEVEL_NAMES: &str = include_str!("../vectors/forged-level-names.ndjson");
const FORGED_LEVEL_TYPES: &str = include_str!("../vectors/forged-level-types.ndjson");
const FORGED_LEVEL_PROJECTIONS: &str = include_str!("../vectors/forged-level-projections.ndjson");
const BYTES_320: &str = concat!(
    include_str!("../vectors/bytes320/part-01.ndjson"),
    include_str!("../vectors/bytes320/part-02.ndjson"),
    include_str!("../vectors/bytes320/part-03.ndjson"),
    include_str!("../vectors/bytes320/part-04.ndjson"),
    include_str!("../vectors/bytes320/part-05.ndjson"),
    include_str!("../vectors/bytes320/part-06.ndjson"),
    include_str!("../vectors/bytes320/part-07.ndjson"),
    include_str!("../vectors/bytes320/part-08.ndjson"),
    include_str!("../vectors/bytes320/part-09.ndjson"),
    include_str!("../vectors/bytes320/part-10.ndjson"),
    include_str!("../vectors/bytes320/part-11.ndjson"),
);
const FORGED_BYTES_EXTRA_FIELD_320: &str =
    include_str!("../vectors/forged-bytes-extra-field320.ndjson");
const FORGED_BYTES_LATE_320: &str = include_str!("../vectors/forged-bytes-late320.ndjson");
const FORGED_BYTES_COLLAPSED_320: &str =
    include_str!("../vectors/forged-bytes-collapsed320.ndjson");
const STANDARD_AXIOMS: [&str; 7] = [
    "--strict-axioms",
    "--allow-axiom",
    "propext",
    "--allow-axiom",
    "Classical.choice",
    "--allow-axiom",
    "Quot.sound",
];

fn run_standard(extra: &[&str], stream: &str) -> Result<Output, String> {
    let args = [&STANDARD_AXIOMS, extra, &["-"]].concat();
    run_cli(&args, stream)
}

fn reject_standard(extra: &[&str], stream: &str, reason: &str) -> Result<(), String> {
    let output = run_standard(extra, stream)?;
    let message = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{message}");
    assert!(message.contains(reason), "expected {reason}, got {message}");
    Ok(())
}

fn reject(stream: &str, reason: &str) -> Result<(), String> {
    let output = run_cli(&["--strict-axioms", "-"], stream)?;
    let message = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{message}");
    assert!(message.contains(reason), "expected {reason}, got {message}");
    Ok(())
}

fn altered(before: &str, after: &str, reason: &str) -> Result<(), String> {
    assert_eq!(FAMILIES.matches(before).count(), 1);
    let mut stream = String::new();
    let mut changed = false;
    for line in FAMILIES.lines() {
        stream.push_str(&line.replace(before, after));
        stream.push('\n');
        changed |= line.contains(before);
        if changed && (line.starts_with(r#"{"inductive":"#) || line.starts_with(r#"{"thm":"#)) {
            break;
        }
    }
    reject(&stream, reason)
}

#[test]
fn accepts_valid_310_and_320_streams_from_stdin() -> Result<(), String> {
    streams::accepts_valid_310_and_320_streams_from_stdin()
}

#[test]
fn strict_and_allow_axiom_policy_exit_codes() -> Result<(), String> {
    streams::strict_and_allow_axiom_policy_exit_codes()
}

#[test]
fn rejects_duplicate_and_open_expr_and_bad_format() -> Result<(), String> {
    streams::rejects_duplicate_and_open_expr_and_bad_format()
}

#[test]
fn rejects_forged_false_and_ill_typed_and_level_mismatch() -> Result<(), String> {
    streams::rejects_forged_false_and_ill_typed_and_level_mismatch()
}

#[test]
fn accepts_proof_irrelevance_and_beta_app_fixture() -> Result<(), String> {
    streams::accepts_proof_irrelevance_and_beta_app_fixture()
}

#[test]
fn reads_from_file_path() -> Result<(), String> {
    streams::reads_from_file_path()
}

#[cfg(unix)]
#[test]
fn a_refused_pipe_keeps_its_refusal_and_never_waits_for_a_second_writer() -> Result<(), String> {
    pipes_and_families::a_refused_pipe_keeps_its_refusal_and_never_waits_for_a_second_writer()
}

#[test]
fn a_bad_record_is_refused_while_its_pipe_stays_open() -> Result<(), String> {
    pipes_and_families::a_bad_record_is_refused_while_its_pipe_stays_open()
}

#[test]
fn only_a_bounded_number_of_jobs_is_taken() -> Result<(), String> {
    pipes_and_families::only_a_bounded_number_of_jobs_is_taken()
}

#[test]
fn accepts_lean_export_with_mutual_nested_higher_order_iota_eta_and_k() -> Result<(), String> {
    pipes_and_families::accepts_lean_export_with_mutual_nested_higher_order_iota_eta_and_k()
}

#[test]
fn instantiates_shared_terms_by_their_own_universe_parameters() -> Result<(), String> {
    pipes_and_families::instantiates_shared_terms_by_their_own_universe_parameters()
}

#[test]
fn byte_array_literals_equal_their_typed_constructor_form() -> Result<(), String> {
    pipes_and_families::byte_array_literals_equal_their_typed_constructor_form()
}

#[test]
fn rejects_large_elimination_of_or_and_exists() -> Result<(), String> {
    pipes_and_families::rejects_large_elimination_of_or_and_exists()
}

#[test]
fn rejects_forged_motive_rule_index_and_recursive_call() -> Result<(), String> {
    pipes_and_families::rejects_forged_motive_rule_index_and_recursive_call()
}

#[test]
fn rejects_k_transport_when_indices_are_not_definitionally_equal() -> Result<(), String> {
    pipes_and_families::rejects_k_transport_when_indices_are_not_definitionally_equal()
}

#[test]
fn rejects_nested_capture_and_negative_container_arguments() -> Result<(), String> {
    pipes_and_families::rejects_nested_capture_and_negative_container_arguments()
}

#[test]
fn rejects_negative_bad_and_oversized_fields() -> Result<(), String> {
    pipes_and_families::rejects_negative_bad_and_oversized_fields()
}

#[test]
fn rejects_unrelated_axiom_using_a_qualified_name_as_one_component() -> Result<(), String> {
    pipes_and_families::rejects_unrelated_axiom_using_a_qualified_name_as_one_component()
}

#[test]
fn rejects_wrong_constructor_results_and_parameter_index_counts() -> Result<(), String> {
    pipes_and_families::rejects_wrong_constructor_results_and_parameter_index_counts()
}

#[test]
fn rejects_forged_primitive_and_missing_recursor() -> Result<(), String> {
    pipes_and_families::rejects_forged_primitive_and_missing_recursor()
}

#[test]
fn rejects_forged_nat_beq_zero_axiom_false() -> Result<(), String> {
    primitives::rejects_forged_nat_beq_zero_axiom_false()
}

#[test]
fn noncanonical_operations_follow_their_declared_bodies() -> Result<(), String> {
    primitives::noncanonical_operations_follow_their_declared_bodies()
}

#[test]
fn certified_shift_and_power_evaluate_large_literals() -> Result<(), String> {
    primitives::certified_shift_and_power_evaluate_large_literals()
}

#[test]
fn right_shift_by_a_huge_count_requires_certified_division() -> Result<(), String> {
    primitives::right_shift_by_a_huge_count_requires_certified_division()
}

#[test]
fn checks_primitive_constructor_names_and_large_recursive_add() -> Result<(), String> {
    primitives::checks_primitive_constructor_names_and_large_recursive_add()
}

#[test]
fn quotient_constructor_requires_the_primitive_quotient() -> Result<(), String> {
    primitives::quotient_constructor_requires_the_primitive_quotient()
}

#[test]
fn recursors_strip_only_definitionally_equal_annotations() -> Result<(), String> {
    primitives::recursors_strip_only_definitionally_equal_annotations()
}

#[test]
fn constructor_elimination_sort_with_nested_imax() -> Result<(), String> {
    primitives::constructor_elimination_sort_with_nested_imax()
}

#[test]
fn rejects_str_lit_env_toggle_zero_axiom_false() -> Result<(), String> {
    primitives::rejects_str_lit_env_toggle_zero_axiom_false()
}

#[test]
fn accepts_inner_binder_annotations_and_canonical_axioms() -> Result<(), String> {
    axioms_and_v320::accepts_inner_binder_annotations_and_canonical_axioms()
}

#[test]
fn rejects_standard_axioms_with_forged_types() -> Result<(), String> {
    axioms_and_v320::rejects_standard_axioms_with_forged_types()
}

#[test]
fn rejects_standard_axioms_over_forged_families() -> Result<(), String> {
    axioms_and_v320::rejects_standard_axioms_over_forged_families()
}

#[test]
fn rejects_unvalidated_record_fields() -> Result<(), String> {
    axioms_and_v320::rejects_unvalidated_record_fields()
}

#[test]
fn accepts_real_320_fixture_and_rejects_forged_inductive_flags() -> Result<(), String> {
    axioms_and_v320::accepts_real_320_fixture_and_rejects_forged_inductive_flags()
}

#[test]
fn accepts_320_direct_nested_and_rejects_indirect_nested_impredicativity() -> Result<(), String> {
    axioms_and_v320::accepts_320_direct_nested_and_rejects_indirect_nested_impredicativity()
}

#[test]
fn rejects_large_elimination_around_small_eliminating_containers() -> Result<(), String> {
    axioms_and_v320::rejects_large_elimination_around_small_eliminating_containers()
}

#[test]
fn rejects_families_declared_predicative_around_impredicative_ones() -> Result<(), String> {
    axioms_and_v320::rejects_families_declared_predicative_around_impredicative_ones()
}

#[test]
fn accepts_declared_impredicativity_within_its_universe_bounds() -> Result<(), String> {
    axioms_and_v320::accepts_declared_impredicativity_within_its_universe_bounds()
}

#[test]
fn expands_proofs_of_structures_with_eta_before_reducing_them() -> Result<(), String> {
    axioms_and_v320::expands_proofs_of_structures_with_eta_before_reducing_them()
}

#[test]
fn accepts_declared_flag_choices_and_honors_them() -> Result<(), String> {
    axioms_and_v320::accepts_declared_flag_choices_and_honors_them()
}

#[test]
fn resource_limits_fail_closed_with_a_diagnostic() -> Result<(), String> {
    limits_and_bench::resource_limits_fail_closed_with_a_diagnostic()
}

#[test]
fn quadratic_names_and_literals_fail_closed() -> Result<(), String> {
    limits_and_bench::quadratic_names_and_literals_fail_closed()
}

#[test]
fn repeated_records_and_literal_conversion_fail_closed() -> Result<(), String> {
    limits_and_bench::repeated_records_and_literal_conversion_fail_closed()
}

#[test]
fn checks_deep_streams() -> Result<(), String> {
    limits_and_bench::checks_deep_streams()
}

#[test]
#[ignore = "release benchmark with GNU time and an optional KCHECK_BASELINE binary"]
fn benchmark_streams() -> std::io::Result<()> {
    limits_and_bench::benchmark_streams()
}
