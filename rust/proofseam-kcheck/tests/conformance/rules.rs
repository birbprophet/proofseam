#[path = "rules/eta_budget_and_levels.rs"]
mod eta_budget_and_levels;
#[path = "rules/helpers.rs"]
mod helpers;
#[path = "rules/quotient_and_subsingleton.rs"]
mod quotient_and_subsingleton;
#[path = "rules/reduction.rs"]
mod reduction;
#[path = "rules/typing.rs"]
mod typing;

use super::Result;

#[test]
fn values_use_declared_levels_and_honest_annotations() -> Result<()> {
    typing::values_use_declared_levels_and_honest_annotations()
}

#[test]
fn values_have_their_stated_types() -> Result<()> {
    typing::values_have_their_stated_types()
}

#[test]
fn native_arithmetic_matches_machine_integers() -> Result<()> {
    typing::native_arithmetic_matches_machine_integers()
}

#[test]
fn eta_and_proof_irrelevance_compare_types() -> Result<()> {
    reduction::eta_and_proof_irrelevance_compare_types()
}

#[test]
fn definitions_unfold_and_opaques_do_not() -> Result<()> {
    reduction::definitions_unfold_and_opaques_do_not()
}

#[test]
fn projections_reach_their_field_unless_it_leaks_from_a_proof() -> Result<()> {
    reduction::projections_reach_their_field_unless_it_leaks_from_a_proof()
}

#[test]
fn refusals_leave_the_checker_usable() -> Result<()> {
    reduction::refusals_leave_the_checker_usable()
}

#[test]
fn quotients_need_their_canonical_types() -> Result<()> {
    quotient_and_subsingleton::quotients_need_their_canonical_types()
}

#[test]
fn answers_follow_replaced_local_bindings() -> Result<()> {
    quotient_and_subsingleton::answers_follow_replaced_local_bindings()
}

#[test]
fn members_are_equal_exactly_in_types_with_one_value() -> Result<()> {
    quotient_and_subsingleton::members_are_equal_exactly_in_types_with_one_value()
}

#[test]
fn partial_constructors_and_recursors_expand_only_with_eta() -> Result<()> {
    eta_budget_and_levels::partial_constructors_and_recursors_expand_only_with_eta()
}

#[test]
fn cheap_orders_answer_within_a_tight_budget() -> Result<()> {
    eta_budget_and_levels::cheap_orders_answer_within_a_tight_budget()
}

#[test]
fn nested_redexes_substitute_once_and_in_order() -> Result<()> {
    eta_budget_and_levels::nested_redexes_substitute_once_and_in_order()
}

#[test]
fn successors_by_name_alone_keep_their_universes_apart() -> Result<()> {
    eta_budget_and_levels::successors_by_name_alone_keep_their_universes_apart()
}
