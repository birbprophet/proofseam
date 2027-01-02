extern crate std;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::table::Kept;
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::{Scope, Val};
use super::{apply_all, build, general, open_scope, push, reads_variable, term_of};
use crate::expr::ExportNode;
use crate::level::Level;
use crate::limits::Limits;

const STACK_TEST_BYTES: usize = 2 * 1024 * 1024;
const STACK_TEST_LIMITS: Limits = Limits {
    max_steps: 4_000_000,
    max_depth: 10_000,
    max_nodes: 1 << 21,
};

fn build_right_nested(depth: usize, open: bool, arity: usize) -> Made<(Tables, TermId, TermId)> {
    let mut tables = Tables::new(STACK_TEST_LIMITS, STACK_TEST_LIMITS.max_nodes);
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f_name = tables.intern_name("f").ok_or("f")?;
    let a_name = tables.intern_name("a").ok_or("a")?;
    let f = push(&mut tables, ExportNode::Const(f_name, empty))?;
    let a = push(&mut tables, ExportNode::Const(a_name, empty))?;
    let leaf = if open {
        push(&mut tables, ExportNode::BVar(0))?
    } else {
        a
    };
    let mut head = f;
    for _ in 1..arity {
        head = push(&mut tables, ExportNode::App(head, leaf))?;
    }
    let mut cur = leaf;
    for _ in 0..depth {
        cur = push(&mut tables, ExportNode::App(head, cur))?;
    }
    let root = term_of(&tables, cur)?;
    let arg = term_of(&tables, a)?;
    Ok((tables, root, arg))
}

fn run_on_2mib<T: Send + 'static>(work: impl FnOnce() -> Made<T> + Send + 'static) -> Made<T> {
    let handle = std::thread::Builder::new()
        .stack_size(STACK_TEST_BYTES)
        .spawn(work)
        .map_err(|e| format!("spawn: {e}"))?;
    handle.join().map_err(|_| String::from("thread panic"))?
}

fn eval_nested(depth: usize, open: bool, arity: usize, switches: Switches) -> Made<Val> {
    run_on_2mib(move || {
        let (tables, root, a) = build_right_nested(depth, open, arity)?;
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, STACK_TEST_LIMITS, switches, true, None);
        let scope = if open {
            let val = core
                .eval(a, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            core.heap
                .bind(&Scope::empty(), val)
                .map_err(|e| format!("{e:?}"))?
        } else {
            Scope::empty()
        };
        let value = core.eval(root, &scope).map_err(|e| format!("{e:?}"))?;
        assert_eq!((core.depth, core.args.len()), (0, 0));
        Ok(value)
    })
}

#[test]
fn right_nested_apps_fit_within_2mib_stack() -> Made<()> {
    for (depth, open, arity) in [
        (4_500, false, 1),
        (4_500, false, 2),
        (9_000, true, 1),
        (9_000, true, 2),
        (8_000, true, 3),
    ] {
        let all = eval_nested(depth, open, arity, Switches::ALL)?;
        let none = eval_nested(depth, open, arity, Switches::NONE)?;
        assert_eq!(all, none, "depth={depth} open={open} arity={arity}");
    }
    Ok(())
}

fn build_open(width: usize) -> Made<(Tables, TermId, TermId, TermId)> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f_name = tables.intern_name("f").ok_or("f")?;
    let a_name = tables.intern_name("a").ok_or("a")?;
    let f = push(&mut tables, ExportNode::Const(f_name, empty))?;
    let a = push(&mut tables, ExportNode::Const(a_name, empty))?;
    let v = push(&mut tables, ExportNode::BVar(0))?;
    let args: Vec<_> = (0..width).map(|at| if at == 0 { v } else { a }).collect();
    let spine = apply_all(&mut tables, f, &args)?;
    let spine_id = term_of(&tables, spine)?;
    let f_id = term_of(&tables, f)?;
    let a_id = term_of(&tables, a)?;
    Ok((tables, spine_id, f_id, a_id))
}

#[test]
fn eight_arguments_stay_off_the_heap_and_keep_their_step_counts() -> Made<()> {
    let library = Library::new(Vec::new());
    let (tables, spine, f, a) = build_open(8)?;
    for (switches, expected_steps) in [(Switches::ALL, 3_u64), (Switches::NONE, 10_u64)] {
        let mut core = Core::new(&tables, &library, LIMITS, switches, true, None);
        assert_eq!(core.args.capacity(), 0);
        let a_val = core
            .eval(a, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope = core
            .heap
            .bind(&Scope::empty(), a_val)
            .map_err(|e| format!("{e:?}"))?;
        core.steps = 0;
        let actual = core.eval(spine, &scope).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.args.capacity(), 0, "switches={switches:?}");
        assert_eq!(core.args.len(), 0);
        assert_eq!(core.depth, 0);
        assert_eq!(core.steps, expected_steps, "switches={switches:?}");
        let mut ref_core = Core::new(&tables, &library, LIMITS, switches, true, None);
        let ref_a = ref_core
            .eval(a, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let ref_scope = ref_core
            .heap
            .bind(&Scope::empty(), ref_a)
            .map_err(|e| format!("{e:?}"))?;
        ref_core.steps = 0;
        let ref_val = general(&mut ref_core, spine, &ref_scope).map_err(|e| format!("{e:?}"))?;
        assert_eq!((actual, core.steps), (ref_val, ref_core.steps));
        let f_val = core
            .eval(f, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let expected = core
            .heap
            .apply(f_val, &[a_val; 8])
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(actual, expected, "switches={switches:?}");
    }
    Ok(())
}

#[test]
fn every_width_costs_the_steps_of_the_general_path() -> Made<()> {
    let library = Library::new(Vec::new());
    for width in 1..=40 {
        let (tables, spine, f, a) = build_open(width)?;
        for switches in [Switches::ALL, Switches::NONE] {
            let mut seen = Vec::new();
            for stacked in [true, false] {
                let mut core = Core::new(&tables, &library, LIMITS, switches, true, None);
                let run = |core: &mut Core<'_>| -> Res<(Val, u64, Val)> {
                    let a_val = core.eval(a, &Scope::empty())?;
                    let f_val = core.eval(f, &Scope::empty())?;
                    let scope = core.heap.bind(&Scope::empty(), a_val)?;
                    core.steps = 0;
                    let found = if stacked {
                        core.eval(spine, &scope)?
                    } else {
                        general(core, spine, &scope)?
                    };
                    let steps = core.steps;
                    let expected = core.heap.apply(f_val, &alloc::vec![a_val; width])?;
                    Ok((found, steps, expected))
                };
                let (found, steps, expected) = run(&mut core).map_err(|e| format!("{e:?}"))?;
                assert_eq!(found, expected, "{width} {switches:?}");
                assert_eq!((core.args.len(), core.depth), (0, 0));
                seen.push(steps);
            }
            assert_eq!(seen.first(), seen.last(), "{width} {switches:?}");
        }
    }
    Ok(())
}

#[test]
fn a_closed_prefix_gives_the_value_of_the_whole_spine() -> Made<()> {
    let library = Library::new(Vec::new());
    for width in [2, 3, 4, 7, 8, 9, 15, 16, 17, 24, 25, 26, 40] {
        for prefix in 1..width {
            let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
            let empty = tables.intern_levels(&[]).ok_or("empty")?;
            let f_name = tables.intern_name("f").ok_or("f")?;
            let a_name = tables.intern_name("a").ok_or("a")?;
            let f = push(&mut tables, ExportNode::Const(f_name, empty))?;
            let a = push(&mut tables, ExportNode::Const(a_name, empty))?;
            let v = push(&mut tables, ExportNode::BVar(0))?;
            let args: Vec<_> = (0..width)
                .map(|at| if at < prefix { a } else { v })
                .collect();
            let spine = apply_all(&mut tables, f, &args)?;
            let [spine, f, a] = [spine, f, a].map(|at| term_of(&tables, at));
            let (spine, f, a) = (spine?, f?, a?);
            for first_stage in [true, false] {
                let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
                if first_stage {
                    core.renew(0..tables.export_len(), Kept::Every);
                }
                assert_eq!(core.hurried(), first_stage);
                let run = |core: &mut Core<'_>| -> Res<(Val, Val)> {
                    let (f, a) = (
                        core.eval(f, &Scope::empty())?,
                        core.eval(a, &Scope::empty())?,
                    );
                    let local = core.heap.fresh(core.heap.level(a), a)?;
                    let scope = core.heap.bind(&Scope::empty(), local)?;
                    let found = core.eval(spine, &scope)?;
                    let args: Vec<Val> = (0..width)
                        .rev()
                        .map(|at| if at < prefix { a } else { local })
                        .collect();
                    Ok((found, core.heap.apply(f, &args)?))
                };
                let (found, wanted) = run(&mut core).map_err(|e| format!("{e:?}"))?;
                assert_eq!(found, wanted, "{prefix} of {width} {first_stage}");
                assert_eq!((core.args.len(), core.depth), (0, 0));
            }
        }
    }
    Ok(())
}

#[test]
fn deep_closed_spine_stays_iterative_on_2mib_stack_in_first_stage() -> Made<()> {
    run_on_2mib(|| {
        let library = Library::new(Vec::new());
        let width = 2_048_usize;
        for prefix in [2_000_usize, width] {
            let mut tables = Tables::new(STACK_TEST_LIMITS, STACK_TEST_LIMITS.max_nodes);
            let empty = tables.intern_levels(&[]).ok_or("empty")?;
            let f_name = tables.intern_name("f").ok_or("f")?;
            let a_name = tables.intern_name("a").ok_or("a")?;
            let f = push(&mut tables, ExportNode::Const(f_name, empty))?;
            let a = push(&mut tables, ExportNode::Const(a_name, empty))?;
            let v = push(&mut tables, ExportNode::BVar(0))?;
            let args: Vec<_> = (0..width)
                .map(|at| if at < prefix { a } else { v })
                .collect();
            let spine = apply_all(&mut tables, f, &args)?;
            let [spine, f, a] = [spine, f, a].map(|at| term_of(&tables, at));
            let (spine, f, a) = (spine?, f?, a?);
            let shallow = Limits {
                max_depth: 8,
                ..STACK_TEST_LIMITS
            };
            let mut core = Core::new(&tables, &library, shallow, Switches::ALL, true, None);
            core.renew(0..tables.export_len(), Kept::Every);
            assert!(core.hurried());
            let run = |core: &mut Core<'_>| -> Res<(Val, Val)> {
                let (f, a) = (
                    core.eval(f, &Scope::empty())?,
                    core.eval(a, &Scope::empty())?,
                );
                let local = core.heap.fresh(core.heap.level(a), a)?;
                let scope = core.heap.bind(&Scope::empty(), local)?;
                let found = core.eval(spine, &scope)?;
                let args: Vec<Val> = (0..width)
                    .rev()
                    .map(|at| if at < prefix { a } else { local })
                    .collect();
                Ok((found, core.heap.apply(f, &args)?))
            };
            let (found, wanted) = run(&mut core).map_err(|e| format!("{e:?}"))?;
            assert_eq!(found, wanted, "{prefix} of {width}");
            assert_eq!((core.args.len(), core.depth), (0, 0));
        }
        Ok(())
    })
}

#[test]
fn reused_args_seven_to_eight_preserves_prior_elements() -> Made<()> {
    let library = Library::new(Vec::new());
    let (tables, spine, f, a) = build_open(8)?;
    let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let a_val = core
        .eval(a, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let f_val = core
        .eval(f, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = core
        .heap
        .bind(&Scope::empty(), a_val)
        .map_err(|e| format!("{e:?}"))?;
    let prior: Vec<Val> = (0..7).map(|i| Val(100_u32.wrapping_add(i))).collect();
    core.args.reserve_exact(7);
    core.args.extend_from_slice(&prior);
    assert_eq!((core.args.len(), core.args.capacity()), (7, 7));
    let actual = core.eval(spine, &scope).map_err(|e| format!("{e:?}"))?;
    assert_eq!(core.args, prior);
    assert_eq!(core.depth, 0);
    let expected = core
        .heap
        .apply(f_val, &[a_val; 8])
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(actual, expected);
    Ok(())
}

#[test]
fn fallible_arg_reservation_fails_closed_without_mutating_args() -> Made<()> {
    let library = Library::new(Vec::new());
    let (tables, spine, _f, a) = build_open(30)?;
    let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let a_val = core
        .eval(a, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = core
        .heap
        .bind(&Scope::empty(), a_val)
        .map_err(|e| format!("{e:?}"))?;
    super::super::arg_reserve_probe::set_fail_next(true);
    assert_eq!(core.eval(spine, &scope), Err(Code::from(Fail::Nodes)));
    assert_eq!(
        (core.args.len(), core.args.capacity(), core.depth),
        (0, 0, 0)
    );

    let prior: Vec<Val> = (0..7).map(|i| Val(200_u32.wrapping_add(i))).collect();
    core.args.reserve_exact(7);
    core.args.extend_from_slice(&prior);
    super::super::arg_reserve_probe::set_fail_next(true);
    assert_eq!(core.eval(spine, &scope), Err(Code::from(Fail::Nodes)));
    assert_eq!(core.args, prior);
    assert_eq!(core.depth, 0);
    Ok(())
}

#[test]
fn fallible_applied_and_list_at_fail_closed_without_mutating_state() -> Made<()> {
    let mut library = Library::new(Vec::new());
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let u_name = tables.intern_name("u").ok_or("u")?;
    let param_u = tables.push_level(Level::Param(u_name)).ok_or("param_u")?;
    let params = library
        .note_params(&[u_name])
        .map_err(|e| format!("{e:?}"))?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let param_list = tables.intern_levels(&[param_u]).ok_or("param_list")?;
    let arg_list = tables.intern_levels(&[zero]).ok_or("arg_list")?;
    let f_name = tables.intern_name("f").ok_or("f")?;
    let a_name = tables.intern_name("a").ok_or("a")?;
    let f = push(&mut tables, ExportNode::Const(f_name, empty))?;
    let a = push(&mut tables, ExportNode::Const(a_name, empty))?;
    let f_id = term_of(&tables, f)?;
    let a_id = term_of(&tables, a)?;
    let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let f_val = core
        .eval(f_id, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let a_val = core
        .eval(a_id, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;

    super::super::arg_reserve_probe::set_fail_next(true);
    assert_eq!(core.applied(f_val, a_val), Err(Code::from(Fail::Nodes)));
    assert_eq!((core.args.len(), core.args.capacity()), (0, 0));
    assert!(core.applied(f_val, a_val).is_ok());
    assert_eq!(core.args.len(), 0);

    let root = core
        .heap
        .root(params, arg_list.0)
        .map_err(|e| format!("{e:?}"))?;
    super::super::arg_reserve_probe::set_fail_levels(true);
    assert_eq!(
        core.list_at(param_list.0, root),
        Err(Code::from(Fail::Nodes))
    );
    assert_eq!(
        (core.list_buffer.len(), core.list_buffer.capacity()),
        (0, 0)
    );
    let resolved = core
        .list_at(param_list.0, root)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(resolved, arg_list.0);
    Ok(())
}

#[test]
fn stale_scopes_and_loose_variables_are_refused_at_any_width() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut refused = 0_usize;
    for round in 1..=20_u64 {
        let seed = round.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let spines = build(seed)?;
        let mut core = Core::new(&spines.tables, &library, LIMITS, Switches::ALL, true, None);
        let scope = open_scope(&mut core, &spines, seed).map_err(|e| format!("{e:?}"))?;
        for (scope, fail) in [(Scope::empty(), Fail::Loose), (scope, Fail::Invalid)] {
            for &term in &spines.terms {
                if reads_variable(&core, term) {
                    assert_eq!(core.eval(term, &scope), Err(Code::from(fail)));
                    assert_eq!((core.depth, core.args.len()), (0, 0));
                    refused = refused.wrapping_add(1);
                }
            }
            core.reset();
        }
    }
    assert!(refused > 1000, "{refused} refused");
    Ok(())
}
