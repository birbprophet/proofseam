extern crate std;

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, SHORT_APP, Scope, Val};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;
use crate::limits::Limits;

const VARIABLES: u32 = 6;

struct Random(u64);

impl Random {
    const fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, most: usize) -> usize {
        let most = u64::try_from(most.max(1)).unwrap_or(1);
        usize::try_from(self.next().checked_rem(most).unwrap_or(0)).unwrap_or(0)
    }

    fn pick(&mut self, from: &[ExportId]) -> Made<ExportId> {
        let at = self.below(from.len());
        from.get(at).copied().ok_or_else(|| String::from("pick"))
    }
}

struct Spines {
    tables: Tables,
    prop: TermId,
    values: Vec<TermId>,
    terms: Vec<TermId>,
}

fn push(tables: &mut Tables, node: ExportNode) -> Made<ExportId> {
    tables.push_export(node).ok_or_else(|| String::from("push"))
}

fn term_of(tables: &Tables, id: ExportId) -> Made<TermId> {
    tables
        .resolve_export(id)
        .map(|expr| TermId(expr.0))
        .ok_or_else(|| String::from("resolve"))
}

fn apply_all(tables: &mut Tables, head: ExportId, args: &[ExportId]) -> Made<ExportId> {
    args.iter()
        .try_fold(head, |f, &x| push(tables, ExportNode::App(f, x)))
}

fn build(seed: u64) -> Made<Spines> {
    let mut random = Random(seed);
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let prop = push(&mut tables, ExportNode::Sort(zero))?;
    let mut heads = Vec::new();
    for text in ["f", "g", "h"] {
        let name = tables.intern_name(text).ok_or("name")?;
        heads.push(push(&mut tables, ExportNode::Const(name, empty))?);
    }
    let mut closed = heads.clone();
    for width in [1, 2, SHORT_APP, 63, 64, 65] {
        let args: Vec<ExportId> = (0..width)
            .map(|_| random.pick(&heads))
            .collect::<Made<_>>()?;
        let head = random.pick(&heads)?;
        closed.push(apply_all(&mut tables, head, &args)?);
    }
    let bound = push(&mut tables, ExportNode::BVar(0))?;
    let outer = push(&mut tables, ExportNode::BVar(1))?;
    let head = random.pick(&heads)?;
    for body in [
        bound,
        head,
        apply_all(&mut tables, bound, &[head, head])?,
        apply_all(&mut tables, head, &[bound, bound, head])?,
    ] {
        closed.push(push(&mut tables, ExportNode::Lam(prop, body))?);
    }
    let inner = apply_all(&mut tables, outer, &[bound, head])?;
    let inner = push(&mut tables, ExportNode::Lam(prop, inner))?;
    closed.push(push(&mut tables, ExportNode::Lam(prop, inner))?);
    let mut operands = closed.clone();
    let mut callees = heads.clone();
    for idx in 0..VARIABLES {
        let variable = push(&mut tables, ExportNode::BVar(idx))?;
        operands.push(variable);
        operands.push(variable);
        callees.push(variable);
    }
    let mut spines = Vec::new();
    for _ in 0..48 {
        let width = random.below(18).saturating_add(1);
        let args: Vec<ExportId> = (0..width)
            .map(|_| random.pick(&operands))
            .collect::<Made<_>>()?;
        let head = random.pick(&callees)?;
        let spine = apply_all(&mut tables, head, &args)?;
        operands.push(spine);
        spines.push(spine);
        if random.below(4) == 0 {
            operands.push(push(&mut tables, ExportNode::Lam(prop, spine))?);
        }
    }
    let resolve = |list: &[ExportId]| {
        list.iter()
            .map(|&id| term_of(&tables, id))
            .collect::<Made<Vec<_>>>()
    };
    Ok(Spines {
        prop: term_of(&tables, prop)?,
        values: resolve(&closed)?,
        terms: resolve(&spines)?,
        tables,
    })
}

fn open_scope(core: &mut Core<'_>, spines: &Spines, seed: u64) -> Res<Scope> {
    let mut random = Random(seed);
    let ty = core.eval(spines.prop, &Scope::empty())?;
    let mut scope = Scope::empty();
    for level in 0..VARIABLES {
        let at = random.below(spines.values.len().saturating_mul(2));
        let value = match spines.values.get(at) {
            Some(&term) => core.eval(term, &Scope::empty())?,
            None => core.heap.local(level, ty)?,
        };
        scope = core.heap.bind(&scope, value)?;
    }
    Ok(scope)
}

fn reference(
    core: &mut Core<'_>,
    known: &mut BTreeMap<TermId, Val>,
    term: TermId,
    scope: &Scope,
) -> Res<Val> {
    if let Some(&value) = known.get(&term) {
        return Ok(value);
    }
    let mut args = Vec::new();
    let mut head = term;
    while let Node::App(f, x) = core.node(head) {
        args.push(x);
        head = f;
    }
    let mut value = core.eval(head, scope)?;
    let mut reducing = matches!(core.node(head), Node::BVar(_));
    while let Some(arg) = args.pop() {
        let arg = reference(core, known, arg, scope)?;
        reducing = reducing && matches!(core.heap.cell(value), Cell::Lam { .. });
        value = if reducing {
            core.body_with(value, arg)?
        } else {
            core.heap.app(value, arg)?
        };
    }
    known.insert(term, value);
    Ok(value)
}

fn general(core: &mut Core<'_>, term: TermId, scope: &Scope) -> Res<Val> {
    let Node::App(f, x) = core.node(term) else {
        return core.eval(term, scope);
    };
    core.tick()?;
    core.enter()?;
    let result = core
        .any_value(x, scope)
        .and_then(|next| core.long_spine(&[], Some(next), f, scope));
    core.leave();
    result
}

fn short(core: &mut Core<'_>, term: TermId, scope: &Scope) -> Res<Val> {
    core.eval(term, scope)
}

type Outcome = (Result<Val, Code>, u64, u32, usize, usize, usize);

fn observe(
    spines: &Spines,
    library: &Library,
    limits: Limits,
    (term, seed): (TermId, u64),
    run: fn(&mut Core<'_>, TermId, &Scope) -> Res<Val>,
) -> Option<Outcome> {
    let mut core = Core::new(&spines.tables, library, limits, Switches::NONE, true, None);
    let scope = open_scope(&mut core, spines, seed).ok()?;
    let result = run(&mut core, term, &scope);
    let left = (core.args.len(), core.heap.vars_len(), core.heap.size());
    Some((result, core.steps, core.depth, left.0, left.1, left.2))
}

#[test]
fn random_spines_match_one_argument_at_a_time() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut wide = 0_usize;
    let mut reduced = 0_usize;
    for round in 1..=60_u64 {
        let seed = round.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let spines = build(seed)?;
        for switches in [Switches::ALL, Switches::NONE] {
            let limits = LIMITS;
            let mut core = Core::new(&spines.tables, &library, limits, switches, true, None);
            let scope = open_scope(&mut core, &spines, seed).map_err(|e| format!("{e:?}"))?;
            let mut known = BTreeMap::new();
            for &term in &spines.terms {
                core.steps = 0;
                let expected =
                    reference(&mut core, &mut known, term, &scope).map_err(|e| format!("{e:?}"))?;
                let actual = match core.eval(term, &scope) {
                    Err(Code::STEPS) if switches == Switches::NONE => continue,
                    found => found.map_err(|e| format!("{e:?}"))?,
                };
                assert_eq!(actual, expected, "round {round} term {term:?}");
                assert_eq!((core.depth, core.args.len()), (0, 0));
                let (mut head, mut width) = (term, 0_usize);
                while let Node::App(f, _) = core.node(head) {
                    head = f;
                    width = width.wrapping_add(1);
                }
                wide = wide.wrapping_add(usize::from(width > SHORT_APP));
                if let Node::BVar(idx) = core.node(head)
                    && matches!(
                        core.heap.cell(core.heap.peek(&scope, idx)),
                        Cell::Lam { .. }
                    )
                {
                    reduced = reduced.wrapping_add(1);
                }
            }
        }
    }
    assert!(
        wide > 1000 && reduced > 200,
        "{wide} wide, {reduced} reduced"
    );
    Ok(())
}

#[test]
fn short_spines_meet_every_limit_exactly_where_the_general_path_does() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut refused = 0_usize;
    for round in 1..=6_u64 {
        let seed = round.wrapping_mul(0xd6e8_feb8_6659_fd93);
        let spines = build(seed)?;
        for &term in spines.terms.iter().step_by(5) {
            let at = (term, seed);
            let full = observe(&spines, &library, LIMITS, at, short).ok_or("scope")?;
            assert_eq!(Some(full), observe(&spines, &library, LIMITS, at, general));
            let steps = full.1.min(400);
            let sweep = (0..=steps)
                .map(|max_steps| Limits {
                    max_steps,
                    ..LIMITS
                })
                .chain((0..=24).map(|max_depth| Limits {
                    max_depth,
                    ..LIMITS
                }))
                .chain((1..=160).map(|max_nodes| Limits {
                    max_nodes: max_nodes * 3,
                    ..LIMITS
                }));
            for limits in sweep {
                let fast = observe(&spines, &library, limits, at, short);
                assert_eq!(
                    fast,
                    observe(&spines, &library, limits, at, general),
                    "round {round} {limits:?}"
                );
                refused = refused.wrapping_add(usize::from(fast.is_some_and(|f| f.0.is_err())));
            }
        }
    }
    assert!(refused > 1000, "{refused} refused");
    Ok(())
}

#[test]
fn a_spine_costs_one_step_plus_its_strides_and_the_head_it_extends() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let name = tables.intern_name("f").ok_or("name")?;
    let constant = push(&mut tables, ExportNode::Const(name, empty))?;
    let operand = push(&mut tables, ExportNode::BVar(0))?;
    let variable = push(&mut tables, ExportNode::BVar(1))?;
    let mut spines = Vec::new();
    for width in 1..=40_usize {
        let args: Vec<ExportId> = (0..width).map(|_| operand).collect();
        let of_constant = apply_all(&mut tables, constant, &args)?;
        let of_variable = apply_all(&mut tables, variable, &args)?;
        spines.push((
            width,
            term_of(&tables, of_constant)?,
            term_of(&tables, of_variable)?,
        ));
    }
    let constant = term_of(&tables, constant)?;
    for held in [0_usize, 1, 2, 9, 63, 64] {
        let mut core = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        let run = |core: &mut Core<'_>| -> Res<()> {
            let base = core.eval(constant, &Scope::empty())?;
            let args: Vec<Val> = (0..held).map(|_| base).collect();
            let head = core.heap.apply(base, &args)?;
            let scope = core.heap.bind(&Scope::empty(), head)?;
            let scope = core.heap.bind(&scope, base)?;
            for &(width, of_constant, of_variable) in &spines {
                for (term, extra) in [(of_constant, 1), (of_variable, held)] {
                    let before = core.steps;
                    core.eval(term, &scope)?;
                    let expected = 1_usize.wrapping_add(width >> 3).wrapping_add(extra);
                    let spent = core.steps.wrapping_sub(before);
                    assert_eq!(usize::try_from(spent), Ok(expected), "{width} on {held}");
                }
            }
            Ok(())
        };
        run(&mut core).map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn reads_variable(core: &Core<'_>, term: TermId) -> bool {
    match core.node(term) {
        Node::App(f, x) => reads_variable(core, f) || reads_variable(core, x),
        node => matches!(node, Node::BVar(_)),
    }
}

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

fn build_open_eight_arg() -> Made<(Tables, TermId, TermId, TermId)> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f_name = tables.intern_name("f").ok_or("f")?;
    let a_name = tables.intern_name("a").ok_or("a")?;
    let f = push(&mut tables, ExportNode::Const(f_name, empty))?;
    let a = push(&mut tables, ExportNode::Const(a_name, empty))?;
    let v = push(&mut tables, ExportNode::BVar(0))?;
    let args = [v, a, a, a, a, a, a, a];
    let spine = apply_all(&mut tables, f, &args)?;
    let spine_id = term_of(&tables, spine)?;
    let f_id = term_of(&tables, f)?;
    let a_id = term_of(&tables, a)?;
    Ok((tables, spine_id, f_id, a_id))
}

#[test]
fn eight_arg_spill_uses_exact_capacity_and_step_counts() -> Made<()> {
    let library = Library::new(Vec::new());
    let (tables, spine, f, a) = build_open_eight_arg()?;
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
        assert_eq!(core.args.capacity(), 8, "switches={switches:?}");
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
fn reused_args_seven_to_eight_preserves_prior_elements() -> Made<()> {
    let library = Library::new(Vec::new());
    let (tables, spine, f, a) = build_open_eight_arg()?;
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
    let (tables, spine, _f, a) = build_open_eight_arg()?;
    let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let a_val = core
        .eval(a, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = core
        .heap
        .bind(&Scope::empty(), a_val)
        .map_err(|e| format!("{e:?}"))?;
    super::arg_reserve_probe::set_fail_next(true);
    assert_eq!(core.eval(spine, &scope), Err(Code::from(Fail::Nodes)));
    assert_eq!(
        (core.args.len(), core.args.capacity(), core.depth),
        (0, 0, 0)
    );

    let prior: Vec<Val> = (0..7).map(|i| Val(200_u32.wrapping_add(i))).collect();
    core.args.reserve_exact(7);
    core.args.extend_from_slice(&prior);
    super::arg_reserve_probe::set_fail_next(true);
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

    super::arg_reserve_probe::set_fail_next(true);
    assert_eq!(core.applied(f_val, a_val), Err(Code::from(Fail::Nodes)));
    assert_eq!((core.args.len(), core.args.capacity()), (0, 0));
    assert!(core.applied(f_val, a_val).is_ok());
    assert_eq!(core.args.len(), 0);

    let root = core
        .heap
        .root(params, arg_list.0)
        .map_err(|e| format!("{e:?}"))?;
    super::arg_reserve_probe::set_fail_levels(true);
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
