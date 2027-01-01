mod budget_controls_test;
mod evaluated_binders_test;
mod local_walks_test;
mod shared_dag_test;
mod wide_tails_cliffs_test;
mod wide_tails_controls_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::library::Library;
use super::super::model::script::Made;
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::TermId;
use super::super::value::{Scope, Val};
use super::inner_memo::{self, Far};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;
use crate::limits::Limits;

const TOP: Scope = Scope::empty();

const BIG_LIMITS: Limits = Limits {
    max_steps: 20_000_000,
    max_depth: 16_384,
    max_nodes: 1 << 22,
};

fn push_node(tables: &mut Tables, node: ExportNode) -> Made<ExportId> {
    tables.push_export(node).ok_or_else(|| String::from("push"))
}

fn term_of(tables: &Tables, id: ExportId) -> Made<TermId> {
    tables
        .resolve_export(id)
        .map(|expr| TermId(expr.0))
        .ok_or_else(|| String::from("resolve"))
}

fn base_tables(limits: Limits) -> Made<(Tables, ExportId, ExportId, ExportId)> {
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let ty1 = push_node(&mut tables, ExportNode::Sort(two))?;
    Ok((tables, prop, ty0, ty1))
}

#[derive(Clone, Copy, Debug)]
struct Snapshot {
    vars: usize,
    args: usize,
    trail: usize,
    depth: u32,
    var_types: usize,
}

fn snap(core: &Core<'_>) -> Snapshot {
    Snapshot {
        vars: core.heap.vars_len(),
        args: core.args.len(),
        trail: core.trail.len(),
        depth: core.depth,
        var_types: core.var_types.len(),
    }
}

fn assert_clean(core: &Core<'_>, before: Snapshot, label: &str) {
    let after = snap(core);
    assert_eq!(after.vars, before.vars, "vars leak: {label}");
    assert_eq!(after.args, before.args, "args leak: {label}");
    assert_eq!(after.trail, before.trail, "trail leak: {label}");
    assert_eq!(after.depth, before.depth, "depth leak: {label}");
    assert_eq!(after.var_types, before.var_types, "var_types leak: {label}");
}

fn build_closed_shared_lam_pi(
    tables: &mut Tables,
    prop: ExportId,
    ty0: ExportId,
    n: usize,
    m: usize,
    bad_domain_at: Option<usize>,
    bad_body: bool,
) -> Made<ExportId> {
    let lam_leaf = if bad_body { ty0 } else { prop };
    let pi_leaf = ty0;
    let mut lam = push_node(tables, ExportNode::Lam(prop, lam_leaf))?;
    let mut pi = push_node(tables, ExportNode::Forall(prop, pi_leaf))?;
    for step in 1..n {
        let lam_dom = if bad_domain_at == Some(step) {
            ty0
        } else {
            prop
        };
        lam = push_node(tables, ExportNode::Lam(lam_dom, lam))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    }
    let mut root = prop;
    for j in 0..m {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(tables, ExportNode::Lam(dom, lam))?;
        let w_pi = push_node(tables, ExportNode::Forall(dom, pi))?;
        root = push_node(tables, ExportNode::Let(w_pi, w_lam, root))?;
    }
    Ok(root)
}

fn build_open_shared_lam_pi(
    tables: &mut Tables,
    prop: ExportId,
    ty0: ExportId,
    n: usize,
    m: usize,
    outer_dom: ExportId,
    expected_tail: ExportId,
) -> Made<(ExportId, ExportId)> {
    let top_depth = u32::try_from(n.saturating_add(1)).unwrap_or(u32::MAX);
    let mut lam = push_node(tables, ExportNode::BVar(top_depth))?;
    let mut pi = expected_tail;
    for _ in 0..n {
        lam = push_node(tables, ExportNode::Lam(prop, lam))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    }
    let pair_inner = push_node(tables, ExportNode::Lam(ty0, prop))?;
    let pair_fn = push_node(tables, ExportNode::Lam(ty0, pair_inner))?;
    let mut leaves = Vec::with_capacity(m);
    for j in 0..m {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(tables, ExportNode::Lam(dom, lam))?;
        let w_pi = push_node(tables, ExportNode::Forall(dom, pi))?;
        let check_leaf = push_node(tables, ExportNode::Let(w_pi, w_lam, prop))?;
        leaves.push(check_leaf);
    }
    let mut body = leaves.pop().unwrap_or(prop);
    while let Some(leaf) = leaves.pop() {
        let partial = push_node(tables, ExportNode::App(pair_fn, leaf))?;
        body = push_node(tables, ExportNode::App(partial, body))?;
    }
    let root_lam = push_node(tables, ExportNode::Lam(outer_dom, body))?;
    let root_pi = push_node(tables, ExportNode::Forall(outer_dom, ty0))?;
    Ok((root_lam, root_pi))
}

fn build_let_wrapped_pi_dag(
    tables: &mut Tables,
    prop: ExportId,
    ty0: ExportId,
    n: usize,
    m: usize,
) -> Made<ExportId> {
    let mut lam = push_node(tables, ExportNode::Lam(prop, prop))?;
    let mut pi = push_node(tables, ExportNode::Forall(prop, ty0))?;
    for step in 1..n {
        lam = push_node(tables, ExportNode::Lam(prop, lam))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
        if step.trailing_zeros() >= 4 {
            pi = push_node(tables, ExportNode::Let(ty0, prop, pi))?;
        }
    }
    let mut root = prop;
    for j in 0..m {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(tables, ExportNode::Lam(dom, lam))?;
        let w_pi = push_node(tables, ExportNode::Forall(dom, pi))?;
        root = push_node(tables, ExportNode::Let(w_pi, w_lam, root))?;
    }
    Ok(root)
}

fn run_check_goal(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    lam: TermId,
    pi: TermId,
    label: &str,
) -> Made<(super::super::fail::Res<Val>, u64, usize)> {
    let mut core = Core::new(tables, library, limits, switches, true, None);
    let before = snap(&core);
    let expected = core
        .eval(pi, &TOP)
        .map_err(|e| format!("{label} eval pi: {e:?}"))?;
    let res = core.check_goal(lam, &TOP, expected, false);
    assert_clean(&core, before, label);
    Ok((res, core.steps, core.heap.size()))
}

fn run_check(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    term: TermId,
    want: bool,
    label: &str,
) -> (super::super::fail::Res<Val>, u64, usize) {
    let mut core = Core::new(tables, library, limits, switches, true, None);
    let before = snap(&core);
    let res = core.check(term, &TOP, want).map(|t| t.ty);
    assert_clean(&core, before, label);
    (res, core.steps, core.heap.size())
}

fn assert_linear_steps(steps: &[u64], num: u64, den: u64, label: &str) -> Made<()> {
    let (s0, s1, s2) = (
        *steps.first().ok_or("s0")?,
        *steps.get(1).ok_or("s1")?,
        *steps.get(2).ok_or("s2")?,
    );
    assert!(
        s1.saturating_mul(den) <= s0.saturating_mul(num)
            && s2.saturating_mul(den) <= s1.saturating_mul(num),
        "{label}: expected linear scaling, got steps={steps:?}"
    );
    Ok(())
}

type LimitSetter = fn(Limits, u64) -> Limits;

fn inner_steps(core: &mut Core<'_>, lam: TermId, scope: &Scope, goal: Option<Val>) -> Res<u64> {
    let before = core.steps;
    if let Some(expected) = goal {
        inner_memo::check_against(core, (lam, Val::NONE), scope, expected)?;
    } else {
        let vars = core.heap.vars_len();
        let result = inner_memo::check_body(core, lam, scope);
        core.heap.truncate_vars(vars);
        result?;
    }
    Ok(core.steps.saturating_sub(before))
}

struct Tails {
    tables: Tables,
    prop: TermId,
    invalid: TermId,
    last: u32,
    wrappers: Vec<(TermId, TermId)>,
}

impl Tails {
    fn new(n: u32, far: bool) -> Made<Self> {
        Self::build(n, far, false, 64)
    }

    fn build(n: u32, far: bool, distinct: bool, last: u32) -> Made<Self> {
        let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
        let invalid = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
        let (mut lam, mut pi) = (prop, ty);
        for idx in (0..n).rev() {
            let dom = if idx < 4 {
                push_node(
                    &mut tables,
                    ExportNode::BVar(idx.saturating_mul(2).saturating_add(1)),
                )?
            } else if far && idx == n.saturating_sub(1) {
                push_node(&mut tables, ExportNode::BVar(n.saturating_add(last)))?
            } else {
                prop
            };
            lam = push_node(&mut tables, ExportNode::Lam(dom, lam))?;
            pi = push_node(&mut tables, ExportNode::Forall(dom, pi))?;
        }
        let mut wrappers = Vec::new();
        for i in 0..n {
            let dom = if distinct {
                push_node(&mut tables, ExportNode::Forall(prop, prop))?
            } else if i & 1 == 0 {
                prop
            } else {
                ty
            };
            let l = push_node(&mut tables, ExportNode::Lam(dom, lam))?;
            let p = push_node(&mut tables, ExportNode::Forall(dom, pi))?;
            wrappers.push((term_of(&tables, l)?, term_of(&tables, p)?));
        }
        let tail = term_of(&tables, lam)?;
        let info = tables.terms.base().get(tail.0).ok_or("tail")?;
        assert_eq!(info.uses_far(), far);
        assert!(info.shared() && info.mask.count_ones() > 2);
        Ok(Self {
            prop: term_of(&tables, prop)?,
            invalid: term_of(&tables, invalid)?,
            last,
            tables,
            wrappers,
        })
    }

    fn scope(&self, core: &mut Core<'_>, bad: Option<u32>) -> Res<Scope> {
        let value = core.eval(self.prop, &TOP)?;
        let invalid = core.eval(self.invalid, &TOP)?;
        let mut scope = TOP;
        for i in (0..=self.last).rev() {
            core.heap
                .extend(&mut scope, if Some(i) == bad { invalid } else { value })?;
        }
        Ok(scope)
    }

    fn rollback(&self, core: &mut Core<'_>, body: bool) -> Res<()> {
        let &(lam, pi) = self.wrappers.first().ok_or(Fail::Invalid)?;
        let original = self.scope(core, None)?;
        let prop = core.eval(self.prop, &TOP)?;
        let local = core.heap.local(0, prop)?;
        let speculative = core.heap.bind(&original, local)?;
        let replay = |core: &mut Core<'_>, scope: &Scope| -> Res<bool> {
            let goal = if body {
                None
            } else {
                Some(core.eval(pi, scope)?)
            };
            Ok(inner_steps(core, lam, scope, goal)? == 1)
        };
        let held = |core: &Core<'_>| core.caches.far[0].each_ref().map(Far::held);
        let one = if body { [0, 1] } else { [1, 0] };
        assert_eq!(held(core), one);
        core.caches.begin_pending();
        assert_eq!(held(core), [0, 0]);
        assert!(!replay(core, &speculative)?);
        assert_eq!(held(core), one);
        assert!(replay(core, &speculative)?);
        let retained = core.caches.far[0].each_ref().map(Far::size);
        assert!(retained.iter().any(|&bytes| bytes > 0));
        core.caches.end_pending();
        assert_eq!(held(core), one);
        assert!(core.caches.far[1].iter().all(|m| m.held() == 0));
        assert_eq!(core.caches.far[1].each_ref().map(Far::size), retained);
        assert!(replay(core, &original)?);
        assert_eq!(held(core), one);
        assert!(!replay(core, &speculative)?);
        assert_eq!(held(core), one.map(|v| v.saturating_mul(2)));
        assert!(replay(core, &speculative)?);
        Ok(())
    }

    fn run(&self, core: &mut Core<'_>, body: bool) -> Res<()> {
        let scope = self.scope(core, None)?;
        for &(lam, pi) in &self.wrappers {
            let before = snap(core);
            let result = if body {
                core.check(lam, &scope, false).map(|_| ())
            } else {
                let expected = core.eval(pi, &scope)?;
                core.check_goal(lam, &scope, expected, false).map(|_| ())
            };
            assert_clean(core, before, "wide tail");
            result?;
        }
        Ok(())
    }
}

fn exact_cliffs(
    tables: &Tables,
    lib: &Library,
    run: impl Fn(&mut Core<'_>) -> Res<()>,
    all: (u64, u32, u32),
    none: (u64, u32, u32),
    main: (u64, u32, u32),
) {
    for (steps, nodes, depth) in [none, main] {
        assert!(all.0 <= steps && all.1 <= nodes && all.2 <= depth);
    }
    for (switches, (max_steps, max_nodes, max_depth)) in
        [(Switches::ALL, all), (Switches::NONE, none)]
    {
        let tight = Limits {
            max_steps,
            max_depth,
            max_nodes,
        };
        let check = |limits| {
            let mut core = Core::new(tables, lib, limits, switches, true, None);
            run(&mut core).map_err(|code| code.fail(core.fault))
        };
        assert_eq!(check(tight), Ok(()));
        assert_eq!(
            check(Limits {
                max_steps: max_steps.saturating_sub(1),
                ..tight
            }),
            Err(Fail::Steps)
        );
        assert_eq!(
            check(Limits {
                max_nodes: max_nodes.saturating_sub(1),
                ..tight
            }),
            Err(Fail::Nodes)
        );
        assert_eq!(
            check(Limits {
                max_depth: max_depth.saturating_sub(1),
                ..tight
            }),
            Err(Fail::Depth)
        );
    }
}
