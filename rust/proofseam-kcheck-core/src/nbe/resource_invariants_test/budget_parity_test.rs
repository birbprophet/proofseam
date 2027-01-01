use alloc::format;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::value::Scope;
use super::{
    ARITHMETIC, BASE_SCRIPT, FAMILIES, bind_locals, build_nat_dag, const_val, named, open_script,
    push_node, setup_eval_tables, term_of, val_tree_eq, with_fresh, with_fresh_res,
};
use crate::expr::ExportNode;
use crate::level::Level;
use crate::limits::Limits;

fn min_budget(label: &str, hi: u64, mut accepts: impl FnMut(u64) -> Res<bool>) -> Made<u64> {
    assert!(
        matches!(accepts(0), Ok(false)),
        "{label}: expected rejection at budget 0"
    );
    assert!(
        matches!(accepts(hi), Ok(true)),
        "{label}: expected acceptance at budget {hi}"
    );
    let (mut lo, mut high) = (0_u64, hi);
    while lo < high {
        let mid = lo.midpoint(high);
        match accepts(mid) {
            Ok(true) => high = mid,
            Ok(false) => lo = mid.saturating_add(1),
            Err(code) => return Err(format!("{label}: unexpected error {code:?} at {mid}")),
        }
    }
    assert!(matches!(accepts(lo), Ok(true)), "{label}: cliff {lo}");
    assert!(
        lo > 0 && matches!(accepts(lo.saturating_sub(1)), Ok(false)),
        "{label}: cliff {lo} not tight"
    );
    Ok(lo)
}

fn assert_budget_parity(
    label: &str,
    ceilings: Limits,
    mut run: impl FnMut(Limits, Switches) -> Res<bool>,
) -> Made<()> {
    let mut measure = |switches: Switches| -> Made<[u64; 3]> {
        let cap32 = |n: u64| u32::try_from(n).unwrap_or(u32::MAX);
        let steps = min_budget(
            &format!("{label} steps {switches:?}"),
            ceilings.max_steps,
            |s| match run(
                Limits {
                    max_steps: s,
                    ..ceilings
                },
                switches,
            ) {
                Ok(true) => Ok(true),
                Err(code) if code == Code::STEPS => Ok(false),
                other => other,
            },
        )?;
        let depth = min_budget(
            &format!("{label} depth {switches:?}"),
            u64::from(ceilings.max_depth),
            |d| match run(
                Limits {
                    max_depth: cap32(d),
                    ..ceilings
                },
                switches,
            ) {
                Ok(true) => Ok(true),
                Err(code) if code == Code::DEPTH => Ok(false),
                other => other,
            },
        )?;
        let nodes = min_budget(
            &format!("{label} nodes {switches:?}"),
            u64::from(ceilings.max_nodes),
            |n| match run(
                Limits {
                    max_nodes: cap32(n),
                    ..ceilings
                },
                switches,
            ) {
                Ok(true) => Ok(true),
                Err(code) if code == Fail::Nodes.into() => Ok(false),
                other => other,
            },
        )?;
        Ok([steps, depth, nodes])
    };
    let [a_s, a_d, a_n] = measure(Switches::ALL)?;
    let [n_s, n_d, n_n] = measure(Switches::NONE)?;
    assert!(
        a_s <= n_s && a_d <= n_d && a_n <= n_n,
        "{label}: budget regression ALL [{a_s}, {a_d}, {a_n}] > NONE [{n_s}, {n_d}, {n_n}]"
    );
    Ok(())
}

#[test]
fn budget_parity_wide_far_app_8_and_9_nodes() -> Made<()> {
    let (mut tables, library, comb, pair, prop) = setup_eval_tables(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let a1 = push_node(&mut tables, ExportNode::App(v31, v0))?;
    let a2 = push_node(&mut tables, ExportNode::App(a1, v0))?;
    let a3 = push_node(&mut tables, ExportNode::App(a2, v0))?;
    let mut proj_cur = a3;
    for _ in 0..6 {
        proj_cur = push_node(&mut tables, ExportNode::Proj(pair, 0, proj_cur))?;
    }
    let outer9 = push_node(&mut tables, ExportNode::App(proj_cur, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let proj1 = push_node(&mut tables, ExportNode::Proj(pair, 0, a2))?;
    let outer8 = push_node(&mut tables, ExportNode::App(proj1, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let prop_term = term_of(&tables, prop)?;
    for (label, id, want_size) in [
        ("wide_far_8", outer8, 8_u32),
        ("wide_far_9", outer9, 15_u32),
    ] {
        let target = term_of(&tables, id)?;
        assert_budget_parity(label, LIMITS, |limits, switches| {
            let mut core = Core::new(&tables, &library, limits, switches, true, None);
            let ty = core.eval(prop_term, &Scope::empty())?;
            let scope = bind_locals(&mut core, 32, ty)?;
            let _ = core.eval(target, &scope)?;
            Ok(true)
        })?;
        let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        assert_eq!(core_all.heap.terms.get(target).size(), want_size);
        let ty_all = core_all
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let ty_none = core_none
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope_all = bind_locals(&mut core_all, 32, ty_all).map_err(|e| format!("{e:?}"))?;
        let scope_none = bind_locals(&mut core_none, 32, ty_none).map_err(|e| format!("{e:?}"))?;
        let val_all = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{e:?}"))?;
        let val_none = core_none
            .eval(target, &scope_none)
            .map_err(|e| format!("{e:?}"))?;
        assert!(val_tree_eq(&core_all, val_all, &core_none, val_none));
        assert_eq!(
            core_all.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
        assert_eq!(
            core_none.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
    }
    Ok(())
}

#[test]
fn budget_parity_deep_proj_spine_near_and_far() -> Made<()> {
    for (label, var, locals) in [
        ("proj_near_0", 0_u32, 1_u32),
        ("proj_far_31", 31_u32, 32_u32),
    ] {
        let (mut tables, library, comb, pair, prop) = setup_eval_tables(LIMITS)?;
        let empty = tables.intern_levels(&[]).ok_or("empty")?;
        let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
        let mut cur = push_node(&mut tables, ExportNode::BVar(var))?;
        for _ in 0..8 {
            cur = push_node(&mut tables, ExportNode::Proj(pair, 0, cur))?;
        }
        let shared = push_node(&mut tables, ExportNode::App(f, cur))?;
        let root = push_node(&mut tables, ExportNode::App(shared, cur))?;
        let target = term_of(&tables, root)?;
        let prop_term = term_of(&tables, prop)?;
        assert_budget_parity(label, LIMITS, |limits, switches| {
            let mut core = Core::new(&tables, &library, limits, switches, true, None);
            let ty = core.eval(prop_term, &Scope::empty())?;
            let scope = bind_locals(&mut core, locals, ty)?;
            let _ = core.eval(target, &scope)?;
            Ok(true)
        })?;
        let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        let ty_all = core_all
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let ty_none = core_none
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope_all = bind_locals(&mut core_all, locals, ty_all).map_err(|e| format!("{e:?}"))?;
        let scope_none =
            bind_locals(&mut core_none, locals, ty_none).map_err(|e| format!("{e:?}"))?;
        let va = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{e:?}"))?;
        let vn = core_none
            .eval(target, &scope_none)
            .map_err(|e| format!("{e:?}"))?;
        assert!(val_tree_eq(&core_all, va, &core_none, vn));
        assert_eq!(
            core_all.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
        assert_eq!(
            core_none.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
    }
    Ok(())
}

#[test]
fn budget_parity_shared_nat_arithmetic_dag() -> Made<()> {
    let mut session = open_script(
        &[FAMILIES, ARITHMETIC].concat(),
        false,
        LIMITS,
        Switches::ALL,
    )?;
    let (dag_term, ok_term, bad_term) = build_nat_dag(&mut session)?;
    assert_budget_parity("shared_nat_dag", LIMITS, |limits, switches| {
        with_fresh_res(&mut session, limits, switches, |c| {
            let lhs = c.eval(dag_term, &Scope::empty())?;
            let rhs = c.eval(ok_term, &Scope::empty())?;
            c.conv(lhs, rhs)
        })
    })?;
    for switches in [Switches::ALL, Switches::NONE] {
        let ok = with_fresh(&mut session, LIMITS, switches, |c| {
            let lhs = c.eval(dag_term, &Scope::empty())?;
            let rhs = c.eval(bad_term, &Scope::empty())?;
            c.conv(lhs, rhs)
        })?;
        assert!(!ok);
    }
    Ok(())
}

fn check_eta_conv(c: &mut Core<'_>, triple: bool, bad: bool) -> Res<bool> {
    if triple {
        let name = named(c, "Triple")?;
        let ty = const_val(c, "Triple")?;
        let local = c.heap.local(0, ty)?;
        let mut ctor = const_val(c, "Triple.mk")?;
        for idx in 0_u32..3 {
            let arg = if bad && idx == 1 {
                const_val(c, "b0")?
            } else {
                c.projection(name, idx, local)?
            };
            ctor = c.heap.app(ctor, arg)?;
        }
        return c.conv(ctor, local);
    }
    let wrap = const_val(c, "Wrap")?;
    let mk = const_val(c, "Wrap.mk")?;
    let name = named(c, "Wrap")?;
    let mut ty = const_val(c, "A")?;
    let mut tys = Vec::new();
    for _ in 0..8 {
        tys.push(ty);
        ty = c.heap.apply(wrap, &[ty])?;
    }
    let local = c.heap.local(0, ty)?;
    let mut cur = local;
    for _ in 0..8 {
        cur = c.projection(name, 0, cur)?;
    }
    let mut ctor = if bad { const_val(c, "b0")? } else { cur };
    for level in tys {
        ctor = c.heap.apply(mk, &[ctor, level])?;
    }
    c.conv(ctor, local)
}

#[test]
fn budget_parity_struct_eta_triple_and_tower() -> Made<()> {
    let mut session = open_script(BASE_SCRIPT, true, LIMITS, Switches::ALL)?;
    for (label, triple) in [("eta_triple", true), ("eta_tower_8", false)] {
        assert_budget_parity(label, LIMITS, |limits, switches| {
            with_fresh_res(&mut session, limits, switches, |c| {
                check_eta_conv(c, triple, false)
            })
        })?;
        for switches in [Switches::ALL, Switches::NONE] {
            let rejected = with_fresh(&mut session, LIMITS, switches, |c| {
                check_eta_conv(c, triple, true)
            })?;
            assert!(!rejected, "{label} {switches:?}");
        }
    }
    Ok(())
}

#[test]
fn budget_parity_shared_binder_chain() -> Made<()> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty = push_node(&mut tables, ExportNode::Sort(one))?;
    let capture = push_node(&mut tables, ExportNode::BVar(45))?;
    let mut inner_lam = prop;
    let mut inner_pi = ty;
    let mut inner_bad = prop;
    for i in 0..10 {
        let dom = if i == 0 { capture } else { prop };
        inner_lam = push_node(&mut tables, ExportNode::Lam(dom, inner_lam))?;
        inner_pi = push_node(&mut tables, ExportNode::Forall(dom, inner_pi))?;
        inner_bad = push_node(&mut tables, ExportNode::Forall(dom, inner_bad))?;
    }
    let warm_lam = push_node(&mut tables, ExportNode::Lam(ty, inner_lam))?;
    let warm_pi = push_node(&mut tables, ExportNode::Forall(ty, inner_pi))?;
    let next_lam = push_node(&mut tables, ExportNode::Lam(prop, inner_lam))?;
    let next_pi = push_node(&mut tables, ExportNode::Forall(prop, inner_pi))?;
    let next_bad = push_node(&mut tables, ExportNode::Forall(prop, inner_bad))?;
    let ids = (
        term_of(&tables, warm_lam)?,
        term_of(&tables, warm_pi)?,
        term_of(&tables, next_lam)?,
        term_of(&tables, next_pi)?,
        term_of(&tables, next_bad)?,
        term_of(&tables, prop)?,
    );
    let library = Library::new(Vec::new());
    let run_check = |limits: Limits, switches: Switches, bad: bool| -> Res<bool> {
        let mut core = Core::new(&tables, &library, limits, switches, true, None);
        let sort_val = core.eval(ids.5, &Scope::empty())?;
        let scope = bind_locals(&mut core, 46, sort_val)?;
        let warm_goal = core.eval(ids.1, &scope)?;
        let _ = core.check_goal(ids.0, &scope, warm_goal, false)?;
        let goal_term = if bad { ids.4 } else { ids.3 };
        let goal = core.eval(goal_term, &scope)?;
        match core.check_goal(ids.2, &scope, goal, false) {
            Ok(_) => Ok(true),
            Err(err) if matches!(err.fail(0), Fail::Mismatch(_)) => Ok(false),
            Err(err) => Err(err),
        }
    };
    assert_budget_parity("shared_binder_chain", LIMITS, |limits, switches| {
        run_check(limits, switches, false)
    })?;
    for switches in [Switches::ALL, Switches::NONE] {
        assert_eq!(run_check(LIMITS, switches, true), Ok(false));
    }
    Ok(())
}
