use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::fail::Fail;
use super::super::model::script::Made;
use super::super::state::{Core, Switches};
use super::super::term::Node;
use super::super::value::{Cell, Scope, Val};
use super::{
    BASE_SCRIPT, DEEP_LIMITS, bind_locals, const_val, named, on_2mib_stack, open_script, push_node,
    setup_eval_tables, term_of, val_tree_eq, with_fresh,
};
use crate::expr::ExportNode;

#[test]
fn stack_guard_eval_deep_right_nested_app() -> Made<()> {
    on_2mib_stack("stack_guard_eval", || {
        const DEPTH: usize = 6_000;
        let (mut tables, library, comb, _, prop) = setup_eval_tables(DEEP_LIMITS)?;
        let empty = tables.intern_levels(&[]).ok_or("empty")?;
        let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
        let mut cur = push_node(&mut tables, ExportNode::BVar(0))?;
        for _ in 0..DEPTH {
            cur = push_node(&mut tables, ExportNode::App(f, cur))?;
        }
        let target = term_of(&tables, cur)?;
        let prop_term = term_of(&tables, prop)?;
        let run = |switches: Switches| -> Made<(Core<'_>, Val)> {
            let mut core = Core::new(&tables, &library, DEEP_LIMITS, switches, true, None);
            let ty = core
                .eval(prop_term, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
            let val = core.eval(target, &scope).map_err(|e| format!("{e:?}"))?;
            Ok((core, val))
        };
        let (core_all, val_all) = run(Switches::ALL)?;
        let (core_none, val_none) = run(Switches::NONE)?;
        assert!(val_tree_eq(&core_all, val_all, &core_none, val_none));
        let mut cur_val = val_all;
        let mut walked = 0_usize;
        while let Cell::App { .. } | Cell::AppStep { .. } = core_all.heap.cell(cur_val) {
            cur_val = core_all.heap.app_arg(cur_val, 0).ok_or("missing app arg")?;
            walked = walked.saturating_add(1);
        }
        assert_eq!(walked, DEPTH);
        Ok(())
    })
}

#[test]
fn stack_guard_check_deep_lam_pi_app_tower() -> Made<()> {
    on_2mib_stack("stack_guard_check", || {
        const DEPTH: usize = 1_200;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let ok = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a_name = named(c, "A")?;
                let a_term = c.con(a_name, &[])?;
                let f_term = c.con(named(c, "f")?, &[])?;
                let x_term = c.con(named(c, "a0")?, &[])?;
                let mut body = x_term;
                for _ in 0..DEPTH {
                    body = c.make(Node::app(f_term, body))?;
                }
                let mut lam = body;
                let mut pi = a_term;
                for _ in 0..DEPTH {
                    lam = c.make(Node::lam(a_term, lam))?;
                    pi = c.make(Node::pi(a_term, pi))?;
                }
                let pi_val = c.open_term(pi)?;
                let _ = c.check_goal(lam, &Scope::empty(), pi_val, false)?;
                let checked = c.check(lam, &Scope::empty(), false)?;
                c.conv(checked.ty, pi_val)
            })?;
            results.push(ok);
        }
        assert_eq!(results, vec![true, true]);
        Ok(())
    })
}

#[test]
fn stack_guard_infer_deep_app_pi_proj_chain() -> Made<()> {
    on_2mib_stack("stack_guard_infer", || {
        const DEPTH: usize = 1_200;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let ok = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a_val = const_val(c, "A")?;
                let f_val = const_val(c, "f")?;
                let x_val = const_val(c, "a0")?;
                let pair_name = named(c, "Pair")?;
                let mk_val = const_val(c, "Pair.mk")?;
                let mut app = x_val;
                for _ in 0..DEPTH {
                    app = c.heap.app(f_val, app)?;
                }
                let ty_app = c.infer(app)?;
                let mut proj_chain = x_val;
                for _ in 0..DEPTH {
                    let wrapped = c.heap.apply(mk_val, &[x_val, proj_chain])?;
                    proj_chain = c.projection(pair_name, 0, wrapped)?;
                }
                let ty_proj = c.infer(proj_chain)?;
                let a_term = c.quote(a_val)?;
                let mut pi_term = a_term;
                for _ in 0..DEPTH {
                    pi_term = c.make(Node::pi(a_term, pi_term))?;
                }
                let pi_val = c.open_term(pi_term)?;
                let ty_pi = c.infer_pi(pi_val)?;
                let sort_one = c.levels.succ(c.levels.zero()).ok_or(Fail::Invalid)?;
                let expected_sort = c.sort(sort_one)?;
                Ok(c.conv(ty_app, a_val)? && c.conv(ty_proj, a_val)? && ty_pi == expected_sort)
            })?;
            results.push(ok);
        }
        assert_eq!(results, vec![true, true]);
        Ok(())
    })
}

#[test]
fn stack_guard_quote_deep_lam_pi_chain() -> Made<()> {
    on_2mib_stack("stack_guard_quote", || {
        const DEPTH: usize = 2_000;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut quoted_depths = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let counts = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a_term = c.con(named(c, "A")?, &[])?;
                let mut lam_term = c.make(Node::BVar(0))?;
                let mut pi_term = a_term;
                for _ in 0..DEPTH {
                    lam_term = c.make(Node::lam(a_term, lam_term))?;
                    pi_term = c.make(Node::pi(a_term, pi_term))?;
                }
                let lam_val = c.open_term(lam_term)?;
                let pi_val = c.open_term(pi_term)?;
                let q_lam = c.quote(lam_val)?;
                let q_pi = c.quote(pi_val)?;
                let (mut l_count, mut l_cur) = (0_usize, q_lam);
                while let Node::Lam(_, body, _) = c.node(l_cur) {
                    l_count = l_count.saturating_add(1);
                    l_cur = body;
                }
                let (mut p_count, mut p_cur) = (0_usize, q_pi);
                while let Node::Pi(_, body, _) = c.node(p_cur) {
                    p_count = p_count.saturating_add(1);
                    p_cur = body;
                }
                let bv0 = c.make(Node::BVar(0))?;
                Ok((l_count, l_cur == bv0, p_count))
            })?;
            quoted_depths.push(counts);
        }
        assert_eq!(
            quoted_depths,
            vec![(DEPTH, true, DEPTH), (DEPTH, true, DEPTH)]
        );
        Ok(())
    })
}

#[test]
fn stack_guard_conv_deep_pi_app_chain() -> Made<()> {
    on_2mib_stack("stack_guard_conv", || {
        const DEPTH: usize = 2_000;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let outcome = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a = c.con(named(c, "A")?, &[])?;
                let alias = c.con(named(c, "Alias")?, &[])?;
                let f = c.con(named(c, "f")?, &[])?;
                let mut tail_ok = c.con(named(c, "a0")?, &[])?;
                let mut tail_bad = c.con(named(c, "b0")?, &[])?;
                for _ in 0..DEPTH {
                    tail_ok = c.make(Node::app(f, tail_ok))?;
                    tail_bad = c.make(Node::app(f, tail_bad))?;
                }
                let (mut left, mut right, mut bad) = (tail_ok, tail_ok, tail_bad);
                for _ in 0..DEPTH {
                    left = c.make(Node::pi(a, left))?;
                    right = c.make(Node::pi(alias, right))?;
                    bad = c.make(Node::pi(alias, bad))?;
                }
                let (lv, rv, bv) = (c.open_term(left)?, c.open_term(right)?, c.open_term(bad)?);
                Ok((c.conv(lv, rv)?, c.conv(lv, bv)?))
            })?;
            results.push(outcome);
        }
        assert_eq!(results, vec![(true, false), (true, false)]);
        Ok(())
    })
}
