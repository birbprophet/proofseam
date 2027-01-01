use alloc::collections::BTreeMap;
use alloc::{format, vec};

use super::super::super::decl::begin;
use super::super::super::fail::Res;
use super::super::super::model::script::{Made, Script, Session, Setup};
use super::super::super::state::Switches;
use super::super::super::term::Node;
use super::super::{Block, TypeDecl, admit_family, mentions_cached};
use super::{
    DEEP_LIMITS, DEEP_V320, base_chain, base_pis, box_prop_v320_script, empty_const, intern_name,
    mk_const, prop_ctor_decl, prop_rec_decl, prop_type_decl, push_node, set_v320_flags,
    v320_prop_flags, zero_level,
};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;

fn base_valid_nested_tree_block(session: &mut Session, pad_ty: ExportId) -> Made<Block> {
    let t_id = intern_name(session, "Tree")?;
    let t_mk = intern_name(session, "Tree.mk")?;
    let t_rec = intern_name(session, "Tree.rec")?;
    let t_rec1 = intern_name(session, "Tree.rec_1")?;
    let pbox_id = intern_name(session, "PBox")?;
    let pbox_mk_id = intern_name(session, "PBox.mk")?;
    let l0 = zero_level(session)?;
    let prop = push_node(session, ExportNode::Sort(l0))?;
    let t_term = empty_const(session, t_id)?;
    let t_mk_term = empty_const(session, t_mk)?;
    let pbox_t = empty_const(session, pbox_id)?;
    let pbox_mk = empty_const(session, pbox_mk_id)?;
    let pbox_tree = push_node(session, ExportNode::App(pbox_t, t_term))?;
    let ctor_ty = base_pis(session, &[pad_ty, pbox_tree], t_term)?;

    let b0 = push_node(session, ExportNode::BVar(0))?;
    let b1 = push_node(session, ExportNode::BVar(1))?;
    let b2 = push_node(session, ExportNode::BVar(2))?;
    let b3 = push_node(session, ExportNode::BVar(3))?;
    let b4 = push_node(session, ExportNode::BVar(4))?;

    let m1_ty = push_node(session, ExportNode::Forall(t_term, prop))?;
    let m2_ty = push_node(session, ExportNode::Forall(pbox_tree, prop))?;

    let ih1_ty = push_node(session, ExportNode::App(b2, b0))?;
    let t_mk_b2 = push_node(session, ExportNode::App(t_mk_term, b2))?;
    let mk_call = push_node(session, ExportNode::App(t_mk_b2, b1))?;
    let h1_ret = push_node(session, ExportNode::App(b4, mk_call))?;
    let h1_ty = base_pis(session, &[pad_ty, pbox_tree, ih1_ty], h1_ret)?;

    let ih2_ty = push_node(session, ExportNode::App(b3, b0))?;
    let pbox_mk_t = push_node(session, ExportNode::App(pbox_mk, t_term))?;
    let pbox_mk_call = push_node(session, ExportNode::App(pbox_mk_t, b1))?;
    let h2_ret = push_node(session, ExportNode::App(b3, pbox_mk_call))?;
    let h2_ty = base_pis(session, &[t_term, ih2_ty], h2_ret)?;

    let maj1_body = push_node(session, ExportNode::App(b4, b0))?;
    let maj1 = push_node(session, ExportNode::Forall(t_term, maj1_body))?;
    let maj2_body = push_node(session, ExportNode::App(b3, b0))?;
    let maj2 = push_node(session, ExportNode::Forall(pbox_tree, maj2_body))?;

    let tree_rec_ty = base_pis(session, &[m1_ty, m2_ty, h1_ty, h2_ty], maj1)?;
    let box_rec_ty = base_pis(session, &[m1_ty, m2_ty, h1_ty, h2_ty], maj2)?;
    Ok(Block {
        types: vec![TypeDecl {
            nested: 1,
            ..prop_type_decl(t_id, prop, vec![t_id], vec![t_mk])
        }],
        ctors: vec![prop_ctor_decl(t_mk, t_id, 0, 2, ctor_ty)],
        recs: vec![
            prop_rec_decl(t_rec, vec![t_id], 2, 2, tree_rec_ty),
            prop_rec_decl(t_rec1, vec![t_id], 2, 2, box_rec_ty),
        ],
    })
}

fn base_valid_mutual_block(session: &mut Session, pad_ty: ExportId) -> Made<Block> {
    let e_id = intern_name(session, "Even")?;
    let e_z = intern_name(session, "Even.z")?;
    let e_s = intern_name(session, "Even.s")?;
    let e_rec = intern_name(session, "Even.rec")?;
    let o_id = intern_name(session, "Odd")?;
    let o_s = intern_name(session, "Odd.s")?;
    let o_rec = intern_name(session, "Odd.rec")?;
    let l0 = zero_level(session)?;
    let prop = push_node(session, ExportNode::Sort(l0))?;
    let e_t = empty_const(session, e_id)?;
    let even_zero_term = empty_const(session, e_z)?;
    let even_succ_term = empty_const(session, e_s)?;
    let o_t = empty_const(session, o_id)?;
    let o_s_t = empty_const(session, o_s)?;
    let b0 = push_node(session, ExportNode::BVar(0))?;
    let b1 = push_node(session, ExportNode::BVar(1))?;
    let b2 = push_node(session, ExportNode::BVar(2))?;
    let b3 = push_node(session, ExportNode::BVar(3))?;
    let b4 = push_node(session, ExportNode::BVar(4))?;
    let b5 = push_node(session, ExportNode::BVar(5))?;

    let m1_ty = push_node(session, ExportNode::Forall(e_t, prop))?;
    let m2_ty = push_node(session, ExportNode::Forall(o_t, prop))?;
    let h1_ty = push_node(session, ExportNode::App(b1, even_zero_term))?;
    let h2_ih = push_node(session, ExportNode::App(b3, b0))?;
    let es_b2 = push_node(session, ExportNode::App(even_succ_term, b2))?;
    let es_call = push_node(session, ExportNode::App(es_b2, b1))?;
    let h2_ret = push_node(session, ExportNode::App(b5, es_call))?;
    let h2_ty = base_pis(session, &[pad_ty, o_t, h2_ih], h2_ret)?;
    let h3_ih = push_node(session, ExportNode::App(b4, b0))?;
    let os_call = push_node(session, ExportNode::App(o_s_t, b1))?;
    let h3_ret = push_node(session, ExportNode::App(b4, os_call))?;
    let h3_ty = base_pis(session, &[e_t, h3_ih], h3_ret)?;
    let even_maj_body = push_node(session, ExportNode::App(b5, b0))?;
    let maj_e = push_node(session, ExportNode::Forall(e_t, even_maj_body))?;
    let odd_maj_body = push_node(session, ExportNode::App(b4, b0))?;
    let maj_o = push_node(session, ExportNode::Forall(o_t, odd_maj_body))?;

    let e_rec_ty = base_pis(session, &[m1_ty, m2_ty, h1_ty, h2_ty, h3_ty], maj_e)?;
    let o_rec_ty = base_pis(session, &[m1_ty, m2_ty, h1_ty, h2_ty, h3_ty], maj_o)?;
    let es_ty = base_pis(session, &[pad_ty, o_t], e_t)?;
    let os_ty = push_node(session, ExportNode::Forall(e_t, o_t))?;
    let all = vec![e_id, o_id];
    Ok(Block {
        types: vec![
            prop_type_decl(e_id, prop, all.clone(), vec![e_z, e_s]),
            prop_type_decl(o_id, prop, all.clone(), vec![o_s]),
        ],
        ctors: vec![
            prop_ctor_decl(e_z, e_id, 0, 0, e_t),
            prop_ctor_decl(e_s, e_id, 1, 2, es_ty),
            prop_ctor_decl(o_s, o_id, 0, 1, os_ty),
        ],
        recs: vec![
            prop_rec_decl(e_rec, all.clone(), 2, 3, e_rec_ty),
            prop_rec_decl(o_rec, all, 2, 3, o_rec_ty),
        ],
    })
}

fn base_phantom_nested_block(session: &mut Session, skipped_dom: ExportId) -> Made<Block> {
    let t_id = intern_name(session, "T")?;
    let t_mk = intern_name(session, "T.mk")?;
    let t_rec = intern_name(session, "T.rec")?;
    let t_rec1 = intern_name(session, "T.rec_1")?;
    let p_id = intern_name(session, "P")?;
    let l0 = zero_level(session)?;
    let prop = push_node(session, ExportNode::Sort(l0))?;
    let t_term = empty_const(session, t_id)?;
    let t_mk_term = empty_const(session, t_mk)?;
    let p_t = empty_const(session, p_id)?;
    let arrow_t = push_node(session, ExportNode::Forall(skipped_dom, t_term))?;
    let p_arrow_t = push_node(session, ExportNode::App(p_t, arrow_t))?;
    let ctor_ty = push_node(session, ExportNode::Forall(p_arrow_t, t_term))?;

    let b0 = push_node(session, ExportNode::BVar(0))?;
    let b1 = push_node(session, ExportNode::BVar(1))?;
    let b2 = push_node(session, ExportNode::BVar(2))?;
    let b3 = push_node(session, ExportNode::BVar(3))?;

    let m1_ty = push_node(session, ExportNode::Forall(t_term, prop))?;
    let m2_ty = push_node(session, ExportNode::Forall(p_arrow_t, prop))?;

    let ih1_ty = push_node(session, ExportNode::App(b1, b0))?;
    let mk_call = push_node(session, ExportNode::App(t_mk_term, b1))?;
    let h1_ret = push_node(session, ExportNode::App(b3, mk_call))?;
    let h1_ty = base_pis(session, &[p_arrow_t, ih1_ty], h1_ret)?;

    let maj1_body = push_node(session, ExportNode::App(b3, b0))?;
    let maj1 = push_node(session, ExportNode::Forall(t_term, maj1_body))?;
    let maj2_body = push_node(session, ExportNode::App(b2, b0))?;
    let maj2 = push_node(session, ExportNode::Forall(p_arrow_t, maj2_body))?;

    let t_rec_ty = base_pis(session, &[m1_ty, m2_ty, h1_ty], maj1)?;
    let p_rec_ty = base_pis(session, &[m1_ty, m2_ty, h1_ty], maj2)?;
    Ok(Block {
        types: vec![TypeDecl {
            nested: 1,
            ..prop_type_decl(t_id, prop, vec![t_id], vec![t_mk])
        }],
        ctors: vec![prop_ctor_decl(t_mk, t_id, 0, 1, ctor_ty)],
        recs: vec![
            prop_rec_decl(t_rec, vec![t_id], 2, 1, t_rec_ty),
            prop_rec_decl(t_rec1, vec![t_id], 2, 1, p_rec_ty),
        ],
    })
}

fn phantom_p_script() -> Made<Script> {
    let mut script = Script::parse(
        "(data P () 1 0 0 - (-> Prop Prop)\n\
         ()\n\
         ((P.rec () n 1 0 ((X Prop) (m (-> (P X) Prop)))\n\
         (! (t (P X)) (m t))\n\
         ())))\n",
    )?;
    set_v320_flags(&mut script, "P", v320_prop_flags());
    Ok(script)
}

#[test]
fn phantom_nested_param_preserves_lifo_short_circuit_step_budget() -> Made<()> {
    for (switches, max_steps) in [(Switches::ALL, 255_u64), (Switches::NONE, 307_u64)] {
        let script = phantom_p_script()?;
        let limits = Limits {
            max_steps: DEEP_LIMITS.max_steps,
            max_depth: 1 << 15,
            max_nodes: 1 << 21,
        };
        let setup = Setup {
            switches,
            limits,
            v320: true,
            resets: false,
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let l0 = zero_level(&mut session)?;
        let prop_e = push_node(&mut session, ExportNode::Sort(l0))?;
        let prop_to_prop = push_node(&mut session, ExportNode::Forall(prop_e, prop_e))?;
        let block = base_phantom_nested_block(&mut session, prop_to_prop)?;
        let mut out = Ok(0_u64);
        session
            .checker
            .inside(&mut session.own.store, |core| {
                core.limits = limits;
                core.ceiling = limits.max_steps;
                let before_vars = core.heap.vars_len();
                out = admit_family(core, &block).map(|_| core.steps);
                assert_eq!(core.heap.vars_len(), before_vars);
            })
            .map_err(|e| format!("{e:?}"))?;
        let steps =
            out.map_err(|code| format!("switches={switches:?} max_steps={max_steps}: {code:?}"))?;
        assert!(
            steps <= max_steps,
            "switches={switches:?} steps={steps} > max_steps={max_steps}"
        );
    }

    let script = phantom_p_script()?;
    let mut session = Session::open(&script, DEEP_V320).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let _ = intern_name(&mut session, "T")?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                core.limits = DEEP_LIMITS;
                core.ceiling = DEEP_LIMITS.max_steps;
                let (_, p_term) = mk_const(core, "P")?;
                let (t_id, t_term) = mk_const(core, "T")?;
                let prop = core.make(Node::Sort(core.levels.zero()))?;

                for depth in [1_usize, 16, 128, 512] {
                    let mut skipped = prop;
                    for _ in 0..depth {
                        skipped = core.make(Node::Pi(skipped, prop))?;
                    }
                    let arrow = core.make(Node::Pi(skipped, t_term))?;
                    let p_arrow = core.app(p_term, arrow)?;
                    core.steps = 0;
                    assert!(mentions_cached(
                        core,
                        p_arrow,
                        &[t_id],
                        &mut BTreeMap::new()
                    )?);
                    assert_eq!(core.steps, 3, "App+Pi+T short-circuit depth={depth}");

                    let lam = core.make(Node::Lam(skipped, t_term))?;
                    core.steps = 0;
                    assert!(mentions_cached(core, lam, &[t_id], &mut BTreeMap::new())?);
                    assert_eq!(core.steps, 2, "Lam+T short-circuit depth={depth}");

                    let let_body_hit = core.make(Node::Let(skipped, skipped, t_term))?;
                    core.steps = 0;
                    assert!(mentions_cached(
                        core,
                        let_body_hit,
                        &[t_id],
                        &mut BTreeMap::new()
                    )?);
                    assert_eq!(core.steps, 2, "Let+body short-circuit depth={depth}");

                    let let_val_hit = core.make(Node::Let(skipped, t_term, prop))?;
                    core.steps = 0;
                    assert!(mentions_cached(
                        core,
                        let_val_hit,
                        &[t_id],
                        &mut BTreeMap::new()
                    )?);
                    assert_eq!(core.steps, 3, "Let+body+val short-circuit depth={depth}");
                }
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

#[test]
fn valid_nested_and_mutual_inductives_with_deep_box_fields_succeed() -> Made<()> {
    let script = box_prop_v320_script()?;
    let mut session = Session::open(&script, DEEP_V320).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let box_id = intern_name(&mut session, "Box")?;
    let box_e = empty_const(&mut session, box_id)?;
    let l0 = zero_level(&mut session)?;
    let prop_e = push_node(&mut session, ExportNode::Sort(l0))?;
    let pad_e = base_chain(&mut session, box_e, prop_e, 64)?;
    let tree = base_valid_nested_tree_block(&mut session, pad_e)?;
    let mutual = base_valid_mutual_block(&mut session, pad_e)?;

    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let before_vars = core.heap.vars_len();
            core.own.clear();
            let tree_res = admit_family(core, &tree);
            assert_eq!(core.heap.vars_len(), before_vars);
            for (slots, unique) in [(None, true), (Some(true), false), (Some(false), true)] {
                if let Some(slots) = slots {
                    begin(core, slots);
                }
                let prop = core.levels.zero();
                let local = core.sort(prop).and_then(|ty| core.open_with(&[], ty));
                let level = local.map(|at| core.heap.level(at).is_unique());
                assert_eq!(level, Ok(unique), "{slots:?}");
            }
            core.own.clear();
            let mut_res = admit_family(core, &mutual);
            assert_eq!(core.heap.vars_len(), before_vars);
            out = tree_res.and(mut_res).map(|_| ());
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
