use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::super::decl::Header;
use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{Made, Session};
use super::super::{Block, CtorDecl, Reason, RecDecl, TypeDecl, admit_family};
use super::{
    DEEP_V320, base_chain, base_holder_block, base_term, box_prop_v320_script, empty_const,
    intern_name, prop_ctor_decl, prop_rec_decl, prop_type_decl, push_node, v320_prop_flags,
    zero_level,
};
use crate::expr::ExportNode;

fn base_indexed_holder_block(session: &mut Session) -> Made<Block> {
    let h_id = intern_name(session, "IdxH")?;
    let mk_id = intern_name(session, "IdxH.mk")?;
    let rec_id = intern_name(session, "IdxH.rec")?;
    let l0 = zero_level(session)?;
    let prop = push_node(session, ExportNode::Sort(l0))?;
    let h_term = empty_const(session, h_id)?;
    let b0 = push_node(session, ExportNode::BVar(0))?;
    let ty = push_node(session, ExportNode::Forall(prop, prop))?;
    let h_b0 = push_node(session, ExportNode::App(h_term, b0))?;
    let h_h_b0 = push_node(session, ExportNode::App(h_term, h_b0))?;
    let ctor_ty = push_node(session, ExportNode::Forall(prop, h_h_b0))?;
    Ok(Block {
        types: vec![TypeDecl {
            header: Header {
                name: h_id,
                params: Vec::new(),
                ty: base_term(ty),
            },
            params: 0,
            indices: 1,
            nested: 0,
            all: vec![h_id],
            ctors: vec![mk_id],
            recursive: false,
            reflexive: false,
            flags: v320_prop_flags(),
        }],
        ctors: vec![CtorDecl {
            header: Header {
                name: mk_id,
                params: Vec::new(),
                ty: base_term(ctor_ty),
            },
            induct: h_id,
            cidx: 0,
            params: 0,
            fields: 1,
        }],
        recs: vec![RecDecl {
            header: Header {
                name: rec_id,
                params: Vec::new(),
                ty: base_term(prop),
            },
            all: vec![h_id],
            params: 0,
            indices: 1,
            motives: 1,
            minors: 1,
            rules: Vec::new(),
            k: false,
        }],
    })
}

fn base_mutual_nonpos_block(session: &mut Session) -> Made<Block> {
    let m1 = intern_name(session, "M1")?;
    let m1_mk = intern_name(session, "M1.mk")?;
    let m1_rec = intern_name(session, "M1.rec")?;
    let m2 = intern_name(session, "M2")?;
    let m2_mk = intern_name(session, "M2.mk")?;
    let m2_rec = intern_name(session, "M2.rec")?;
    let l0 = zero_level(session)?;
    let prop = push_node(session, ExportNode::Sort(l0))?;
    let m1_t = empty_const(session, m1)?;
    let m2_t = empty_const(session, m2)?;
    let neg_m2 = push_node(session, ExportNode::Forall(m2_t, prop))?;
    let c1_ty = push_node(session, ExportNode::Forall(neg_m2, m1_t))?;
    let c2_ty = push_node(session, ExportNode::Forall(m1_t, m2_t))?;
    let all = vec![m1, m2];
    Ok(Block {
        types: vec![
            prop_type_decl(m1, prop, all.clone(), vec![m1_mk]),
            prop_type_decl(m2, prop, all.clone(), vec![m2_mk]),
        ],
        ctors: vec![
            prop_ctor_decl(m1_mk, m1, 0, 1, c1_ty),
            prop_ctor_decl(m2_mk, m2, 0, 1, c2_ty),
        ],
        recs: vec![
            prop_rec_decl(m1_rec, all.clone(), 2, 2, prop),
            prop_rec_decl(m2_rec, all, 2, 2, prop),
        ],
    })
}

fn build_negative_cases(session: &mut Session) -> Made<Vec<(&'static str, Block, Reason)>> {
    let pbox_id = intern_name(session, "PBox")?;
    let wrapp_id = intern_name(session, "WrapP")?;
    let pbox_e = empty_const(session, pbox_id)?;
    let wrapp_e = empty_const(session, wrapp_id)?;
    let l0 = zero_level(session)?;
    let prop_e = push_node(session, ExportNode::Sort(l0))?;
    let h_id = intern_name(session, "Holder")?;
    let h_e = empty_const(session, h_id)?;
    let neg_arrow = push_node(session, ExportNode::Forall(h_e, prop_e))?;
    let b_neg = base_holder_block(
        session,
        "Holder",
        "Holder.mk",
        "Holder.rec",
        neg_arrow,
        0,
        true,
    )?;
    let box_h = base_chain(session, pbox_e, h_e, 64)?;
    let neg_box = push_node(session, ExportNode::Forall(box_h, prop_e))?;
    let mut b_neg_box = base_holder_block(
        session,
        "Holder",
        "Holder.mk",
        "Holder.rec",
        neg_box,
        1,
        true,
    )?;
    let b_neg_box_unexpected = b_neg_box.clone();
    let rec1_id = intern_name(session, "Holder.rec_1")?;
    b_neg_box
        .recs
        .push(prop_rec_decl(rec1_id, vec![h_id], 2, 2, prop_e));
    let wrap_h = push_node(session, ExportNode::App(wrapp_e, h_e))?;
    let b_wrap = base_holder_block(
        session,
        "Holder",
        "Holder.mk",
        "Holder.rec",
        wrap_h,
        0,
        true,
    )?;
    let b_idx = base_indexed_holder_block(session)?;
    let b_mut = base_mutual_nonpos_block(session)?;
    let single_box_h = push_node(session, ExportNode::App(pbox_e, h_e))?;
    let b_unexpected = base_holder_block(
        session,
        "Holder",
        "Holder.mk",
        "Holder.rec",
        single_box_h,
        0,
        true,
    )?;
    Ok(vec![
        (
            "neg_arrow",
            b_neg,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        ),
        (
            "neg_box64_unexpected_rec",
            b_neg_box_unexpected,
            Reason::UnexpectedNestedInductive,
        ),
        (
            "neg_box64",
            b_neg_box,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        ),
        (
            "wrap_unknown",
            b_wrap,
            Reason::NonPositiveOccurrenceUnderUnknownTypeFormer,
        ),
        (
            "neg_index",
            b_idx,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        ),
        (
            "mutual_nonpos",
            b_mut,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        ),
        (
            "unexpected_nested",
            b_unexpected,
            Reason::UnexpectedNestedInductive,
        ),
    ])
}

#[test]
fn negative_controls_assert_exact_inductive_reasons() -> Made<()> {
    let script = box_prop_v320_script()?;
    let mut session = Session::open(&script, DEEP_V320).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let cases = build_negative_cases(&mut session)?;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let before_vars = core.heap.vars_len();
            for (label, block, expected) in &cases {
                core.own.clear();
                assert_eq!(
                    admit_family(core, block).err(),
                    Some(Code::from(Fail::Inductive(*expected))),
                    "{label}"
                );
                assert_eq!(core.heap.vars_len(), before_vars, "{label}");
            }
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(())
}
