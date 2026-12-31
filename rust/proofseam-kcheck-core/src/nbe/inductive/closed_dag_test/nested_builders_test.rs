use alloc::string::String;

use super::super::super::decl::Header;
use super::super::super::model::script::{Made, Session};
use super::super::super::term::TermId;
use super::super::{Block, CtorDecl, RecDecl, TypeDecl};
use super::{intern_name, push_level, push_node, push_shared_closed_type_dag};
use crate::env::InductiveFlags;
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};

#[derive(Clone, Copy)]
pub(super) struct NestedSpec {
    pub(super) u_id: NameId,
    pub(super) box_name: NameId,
    pub(super) box_ctor: NameId,
    pub(super) pad_count: usize,
    pub(super) pad_depth: usize,
    pub(super) non_positive: bool,
    pub(super) bad_universe: bool,
}

fn wrap_foralls(session: &mut Session, doms: &[ExportId], mut body: ExportId) -> Made<ExportId> {
    for &dom in doms.iter().rev() {
        body = push_node(session, ExportNode::Forall(dom, body))?;
    }
    Ok(body)
}

fn wrap_lams(session: &mut Session, doms: &[ExportId], mut body: ExportId) -> Made<ExportId> {
    for &dom in doms.iter().rev() {
        body = push_node(session, ExportNode::Lam(dom, body))?;
    }
    Ok(body)
}

struct RecParts {
    prefix: [ExportId; 5],
    rec0_c: ExportId,
    rec1_c: ExportId,
    box_tree: ExportId,
    rec_arg: ExportId,
    tree_c: ExportId,
    leaf_rhs: ExportId,
    node_rhs: ExportId,
    mk_rhs: ExportId,
}

struct RecCtx<'a> {
    spec: NestedSpec,
    tree_c: ExportId,
    leaf_c: ExportId,
    node_c: ExportId,
    box_c: ExportId,
    box_mk_c: ExportId,
    sort_w: ExportId,
    pad_doms: &'a [ExportId],
    rec0_c: ExportId,
    rec1_c: ExportId,
}

fn build_rec_parts(session: &mut Session, ctx: &RecCtx<'_>) -> Made<RecParts> {
    let spec = ctx.spec;
    let tree_c = ctx.tree_c;
    let leaf_c = ctx.leaf_c;
    let node_c = ctx.node_c;
    let box_c = ctx.box_c;
    let box_mk_c = ctx.box_mk_c;
    let sort_w = ctx.sort_w;
    let pad_doms = ctx.pad_doms;
    let rec0_c = ctx.rec0_c;
    let rec1_c = ctx.rec1_c;
    let rec_arg = if spec.non_positive {
        let lu = push_level(session, Level::Param(spec.u_id))?;
        let lu1 = push_level(session, Level::Succ(lu))?;
        let sort_u = push_node(session, ExportNode::Sort(lu1))?;
        push_node(session, ExportNode::Forall(tree_c, sort_u))?
    } else {
        tree_c
    };
    let box_tree = push_node(session, ExportNode::App(box_c, rec_arg))?;
    let b0 = push_node(session, ExportNode::BVar(0))?;
    let b1 = push_node(session, ExportNode::BVar(1))?;
    let b2 = push_node(session, ExportNode::BVar(2))?;
    let b4 = push_node(session, ExportNode::BVar(4))?;
    let m0_ty = push_node(session, ExportNode::Forall(tree_c, sort_w))?;
    let m1_ty = push_node(session, ExportNode::Forall(box_tree, sort_w))?;
    let h_leaf_ty = push_node(session, ExportNode::App(b1, leaf_c))?;
    let mut node_app = node_c;
    for at in (1..=spec.pad_count.saturating_add(1)).rev() {
        let bv = push_node(session, ExportNode::BVar(u32::try_from(at).unwrap_or(0)))?;
        node_app = push_node(session, ExportNode::App(node_app, bv))?;
    }
    let m0_pos = u32::try_from(spec.pad_count.saturating_add(4)).unwrap_or(0);
    let m1_pos = u32::try_from(spec.pad_count.saturating_add(2)).unwrap_or(0);
    let m0_bv = push_node(session, ExportNode::BVar(m0_pos))?;
    let h_node_ret = push_node(session, ExportNode::App(m0_bv, node_app))?;
    let m1_bv = push_node(session, ExportNode::BVar(m1_pos))?;
    let ih_ty = push_node(session, ExportNode::App(m1_bv, b0))?;
    let h_node_tail = push_node(session, ExportNode::Forall(ih_ty, h_node_ret))?;
    let h_node_tail = push_node(session, ExportNode::Forall(box_tree, h_node_tail))?;
    let h_node_ty = wrap_foralls(session, pad_doms, h_node_tail)?;
    let mk_partial = push_node(session, ExportNode::App(box_mk_c, rec_arg))?;
    let mk_app = push_node(session, ExportNode::App(mk_partial, b1))?;
    let m1_mk = push_node(session, ExportNode::App(b4, mk_app))?;
    let ih_mk_ty = push_node(session, ExportNode::App(b4, b0))?;
    let h_mk_inner = push_node(session, ExportNode::Forall(ih_mk_ty, m1_mk))?;
    let h_mk_body = push_node(session, ExportNode::Forall(rec_arg, h_mk_inner))?;
    let prefix = [m0_ty, m1_ty, h_leaf_ty, h_node_ty, h_mk_body];
    let leaf_rhs = wrap_lams(session, &prefix, b2)?;
    let mut applied = push_node(
        session,
        ExportNode::BVar(u32::try_from(spec.pad_count.saturating_add(2)).unwrap_or(0)),
    )?;
    for off in (0..spec.pad_count.saturating_add(1)).rev() {
        let bv = push_node(session, ExportNode::BVar(u32::try_from(off).unwrap_or(0)))?;
        applied = push_node(session, ExportNode::App(applied, bv))?;
    }
    let mut rec1_node = rec1_c;
    for off in (0..5_u32).rev() {
        let shift = u32::try_from(spec.pad_count.saturating_add(1)).unwrap_or(0);
        let bv = push_node(session, ExportNode::BVar(off.saturating_add(shift)))?;
        rec1_node = push_node(session, ExportNode::App(rec1_node, bv))?;
    }
    let ih_node = push_node(session, ExportNode::App(rec1_node, b0))?;
    let node_body = push_node(session, ExportNode::App(applied, ih_node))?;
    let node_body = push_node(session, ExportNode::Lam(box_tree, node_body))?;
    let node_inner = wrap_lams(session, pad_doms, node_body)?;
    let node_rhs = wrap_lams(session, &prefix, node_inner)?;
    let mut rec0_mk = rec0_c;
    for off in (0..5_u32).rev() {
        let bv = push_node(session, ExportNode::BVar(off.saturating_add(1)))?;
        rec0_mk = push_node(session, ExportNode::App(rec0_mk, bv))?;
    }
    let mk_head = push_node(session, ExportNode::App(b1, b0))?;
    let mk_ih = push_node(session, ExportNode::App(rec0_mk, b0))?;
    let mk_rhs_core = push_node(session, ExportNode::App(mk_head, mk_ih))?;
    let mk_inner = push_node(session, ExportNode::Lam(rec_arg, mk_rhs_core))?;
    let mk_rhs = wrap_lams(session, &prefix, mk_inner)?;
    Ok(RecParts {
        prefix,
        rec0_c,
        rec1_c,
        box_tree,
        rec_arg,
        tree_c,
        leaf_rhs,
        node_rhs,
        mk_rhs,
    })
}

#[derive(Clone, Copy)]
struct BlockNames {
    u_id: NameId,
    l_w: NameId,
    tree_name: NameId,
    leaf_name: NameId,
    node_name: NameId,
    rec0_name: NameId,
    rec1_name: NameId,
    box_ctor: NameId,
    field_count: u32,
}

#[derive(Clone, Copy)]
struct BlockTerms {
    sort_u: ExportId,
    tree_c: ExportId,
    node_ty: ExportId,
    rec0_ty: ExportId,
    rec1_ty: ExportId,
    leaf_rhs: ExportId,
    node_rhs: ExportId,
    mk_rhs: ExportId,
}

fn assemble_block(names: BlockNames, terms: BlockTerms) -> Block {
    let flags = InductiveFlags::V320 {
        is_impredicative: false,
        is_k: false,
        has_projections: false,
        has_eta: false,
        has_large_elim: true,
    };
    let base_term = |id: ExportId| TermId(id.0);
    Block {
        types: alloc::vec![TypeDecl {
            header: Header {
                name: names.tree_name,
                params: alloc::vec![names.u_id],
                ty: base_term(terms.sort_u),
            },
            params: 0,
            indices: 0,
            nested: 1,
            all: alloc::vec![names.tree_name],
            ctors: alloc::vec![names.leaf_name, names.node_name],
            recursive: true,
            reflexive: false,
            flags,
        }],
        ctors: alloc::vec![
            CtorDecl {
                header: Header {
                    name: names.leaf_name,
                    params: alloc::vec![names.u_id],
                    ty: base_term(terms.tree_c),
                },
                induct: names.tree_name,
                cidx: 0,
                params: 0,
                fields: 0,
            },
            CtorDecl {
                header: Header {
                    name: names.node_name,
                    params: alloc::vec![names.u_id],
                    ty: base_term(terms.node_ty),
                },
                induct: names.tree_name,
                cidx: 1,
                params: 0,
                fields: names.field_count,
            },
        ],
        recs: alloc::vec![
            RecDecl {
                header: Header {
                    name: names.rec0_name,
                    params: alloc::vec![names.l_w, names.u_id],
                    ty: base_term(terms.rec0_ty),
                },
                all: alloc::vec![names.tree_name],
                params: 0,
                indices: 0,
                motives: 2,
                minors: 3,
                rules: alloc::vec![
                    super::super::RuleDecl {
                        ctor: names.leaf_name,
                        fields: 0,
                        rhs: base_term(terms.leaf_rhs),
                    },
                    super::super::RuleDecl {
                        ctor: names.node_name,
                        fields: names.field_count,
                        rhs: base_term(terms.node_rhs),
                    },
                ],
                k: false,
            },
            RecDecl {
                header: Header {
                    name: names.rec1_name,
                    params: alloc::vec![names.l_w, names.u_id],
                    ty: base_term(terms.rec1_ty),
                },
                all: alloc::vec![names.tree_name],
                params: 0,
                indices: 0,
                motives: 2,
                minors: 3,
                rules: alloc::vec![super::super::RuleDecl {
                    ctor: names.box_ctor,
                    fields: 1,
                    rhs: base_term(terms.mk_rhs),
                }],
                k: false,
            },
        ],
    }
}

pub(super) fn build_poly_nested_block(session: &mut Session, spec: NestedSpec) -> Made<Block> {
    let l_u = push_level(session, Level::Param(spec.u_id))?;
    let l_u1 = push_level(session, Level::Succ(l_u))?;
    let l_w = intern_name(session, "w")?;
    let l_w_id = push_level(session, Level::Param(l_w))?;
    let tree_name = intern_name(session, "Tree")?;
    let leaf_name = intern_name(session, "Tree.leaf")?;
    let node_name = intern_name(session, "Tree.node")?;
    let rec0_name = intern_name(session, "Tree.rec")?;
    let rec1_name = intern_name(session, "Tree.rec_1")?;
    let sort_u = push_node(session, ExportNode::Sort(l_u1))?;
    let sort_w = push_node(session, ExportNode::Sort(l_w_id))?;
    let u_list = session
        .own
        .store
        .intern_levels(&[l_u])
        .ok_or_else(|| String::from("u list"))?;
    let box_levels = if spec.bad_universe {
        session
            .own
            .store
            .intern_levels(&[l_u1])
            .ok_or_else(|| String::from("box bad levels"))?
    } else {
        u_list
    };
    let rec_levels = session
        .own
        .store
        .intern_levels(&[l_w_id, l_u])
        .ok_or_else(|| String::from("rec levels"))?;
    let tree_c = push_node(session, ExportNode::Const(tree_name, u_list))?;
    let leaf_c = push_node(session, ExportNode::Const(leaf_name, u_list))?;
    let node_c = push_node(session, ExportNode::Const(node_name, u_list))?;
    let box_c = push_node(session, ExportNode::Const(spec.box_name, box_levels))?;
    let box_mk_c = push_node(session, ExportNode::Const(spec.box_ctor, box_levels))?;
    let rec0_c = push_node(session, ExportNode::Const(rec0_name, rec_levels))?;
    let rec1_c = push_node(session, ExportNode::Const(rec1_name, rec_levels))?;
    let shared_pad = push_shared_closed_type_dag(session, l_u, l_u1, spec.pad_depth)?;
    let pad_doms = alloc::vec![shared_pad; spec.pad_count];
    let ctx = RecCtx {
        spec,
        tree_c,
        leaf_c,
        node_c,
        box_c,
        box_mk_c,
        sort_w,
        pad_doms: &pad_doms,
        rec0_c,
        rec1_c,
    };
    let parts = build_rec_parts(session, &ctx)?;
    let _ = (parts.rec0_c, parts.rec1_c, parts.rec_arg);
    let node_tail = push_node(session, ExportNode::Forall(parts.box_tree, parts.tree_c))?;
    let node_ty = wrap_foralls(session, &pad_doms, node_tail)?;
    let b0 = push_node(session, ExportNode::BVar(0))?;
    let b4 = push_node(session, ExportNode::BVar(4))?;
    let b5 = push_node(session, ExportNode::BVar(5))?;
    let rec0_body = push_node(session, ExportNode::App(b5, b0))?;
    let rec0_tail = push_node(session, ExportNode::Forall(parts.tree_c, rec0_body))?;
    let rec1_body = push_node(session, ExportNode::App(b4, b0))?;
    let rec1_tail = push_node(session, ExportNode::Forall(parts.box_tree, rec1_body))?;
    let rec0_ty = wrap_foralls(session, &parts.prefix, rec0_tail)?;
    let rec1_ty = wrap_foralls(session, &parts.prefix, rec1_tail)?;
    Ok(assemble_block(
        BlockNames {
            u_id: spec.u_id,
            l_w,
            tree_name,
            leaf_name,
            node_name,
            rec0_name,
            rec1_name,
            box_ctor: spec.box_ctor,
            field_count: u32::try_from(spec.pad_count.saturating_add(1)).unwrap_or(0),
        },
        BlockTerms {
            sort_u,
            tree_c: parts.tree_c,
            node_ty,
            rec0_ty,
            rec1_ty,
            leaf_rhs: parts.leaf_rhs,
            node_rhs: parts.node_rhs,
            mk_rhs: parts.mk_rhs,
        },
    ))
}
