mod box_chain_test;
mod mentions_dag_test;
mod negative_controls_test;
mod nested_and_mutual_test;

use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::decl::Header;
use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup, Store};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::{Block, CtorDecl, RecDecl, TypeDecl};
use crate::env::{Declaration, InductiveFlags};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, LevelId, NameId};
use crate::limits::Limits;

const DEEP_LIMITS: Limits = Limits {
    max_steps: 4_000_000,
    max_depth: 1 << 15,
    max_nodes: 1 << 21,
};

const DEEP_V320: Setup = Setup {
    switches: Switches::ALL,
    limits: DEEP_LIMITS,
    v320: true,
    resets: false,
};

fn set_v320_flags(script: &mut Script, name: &str, new_flags: InductiveFlags) {
    for item in &mut script.items {
        for decl in item {
            if let Declaration::Inductive { header, flags, .. } = decl
                && header.name == name
            {
                *flags = new_flags;
            }
        }
    }
}

const fn v320_prop_flags() -> InductiveFlags {
    InductiveFlags::V320 {
        is_impredicative: true,
        is_k: false,
        has_projections: false,
        has_eta: false,
        has_large_elim: false,
    }
}

const fn v320_box_flags() -> InductiveFlags {
    InductiveFlags::V320 {
        is_impredicative: false,
        is_k: false,
        has_projections: true,
        has_eta: true,
        has_large_elim: true,
    }
}

fn box_v320_script() -> Made<Script> {
    let mut script = Script::parse(
        "(axiom Wrap () (-> Type Type))\n\
         (data Box () 1 0 0 - (-> Type Type)\n\
         ((Box.mk 1 (! (X Type) (x X) (Box X))))\n\
         ((Box.rec (u) n 1 1 ((X Type) (m (-> (Box X) (S u))) (h (! (x X) (m (Box.mk X x)))))\n\
         (! (t (Box X)) (m t))\n\
         ((Box.mk 1 (\\ (x X) (h x)))))))\n",
    )?;
    set_v320_flags(&mut script, "Box", v320_box_flags());
    Ok(script)
}

fn box_prop_v320_script() -> Made<Script> {
    let mut script = Script::parse(
        "(axiom Wrap () (-> Type Type))\n\
         (axiom WrapP () (-> Prop Prop))\n\
         (data Box () 1 0 0 - (-> Type Type)\n\
         ((Box.mk 1 (! (X Type) (x X) (Box X))))\n\
         ((Box.rec (u) n 1 1 ((X Type) (m (-> (Box X) (S u))) (h (! (x X) (m (Box.mk X x)))))\n\
         (! (t (Box X)) (m t))\n\
         ((Box.mk 1 (\\ (x X) (h x)))))))\n\
         (data PBox () 1 0 0 - (-> Prop Prop)\n\
         ((PBox.mk 1 (! (X Prop) (x X) (PBox X))))\n\
         ((PBox.rec () n 1 1 ((X Prop) (m (-> (PBox X) Prop)) (h (! (x X) (m (PBox.mk X x)))))\n\
         (! (t (PBox X)) (m t))\n\
         ())))\n",
    )?;
    set_v320_flags(&mut script, "Box", v320_box_flags());
    set_v320_flags(&mut script, "PBox", v320_prop_flags());
    Ok(script)
}

fn mk_const(core: &mut Core<'_>, name: &str) -> Res<(NameId, TermId)> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let term = core.make(Node::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, term))
}

fn intern_name(session: &mut Session, name: &str) -> Made<NameId> {
    session
        .own
        .store
        .intern_name(name)
        .ok_or_else(|| format!("failed to intern {name}"))
}

fn push_node(session: &mut Session, node: ExportNode) -> Made<ExportId> {
    session
        .own
        .store
        .push(node)
        .ok_or_else(|| "failed to push export node".into())
}

fn base_term(id: ExportId) -> TermId {
    TermId(id.0)
}

fn empty_const(session: &mut Session, name: NameId) -> Made<ExportId> {
    let empty = session
        .own
        .store
        .intern_levels(&[])
        .ok_or_else(|| String::from("failed to intern empty levels"))?;
    push_node(session, ExportNode::Const(name, empty))
}

fn zero_level(session: &mut Session) -> Made<LevelId> {
    session
        .own
        .store
        .push_level(Level::Zero)
        .ok_or_else(|| "failed to push zero level".into())
}

fn base_chain(
    session: &mut Session,
    wrapper: ExportId,
    inner: ExportId,
    depth: usize,
) -> Made<ExportId> {
    let mut cur = inner;
    for _ in 0..depth {
        cur = push_node(session, ExportNode::App(wrapper, cur))?;
    }
    Ok(cur)
}

fn base_pis(session: &mut Session, doms: &[ExportId], mut body: ExportId) -> Made<ExportId> {
    for &dom in doms.iter().rev() {
        body = push_node(session, ExportNode::Forall(dom, body))?;
    }
    Ok(body)
}

fn base_holder_block(
    session: &mut Session,
    holder_name: &str,
    ctor_name: &str,
    rec_name: &str,
    field_ty: ExportId,
    nested: u32,
    recursive: bool,
) -> Made<Block> {
    let h_id = intern_name(session, holder_name)?;
    let mk_id = intern_name(session, ctor_name)?;
    let rec_id = intern_name(session, rec_name)?;
    let l0 = zero_level(session)?;
    let prop = push_node(session, ExportNode::Sort(l0))?;
    let h_term = empty_const(session, h_id)?;
    let mk_term = empty_const(session, mk_id)?;
    let ctor_ty = push_node(session, ExportNode::Forall(field_ty, h_term))?;
    let b0 = push_node(session, ExportNode::BVar(0))?;
    let b1 = push_node(session, ExportNode::BVar(1))?;
    let b2 = push_node(session, ExportNode::BVar(2))?;
    let m_ty = push_node(session, ExportNode::Forall(h_term, prop))?;
    let mk_b0 = push_node(session, ExportNode::App(mk_term, b0))?;
    let minor_body = push_node(session, ExportNode::App(b1, mk_b0))?;
    let minor_ty = push_node(session, ExportNode::Forall(field_ty, minor_body))?;
    let major_body = push_node(session, ExportNode::App(b2, b0))?;
    let major_ty = push_node(session, ExportNode::Forall(h_term, major_body))?;
    let rec_ty = base_pis(session, &[m_ty, minor_ty], major_ty)?;
    Ok(Block {
        types: vec![TypeDecl {
            header: Header {
                name: h_id,
                params: Vec::new(),
                ty: base_term(prop),
            },
            params: 0,
            indices: 0,
            nested,
            all: vec![h_id],
            ctors: vec![mk_id],
            recursive,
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
                ty: base_term(rec_ty),
            },
            all: vec![h_id],
            params: 0,
            indices: 0,
            motives: 1,
            minors: 1,
            rules: Vec::new(),
            k: false,
        }],
    })
}

fn prop_type_decl(name: NameId, ty: ExportId, all: Vec<NameId>, ctors: Vec<NameId>) -> TypeDecl {
    TypeDecl {
        header: Header {
            name,
            params: Vec::new(),
            ty: base_term(ty),
        },
        params: 0,
        indices: 0,
        nested: 0,
        all,
        ctors,
        recursive: true,
        reflexive: false,
        flags: v320_prop_flags(),
    }
}

fn prop_ctor_decl(name: NameId, induct: NameId, cidx: u32, fields: u32, ty: ExportId) -> CtorDecl {
    CtorDecl {
        header: Header {
            name,
            params: Vec::new(),
            ty: base_term(ty),
        },
        induct,
        cidx,
        params: 0,
        fields,
    }
}

fn prop_rec_decl(
    name: NameId,
    all: Vec<NameId>,
    motives: u32,
    minors: u32,
    ty: ExportId,
) -> RecDecl {
    RecDecl {
        header: Header {
            name,
            params: Vec::new(),
            ty: base_term(ty),
        },
        all,
        params: 0,
        indices: 0,
        motives,
        minors,
        rules: Vec::new(),
        k: false,
    }
}
