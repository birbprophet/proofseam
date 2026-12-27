use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::decl::Header;
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup, Store};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::{Block, CtorDecl, Reason, RecDecl, TypeDecl, admit_family, mentions_cached};
use crate::env::{Declaration, InductiveFlags};
use crate::expr::{ExportId, ExportNode, Literal};
use crate::level::{Level, LevelId, NameId};
use crate::limits::Limits;
use crate::nat::Nat;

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

struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    const fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        let denom = u64::try_from(upper).unwrap_or(1);
        let rem = self.next_u64().checked_rem(denom).unwrap_or(0);
        usize::try_from(rem).unwrap_or(0)
    }
}

fn mentions_ref(core: &mut Core<'_>, root: TermId, names: &[NameId]) -> Res<bool> {
    let mut todo = Vec::from([root]);
    let mut seen = BTreeSet::new();
    while let Some(term) = todo.pop() {
        if !seen.insert(term) {
            continue;
        }
        core.tick()?;
        match core.node(term) {
            Node::Const { name, .. } => {
                if names.contains(&name) {
                    return Ok(true);
                }
            }
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => todo.extend([a, b]),
            Node::Let(a, b, c) => todo.extend([a, b, c]),
            Node::Proj { value, .. } => todo.push(value),
            Node::BVar(_)
            | Node::FVar { .. }
            | Node::Sort(_)
            | Node::Nat(_)
            | Node::Str(_)
            | Node::Bytes(_) => {}
        }
    }
    Ok(false)
}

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

fn base_script() -> Made<Script> {
    let mut script = Script::parse(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom Target1 () Type)\n\
         (axiom Target2 () Type)\n\
         (axiom defaultA () A)\n\
         (axiom Wrap () (-> Type Type))\n\
         (data Box () 1 0 0 - (-> Type Type)\n\
         ((Box.mk 1 (! (X Type) (x X) (Box X))))\n\
         ((Box.rec (u) n 1 1 ((X Type) (m (-> (Box X) (S u))) (h (! (x X) (m (Box.mk X x)))))\n\
         (! (t (Box X)) (m t))\n\
         ((Box.mk 1 (\\ (x X) (h x)))))))\n",
    )?;
    set_v320_flags(&mut script, "Box", v320_box_flags());
    Ok(script)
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

fn build_chain(core: &mut Core<'_>, wrapper: TermId, inner: TermId, depth: usize) -> Res<TermId> {
    let mut cur = inner;
    for _ in 0..depth {
        cur = core.app(wrapper, cur)?;
    }
    Ok(cur)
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

#[derive(Clone, Copy)]
struct DagAtoms {
    t1: TermId,
    t2: TermId,
    a_term: TermId,
    p_term: TermId,
    box_id: NameId,
    box_term: TermId,
    default_a: TermId,
    nat_term: TermId,
    str_term: TermId,
    bytes_term: TermId,
}

fn build_random_dag(
    core: &mut Core<'_>,
    rng: &mut Rng,
    pool_size: usize,
    atoms: DagAtoms,
) -> Res<Vec<TermId>> {
    let DagAtoms {
        t1,
        t2,
        a_term,
        p_term,
        box_id,
        box_term,
        default_a,
        nat_term,
        str_term,
        bytes_term,
    } = atoms;
    let sort0 = core.make(Node::Sort(core.levels.zero()))?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;
    let bv0 = core.make(Node::BVar(0))?;
    let bv1 = core.make(Node::BVar(1))?;
    let fvar = core.var(a_term)?;
    let mut pool = vec![
        a_term, p_term, box_term, default_a, sort0, sort1_term, bv0, bv1, fvar, nat_term, str_term,
        bytes_term,
    ];
    if rng.below(2) == 1 {
        pool.push(t1);
    }
    if rng.below(2) == 1 {
        pool.push(t2);
    }
    for _ in 0..pool_size {
        let len = pool.len();
        let x = *pool.get(rng.below(len)).ok_or(Fail::Invalid)?;
        let y = *pool.get(rng.below(len)).ok_or(Fail::Invalid)?;
        let z = *pool.get(rng.below(len)).ok_or(Fail::Invalid)?;
        let next = match rng.below(7) {
            0 => core.app(x, y)?,
            1 => core.app(x, x)?,
            2 => core.make(Node::Lam(x, y))?,
            3 => core.make(Node::Pi(x, y))?,
            4 => core.make(Node::Let(x, y, z))?,
            5 => core.make(Node::Proj {
                name: box_id,
                idx: 0,
                value: x,
            })?,
            _ => {
                let target = if rng.below(3) == 0 {
                    t1
                } else if rng.below(2) == 0 {
                    t2
                } else {
                    a_term
                };
                core.app(x, target)?
            }
        };
        pool.push(next);
    }
    Ok(pool)
}

fn check_aborted_walk(core: &mut Core<'_>, root: TermId, names: &[NameId]) -> Res<()> {
    let mut fresh_cache = BTreeMap::new();
    core.limits.max_steps = 3;
    core.ceiling = 3;
    core.steps = 0;
    let aborted = mentions_cached(core, root, names, &mut fresh_cache);
    core.limits = DEEP_LIMITS;
    core.ceiling = DEEP_LIMITS.max_steps;
    core.steps = 0;
    let expected = mentions_ref(core, root, names)?;
    if let Ok(val) = aborted {
        assert_eq!(val, expected);
    } else {
        assert_eq!(aborted.err(), Some(Code::STEPS));
    }
    core.steps = 0;
    assert_eq!(
        mentions_cached(core, root, names, &mut fresh_cache)?,
        expected
    );
    Ok(())
}

#[test]
fn mentions_cached_matches_reference_across_random_dags_and_aborted_walks() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, DEEP_V320).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let nat_lit = session
        .own
        .store
        .intern_nat(Nat::from(0_u64))
        .ok_or_else(|| String::from("intern nat failed"))?;
    let nat_id = push_node(&mut session, ExportNode::Lit(nat_lit))?;
    let str_lit = session
        .own
        .store
        .intern_text("k")
        .ok_or_else(|| String::from("intern str failed"))?;
    let str_id = push_node(&mut session, ExportNode::Lit(Literal::Str(str_lit)))?;
    let bytes_lit = session
        .own
        .store
        .intern_text("00")
        .ok_or_else(|| String::from("intern bytes failed"))?;
    let bytes_id = push_node(&mut session, ExportNode::Lit(Literal::Bytes(bytes_lit)))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                core.limits = DEEP_LIMITS;
                core.ceiling = DEEP_LIMITS.max_steps;
                let (t1_id, t1_term) = mk_const(core, "Target1")?;
                let (t2_id, t2_term) = mk_const(core, "Target2")?;
                let (_, a_term) = mk_const(core, "A")?;
                let (_, p_term) = mk_const(core, "P")?;
                let (box_id, box_term) = mk_const(core, "Box")?;
                let (_, default_a) = mk_const(core, "defaultA")?;
                let nat_term = base_term(nat_id);
                let str_term = base_term(str_id);
                let bytes_term = base_term(bytes_id);

                let target_sets: [Vec<NameId>; 4] =
                    [Vec::new(), vec![t1_id], vec![t2_id], vec![t1_id, t2_id]];

                for seed in 1_u64..=12 {
                    let mut rng = Rng::new(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
                    let pool = build_random_dag(
                        core,
                        &mut rng,
                        64,
                        DagAtoms {
                            t1: t1_term,
                            t2: t2_term,
                            a_term,
                            p_term,
                            box_id,
                            box_term,
                            default_a,
                            nat_term,
                            str_term,
                            bytes_term,
                        },
                    )?;
                    for names in &target_sets {
                        let mut cache = BTreeMap::new();
                        for &term in pool.iter().rev() {
                            core.limits = DEEP_LIMITS;
                            core.ceiling = DEEP_LIMITS.max_steps;
                            core.steps = 0;
                            let expected = mentions_ref(core, term, names)?;
                            let ref_steps = core.steps;

                            core.steps = 0;
                            let fresh_actual =
                                mentions_cached(core, term, names, &mut BTreeMap::new())?;
                            assert_eq!(fresh_actual, expected, "seed={seed} names={names:?}");
                            assert!(
                                core.steps <= ref_steps,
                                "fresh steps exceeded ref: seed={seed} {} > {ref_steps}",
                                core.steps
                            );

                            core.steps = 0;
                            let actual = mentions_cached(core, term, names, &mut cache)?;
                            assert_eq!(actual, expected, "seed={seed} names={names:?}");
                            assert_eq!(cache.get(&term).copied(), Some(expected));

                            core.steps = 0;
                            let hit = mentions_cached(core, term, names, &mut cache)?;
                            assert_eq!(hit, expected);
                            assert_eq!(core.steps, 0);
                        }

                        if let Some(&last) = pool.last() {
                            check_aborted_walk(core, last, names)?;
                        }
                    }
                }
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

#[test]
fn box_chain_4096_scales_linearly_and_avoids_stack_overflow() -> Made<()> {
    let script = box_v320_script()?;
    let mut session = Session::open(&script, DEEP_V320).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let _ = intern_name(&mut session, "Target1")?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                core.limits = DEEP_LIMITS;
                core.ceiling = DEEP_LIMITS.max_steps;
                let (_, box_term) = mk_const(core, "Box")?;
                let (t1_id, t1_term) = mk_const(core, "Target1")?;
                let prop = core.make(Node::Sort(core.levels.zero()))?;

                let mut steps_absent = Vec::new();
                let mut steps_present = Vec::new();
                for depth in [1024_usize, 2048, 4096] {
                    let chain_absent = build_chain(core, box_term, prop, depth)?;
                    let mut cache = BTreeMap::new();
                    core.steps = 0;
                    assert!(!mentions_cached(core, chain_absent, &[t1_id], &mut cache)?);
                    steps_absent.push(core.steps);

                    let mut cur = chain_absent;
                    for _ in 0..depth {
                        core.steps = 0;
                        assert!(!mentions_cached(core, cur, &[t1_id], &mut cache)?);
                        assert_eq!(core.steps, 0);
                        if let Node::App(_, inner) = core.node(cur) {
                            cur = inner;
                        }
                    }

                    let chain_present = build_chain(core, box_term, t1_term, depth)?;
                    let mut present_cache = BTreeMap::new();
                    core.steps = 0;
                    assert!(mentions_cached(
                        core,
                        chain_present,
                        &[t1_id],
                        &mut present_cache
                    )?);
                    steps_present.push(core.steps);
                }

                let (s1, s2, s4) = match steps_absent.as_slice() {
                    [a, b, c] => (*a, *b, *c),
                    _ => return Err(Fail::Invalid.into()),
                };
                assert!(
                    s2 <= s1.saturating_mul(2).saturating_add(64),
                    "non-linear absent scaling 1024->{s1} 2048->{s2}"
                );
                assert!(
                    s4 <= s2.saturating_mul(2).saturating_add(64),
                    "non-linear absent scaling 2048->{s2} 4096->{s4}"
                );

                let (p1, p2, p4) = match steps_present.as_slice() {
                    [a, b, c] => (*a, *b, *c),
                    _ => return Err(Fail::Invalid.into()),
                };
                assert!(
                    p2 <= p1.saturating_mul(2).saturating_add(64),
                    "non-linear present scaling 1024->{p1} 2048->{p2}"
                );
                assert!(
                    p4 <= p2.saturating_mul(2).saturating_add(64),
                    "non-linear present scaling 2048->{p2} 4096->{p4}"
                );
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

fn measure_admit_box_chain(depth: usize, max_steps: u64, max_nodes: u32) -> Made<Res<u64>> {
    let script = box_v320_script()?;
    let limits = Limits {
        max_steps,
        max_depth: 1 << 15,
        max_nodes,
    };
    let setup = Setup {
        switches: Switches::ALL,
        limits,
        v320: true,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let box_id = intern_name(&mut session, "Box")?;
    let box_e = empty_const(&mut session, box_id)?;
    let l0 = zero_level(&mut session)?;
    let prop_e = push_node(&mut session, ExportNode::Sort(l0))?;
    let chain_e = base_chain(&mut session, box_e, prop_e, depth)?;
    let block = base_holder_block(
        &mut session,
        "Holder",
        "Holder.mk",
        "Holder.rec",
        chain_e,
        0,
        false,
    )?;
    let mut result = Ok(0_u64);
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.limits = limits;
            core.ceiling = limits.max_steps;
            let before_vars = core.heap.vars_len();
            let outcome = admit_family(core, &block);
            assert_eq!(core.heap.vars_len(), before_vars);
            result = outcome.map(|_| core.steps);
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(result)
}

fn on_big_stack<T: Send + 'static>(work: impl FnOnce() -> Made<T> + Send + 'static) -> Made<T> {
    extern crate std;
    let handle = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(work)
        .map_err(|err| format!("spawn failed: {err}"))?;
    handle
        .join()
        .map_err(|_| String::from("worker thread panicked"))?
}

#[test]
fn admit_family_box_4096_linear_budget_and_tight_limits() -> Made<()> {
    on_big_stack(|| {
        let mut measured = Vec::new();
        for depth in [1024_usize, 2048, 4096] {
            let steps =
                measure_admit_box_chain(depth, DEEP_LIMITS.max_steps, DEEP_LIMITS.max_nodes)?
                    .map_err(|code| format!("depth={depth} failed: {code:?}"))?;
            measured.push(steps);
        }
        let (s1, s2, s4) = match measured.as_slice() {
            [a, b, c] => (*a, *b, *c),
            _ => return Err(String::from("unexpected step vector")),
        };
        assert!(
            s2 <= s1.saturating_mul(2).saturating_add(512),
            "non-linear admit_family scaling 1024->{s1} 2048->{s2}"
        );
        assert!(
            s4 <= s2.saturating_mul(2).saturating_add(512),
            "non-linear admit_family scaling 2048->{s2} 4096->{s4}"
        );

        let tight_ok = measure_admit_box_chain(1024, s1, DEEP_LIMITS.max_nodes)?;
        assert!(tight_ok.is_ok(), "exact budget failed: {tight_ok:?}");
        let tight_fail =
            measure_admit_box_chain(1024, s1.saturating_sub(1), DEEP_LIMITS.max_nodes)?;
        assert_eq!(tight_fail.err(), Some(Code::STEPS));

        let node_fail = measure_admit_box_chain(1024, DEEP_LIMITS.max_steps, 64)?;
        assert_eq!(node_fail.err(), Some(Code::from(Fail::Nodes)));
        Ok(())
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
            core.own.clear();
            let mut_res = admit_family(core, &mutual);
            assert_eq!(core.heap.vars_len(), before_vars);
            out = tree_res.and(mut_res).map(|_| ());
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
