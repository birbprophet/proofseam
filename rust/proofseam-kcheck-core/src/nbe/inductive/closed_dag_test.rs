use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::decl::Header;
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup, Store};
use super::super::recall::QuoteMap;
use super::super::state::{Core, Switches};
use super::super::table::index;
use super::super::term::{Node, TermId};
use super::{
    Block, CLOSED_CACHE_LIMIT, CtorDecl, RecDecl, TypeDecl, admit_family, instantiate_in_frame,
    open_declared_type, telescope_term_with,
};
use crate::env::{Declaration, InductiveFlags};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, LevelId, NameId};
use crate::limits::Limits;

const LIMITS: Limits = Limits {
    max_steps: 4_000_000,
    max_depth: 1 << 15,
    max_nodes: 1 << 21,
};

const ALL_SETUP: Setup = Setup {
    switches: Switches::ALL,
    limits: LIMITS,
    v320: true,
    resets: false,
};

const NONE_SETUP: Setup = Setup {
    switches: Switches::NONE,
    limits: LIMITS,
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

const fn v320_box_flags() -> InductiveFlags {
    InductiveFlags::V320 {
        is_impredicative: false,
        is_k: false,
        has_projections: false,
        has_eta: false,
        has_large_elim: true,
    }
}

fn base_script() -> Made<Script> {
    let mut script = Script::parse(
        "(axiom A () Type)\n\
         (axiom B () Type)\n\
         (axiom F (u v) (-> (S u) (S v) (S (max u v))))\n\
         (axiom G (u) (-> (S u) (S u)))\n\
         (data Box (u) 1 0 0 - (-> (S (s u)) (S (s u)))\n\
         ((Box.mk 1 (! (X (S (s u))) (x X) ((@ Box u) X))))\n\
         ((Box.rec (w u) n 1 1 ((X (S (s u))) (m (-> ((@ Box u) X) (S w))) (h (! (x X) (m ((@ Box.mk u) X x)))))\n\
         (! (t ((@ Box u) X)) (m t))\n\
         ((Box.mk 1 (\\ (x X) (h x)))))))\n",
    )?;
    set_v320_flags(&mut script, "Box", v320_box_flags());
    Ok(script)
}

fn intern_name(session: &mut Session, name: &str) -> Made<NameId> {
    session
        .own
        .store
        .intern_name(name)
        .ok_or_else(|| format!("intern {name}"))
}

fn push_node(session: &mut Session, node: ExportNode) -> Made<ExportId> {
    session
        .own
        .store
        .push(node)
        .ok_or_else(|| String::from("push node"))
}

fn push_level(session: &mut Session, level: Level) -> Made<LevelId> {
    session
        .own
        .store
        .push_level(level)
        .ok_or_else(|| String::from("push level"))
}

fn make_root_for(core: &mut Core<'_>, const_name: &str, args: &[LevelId]) -> Res<u32> {
    let name = core.names.lookup(const_name).ok_or(Fail::Invalid)?;
    let list_id = core.heap.terms.level_list(args)?;
    core.const_root(name, list_id)
}

fn reuse_ref(core: &mut Core<'_>, term: TermId, node: Node, keep: bool) -> Res<TermId> {
    if keep { Ok(term) } else { core.make(node) }
}

struct RefWalk<'a, 'b> {
    bound: &'a [TermId],
    root: u32,
    memo: &'b mut BTreeMap<(TermId, u32), TermId>,
}

fn inst_ref(
    core: &mut Core<'_>,
    term: TermId,
    bound: &[TermId],
    root: u32,
    depth: u32,
    memo: &mut BTreeMap<(TermId, u32), TermId>,
) -> Res<TermId> {
    let mut walk = RefWalk { bound, root, memo };
    walk.at(core, term, depth)
}

impl RefWalk<'_, '_> {
    fn at(&mut self, core: &mut Core<'_>, term: TermId, depth: u32) -> Res<TermId> {
        let info = *core.heap.terms.get(term);
        if let Some(&known) = self.memo.get(&(term, depth)) {
            return Ok(known);
        }
        let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
        core.tick()?;
        core.enter()?;
        let result = self.node(core, term, info.node, depth, next);
        core.leave();
        let result = result?;
        self.memo.insert((term, depth), result);
        Ok(result)
    }

    fn node(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        node: Node,
        depth: u32,
        next: u32,
    ) -> Res<TermId> {
        let keep = !term.is_base();
        match node {
            Node::BVar(idx) if idx < depth => reuse_ref(core, term, node, keep),
            Node::BVar(idx) => {
                let rel = index(idx.checked_sub(depth).ok_or(Fail::Invalid)?);
                let at = self
                    .bound
                    .len()
                    .checked_sub(1)
                    .and_then(|last| last.checked_sub(rel))
                    .ok_or(Fail::Loose)?;
                let value = self.bound.get(at).copied().ok_or(Fail::Loose)?;
                if !core.heap.terms.get(value).closed() {
                    return Err(Fail::Loose.into());
                }
                Ok(value)
            }
            Node::App(f, x) => {
                let f2 = self.at(core, f, depth)?;
                let x2 = self.at(core, x, depth)?;
                if keep && f2 == f && x2 == x {
                    Ok(term)
                } else {
                    core.heap.terms.app(f2, x2)
                }
            }
            Node::Proj {
                name,
                idx,
                value: inner,
            } => {
                let inner2 = self.at(core, inner, depth)?;
                reuse_ref(
                    core,
                    term,
                    Node::Proj {
                        name,
                        idx,
                        value: inner2,
                    },
                    keep && inner2 == inner,
                )
            }
            Node::Lam(ty, body) => {
                let ty2 = self.at(core, ty, depth)?;
                let body2 = self.at(core, body, next)?;
                reuse_ref(
                    core,
                    term,
                    Node::Lam(ty2, body2),
                    keep && ty2 == ty && body2 == body,
                )
            }
            Node::Pi(ty, body) => {
                let ty2 = self.at(core, ty, depth)?;
                let body2 = self.at(core, body, next)?;
                reuse_ref(
                    core,
                    term,
                    Node::Pi(ty2, body2),
                    keep && ty2 == ty && body2 == body,
                )
            }
            Node::Let(ty, val, body) => {
                let ty2 = self.at(core, ty, depth)?;
                let val2 = self.at(core, val, depth)?;
                let body2 = self.at(core, body, next)?;
                reuse_ref(
                    core,
                    term,
                    Node::Let(ty2, val2, body2),
                    keep && ty2 == ty && val2 == val && body2 == body,
                )
            }
            Node::Sort(level) => {
                let level2 = core.level_at(level, self.root)?;
                reuse_ref(core, term, Node::Sort(level2), keep && level2 == level)
            }
            Node::Const { name, levels } => {
                let levels2 = core.list_at(levels, self.root)?;
                reuse_ref(
                    core,
                    term,
                    Node::Const {
                        name,
                        levels: levels2,
                    },
                    keep && levels2 == levels,
                )
            }
            other => reuse_ref(core, term, other, keep),
        }
    }
}

#[derive(Clone, Copy)]
struct OriginSubst<'a> {
    bound: &'a [TermId],
    root: u32,
    persist: bool,
}

fn inst_main_origin(core: &mut Core<'_>, term: TermId, bound: &[TermId], root: u32) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    if core.heap.terms.range(term, &info) == 0 && (root == 0 || info.params() == 0) {
        return core.imported(term);
    }
    let subst = OriginSubst {
        bound,
        root,
        persist: core.caches.enabled(7),
    };
    core.quote_map.begin();
    inst_main_origin_at(core, term, subst, 0)
}

fn inst_main_origin_at(
    core: &mut Core<'_>,
    term: TermId,
    subst: OriginSubst<'_>,
    depth: u32,
) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    let keep = !term.is_base();
    if core.heap.terms.range(term, &info) <= depth && (subst.root == 0 || info.params() == 0) {
        if keep {
            return Ok(term);
        }
        if subst.persist {
            return core.import_at(term, true);
        }
    }
    let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
    if let Some(known) = core.quote_map.find(term, next) {
        return Ok(known);
    }
    core.tick()?;
    core.enter()?;
    let result = inst_main_origin_node(core, term, info.node, subst, depth, next);
    core.leave();
    let result = result?;
    core.quote_map.note(term, next, result);
    Ok(result)
}

fn inst_main_origin_node(
    core: &mut Core<'_>,
    term: TermId,
    node: Node,
    subst: OriginSubst<'_>,
    depth: u32,
    next: u32,
) -> Res<TermId> {
    let keep = !term.is_base();
    match node {
        Node::BVar(idx) if idx < depth => reuse_ref(core, term, node, keep),
        Node::BVar(idx) => {
            let rel = index(idx.checked_sub(depth).ok_or(Fail::Invalid)?);
            let at = subst
                .bound
                .len()
                .checked_sub(1)
                .and_then(|last| last.checked_sub(rel))
                .ok_or(Fail::Loose)?;
            let value = subst.bound.get(at).copied().ok_or(Fail::Loose)?;
            if !core.heap.terms.get(value).closed() {
                return Err(Fail::Loose.into());
            }
            Ok(value)
        }
        Node::App(f, x) => {
            let f2 = inst_main_origin_at(core, f, subst, depth)?;
            let x2 = inst_main_origin_at(core, x, subst, depth)?;
            if keep && f2 == f && x2 == x {
                Ok(term)
            } else {
                core.heap.terms.app(f2, x2)
            }
        }
        Node::Proj {
            name,
            idx,
            value: inner,
        } => {
            let inner2 = inst_main_origin_at(core, inner, subst, depth)?;
            reuse_ref(
                core,
                term,
                Node::Proj {
                    name,
                    idx,
                    value: inner2,
                },
                keep && inner2 == inner,
            )
        }
        Node::Lam(ty, body) => {
            let ty2 = inst_main_origin_at(core, ty, subst, depth)?;
            let body2 = inst_main_origin_at(core, body, subst, next)?;
            reuse_ref(
                core,
                term,
                Node::Lam(ty2, body2),
                keep && ty2 == ty && body2 == body,
            )
        }
        Node::Pi(ty, body) => {
            let ty2 = inst_main_origin_at(core, ty, subst, depth)?;
            let body2 = inst_main_origin_at(core, body, subst, next)?;
            reuse_ref(
                core,
                term,
                Node::Pi(ty2, body2),
                keep && ty2 == ty && body2 == body,
            )
        }
        Node::Let(ty, val, body) => {
            let ty2 = inst_main_origin_at(core, ty, subst, depth)?;
            let val2 = inst_main_origin_at(core, val, subst, depth)?;
            let body2 = inst_main_origin_at(core, body, subst, next)?;
            reuse_ref(
                core,
                term,
                Node::Let(ty2, val2, body2),
                keep && ty2 == ty && val2 == val && body2 == body,
            )
        }
        Node::Sort(level) => {
            let level2 = core.level_at(level, subst.root)?;
            reuse_ref(core, term, Node::Sort(level2), keep && level2 == level)
        }
        Node::Const { name, levels } => {
            let levels2 = core.list_at(levels, subst.root)?;
            reuse_ref(
                core,
                term,
                Node::Const {
                    name,
                    levels: levels2,
                },
                keep && levels2 == levels,
            )
        }
        other => reuse_ref(core, term, other, keep),
    }
}

fn push_shared_closed_dag(
    session: &mut Session,
    u_level: LevelId,
    v_level: LevelId,
    depth: usize,
) -> Made<ExportId> {
    let sort_u = push_node(session, ExportNode::Sort(u_level))?;
    let sort_v = push_node(session, ExportNode::Sort(v_level))?;
    let mut cur = sort_u;
    for step in 0..depth {
        let sort_sel = if step % 2 == 0 { sort_u } else { sort_v };
        let b0 = push_node(session, ExportNode::BVar(0))?;
        let inner = push_node(session, ExportNode::App(cur, b0))?;
        let lam = push_node(session, ExportNode::Lam(sort_sel, inner))?;
        let let_node = push_node(session, ExportNode::Let(sort_sel, sort_sel, b0))?;
        let pi = push_node(session, ExportNode::Forall(cur, let_node))?;
        cur = match step % 3 {
            0 => push_node(session, ExportNode::Forall(sort_sel, pi))?,
            1 => push_node(session, ExportNode::Lam(sort_sel, lam))?,
            _ => push_node(session, ExportNode::Let(sort_sel, cur, pi))?,
        };
    }
    Ok(cur)
}

fn push_open_shared_dag(
    session: &mut Session,
    u_level: LevelId,
    g_name: NameId,
) -> Made<(ExportId, ExportId)> {
    let sort_u = push_node(session, ExportNode::Sort(u_level))?;
    let g_levels = session
        .own
        .store
        .intern_levels(&[u_level])
        .ok_or_else(|| String::from("intern g levels"))?;
    let g_const = push_node(session, ExportNode::Const(g_name, g_levels))?;
    let b0 = push_node(session, ExportNode::BVar(0))?;
    let b1 = push_node(session, ExportNode::BVar(1))?;
    let b35 = push_node(session, ExportNode::BVar(35))?;
    let open_sub = push_node(session, ExportNode::App(g_const, b0))?;
    let closed_sub = push_node(session, ExportNode::Forall(sort_u, b0))?;
    let deep_sub = push_node(session, ExportNode::App(g_const, b35))?;
    let wrap_at_1 = push_node(session, ExportNode::Forall(closed_sub, open_sub))?;
    let wrap_at_2 = push_node(session, ExportNode::Lam(sort_u, wrap_at_1))?;
    let wrap_at_0 = push_node(session, ExportNode::App(wrap_at_2, open_sub))?;
    let let_wrap = push_node(session, ExportNode::Let(sort_u, wrap_at_0, open_sub))?;
    let mixed = push_node(session, ExportNode::Forall(sort_u, let_wrap))?;
    let open_pair = push_node(session, ExportNode::App(open_sub, b1))?;
    let with_deep = push_node(session, ExportNode::Forall(deep_sub, open_pair))?;
    Ok((mixed, with_deep))
}

fn push_shared_closed_type_dag(
    session: &mut Session,
    u_level: LevelId,
    v_level: LevelId,
    depth: usize,
) -> Made<ExportId> {
    let sort_u = push_node(session, ExportNode::Sort(u_level))?;
    let sort_v = push_node(session, ExportNode::Sort(v_level))?;
    let b0 = push_node(session, ExportNode::BVar(0))?;
    let lam_id = push_node(session, ExportNode::Lam(sort_v, b0))?;
    let mut cur = sort_u;
    for _ in 0..depth {
        let via_lam = push_node(session, ExportNode::App(lam_id, cur))?;
        let via_let = push_node(session, ExportNode::Let(sort_v, via_lam, b0))?;
        cur = push_node(session, ExportNode::Forall(sort_u, via_let))?;
    }
    Ok(cur)
}

#[derive(Clone, Copy)]
struct NestedSpec {
    u_id: NameId,
    box_name: NameId,
    box_ctor: NameId,
    pad_count: usize,
    pad_depth: usize,
    non_positive: bool,
    bad_universe: bool,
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
                    super::RuleDecl {
                        ctor: names.leaf_name,
                        fields: 0,
                        rhs: base_term(terms.leaf_rhs),
                    },
                    super::RuleDecl {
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
                rules: alloc::vec![super::RuleDecl {
                    ctor: names.box_ctor,
                    fields: 1,
                    rhs: base_term(terms.mk_rhs),
                }],
                k: false,
            },
        ],
    }
}

fn build_poly_nested_block(session: &mut Session, spec: NestedSpec) -> Made<Block> {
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

fn build_box_with_shared_closed_binders(
    session: &mut Session,
    v_id: NameId,
    binders: usize,
    dag_depth: usize,
) -> Made<(ExportId, ExportId, Vec<ExportId>)> {
    let l_v = push_level(session, Level::Param(v_id))?;
    let l_v1 = push_level(session, Level::Succ(l_v))?;
    let shared = push_shared_closed_dag(session, l_v, l_v1, dag_depth)?;
    let sort_v = push_node(session, ExportNode::Sort(l_v))?;
    let mut doms = Vec::with_capacity(binders);
    let mut tel = sort_v;
    for _ in 0..binders {
        doms.push(shared);
    }
    for &dom in doms.iter().rev() {
        tel = push_node(session, ExportNode::Forall(dom, tel))?;
    }
    Ok((shared, tel, doms))
}

struct MixedDeepArgs {
    mixed_tid: TermId,
    deep_tid: TermId,
    roots: [u32; 4],
    sorts: [TermId; 3],
    vars: [TermId; 2],
}

fn check_mixed_and_deep_dags(
    core: &mut Core<'_>,
    args: &MixedDeepArgs,
    switches: Switches,
    closed_cache: &mut QuoteMap,
) -> Res<()> {
    for &root in &args.roots {
        for bound in &[
            alloc::vec![args.sorts[0]],
            alloc::vec![args.sorts[1], args.sorts[2]],
        ] {
            let actual =
                instantiate_in_frame(core, args.mixed_tid, bound, root, Some(closed_cache))?;
            let mut memo = BTreeMap::new();
            let want = inst_ref(core, args.mixed_tid, bound, root, 0, &mut memo)?;
            assert_eq!(actual, want, "mixed switches={switches:?} root={root}");
        }
    }
    let mut big_bound = Vec::with_capacity(40);
    for idx in 0..40_usize {
        big_bound.push(if idx % 2 == 0 {
            args.vars[0]
        } else {
            args.vars[1]
        });
    }
    let actual_deep = instantiate_in_frame(
        core,
        args.deep_tid,
        &big_bound,
        args.roots[3],
        Some(closed_cache),
    )?;
    let mut memo = BTreeMap::new();
    let want_deep = inst_ref(core, args.deep_tid, &big_bound, args.roots[3], 0, &mut memo)?;
    assert_eq!(actual_deep, want_deep);
    Ok(())
}

fn run_shared_dags_for_switches(script: &Script, switches: Switches) -> Made<()> {
    let setup = Setup {
        switches,
        ..ALL_SETUP
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let v_id = intern_name(&mut session, "v")?;
    let g_name = intern_name(&mut session, "G")?;
    let l_zero = push_level(&mut session, Level::Zero)?;
    let l_one = push_level(&mut session, Level::Succ(l_zero))?;
    let l_two = push_level(&mut session, Level::Succ(l_one))?;
    let l_u = push_level(&mut session, Level::Param(u_id))?;
    let l_v = push_level(&mut session, Level::Param(v_id))?;
    let l_u1 = push_level(&mut session, Level::Succ(l_u))?;
    let l_max = push_level(&mut session, Level::Max(l_u, l_one))?;
    let closed_dag = push_shared_closed_dag(&mut session, l_u, l_v, 18)?;
    let (mixed_open, deep_open) = push_open_shared_dag(&mut session, l_u, g_name)?;
    let sort_zero = push_node(&mut session, ExportNode::Sort(l_zero))?;
    let sort_one = push_node(&mut session, ExportNode::Sort(l_one))?;
    let sort_two = push_node(&mut session, ExportNode::Sort(l_two))?;

    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                let r_zero = make_root_for(core, "F", &[l_zero, l_one])?;
                let r_swap = make_root_for(core, "F", &[l_two, l_zero])?;
                let r_poly = make_root_for(core, "F", &[l_u1, l_max])?;
                let a_id = core.names.lookup("A").ok_or(Fail::Invalid)?;
                let b_id = core.names.lookup("B").ok_or(Fail::Invalid)?;
                let a_term = core.make(Node::Const {
                    name: a_id,
                    levels: 0,
                })?;
                let b_term = core.make(Node::Const {
                    name: b_id,
                    levels: 0,
                })?;
                let var_a = core.var(a_term)?;
                let var_b = core.var(b_term)?;
                let bounds: Vec<Vec<TermId>> =
                    alloc::vec![alloc::vec![], alloc::vec![var_a], alloc::vec![var_a, var_b],];
                let closed_tid = TermId(closed_dag.0);
                let import_before = core.import_cache.held();
                let mut seen_by_root = Vec::new();
                for &root in &[r_zero, r_swap, r_poly] {
                    let mut expected = None;
                    for bound in &bounds {
                        let actual = instantiate_in_frame(
                            core,
                            closed_tid,
                            bound,
                            root,
                            Some(&mut closed_cache),
                        )?;
                        let mut memo = BTreeMap::new();
                        let want = inst_ref(core, closed_tid, bound, root, 0, &mut memo)?;
                        assert_eq!(actual, want, "switches={switches:?} root={root}");
                        assert_eq!(*expected.get_or_insert(actual), actual);
                    }
                    seen_by_root.push(expected.ok_or(Fail::Invalid)?);
                }
                if switches == Switches::NONE {
                    assert_eq!(core.import_cache.held(), import_before);
                    assert_eq!(closed_cache.held(), 0);
                } else {
                    assert!(closed_cache.held() > 0);
                    for &root in &[r_zero, r_swap, r_poly] {
                        assert!(closed_cache.find(closed_tid, root).is_some());
                        assert_eq!(core.import_cache.find(closed_tid, root), None);
                        assert_eq!(
                            core.import_cache.find(closed_tid, root.saturating_add(1)),
                            None
                        );
                    }
                }
                assert_ne!(seen_by_root.first(), seen_by_root.get(1));
                assert_ne!(seen_by_root.first(), seen_by_root.get(2));
                assert_ne!(seen_by_root.get(1), seen_by_root.get(2));
                let args = MixedDeepArgs {
                    mixed_tid: TermId(mixed_open.0),
                    deep_tid: TermId(deep_open.0),
                    roots: [0, r_zero, r_swap, r_poly],
                    sorts: [TermId(sort_zero.0), TermId(sort_one.0), TermId(sort_two.0)],
                    vars: [var_a, var_b],
                };
                check_mixed_and_deep_dags(core, &args, switches, &mut closed_cache)?;
                core.reset();
                assert_eq!(core.quote_map.held(), 0);
                assert_eq!(core.import_cache.held(), 0);
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}

#[test]
fn closed_and_open_shared_dags_match_reference_and_never_leak_across_roots() -> Made<()> {
    let script = base_script()?;
    for switches in [Switches::ALL, Switches::NONE] {
        run_shared_dags_for_switches(&script, switches)?;
    }
    Ok(())
}

#[test]
fn closed_at_depth_cache_never_collides_with_open_depth_zero() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let _ = u_id;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..ALL_SETUP
        };
        let mut s = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
        s.run(&script).map_err(|e| format!("{e:?}"))?;
        let mut out = Ok(());
        let u_local = intern_name(&mut s, "u")?;
        let g_local = intern_name(&mut s, "G")?;
        let l0 = push_level(&mut s, Level::Zero)?;
        let l1 = push_level(&mut s, Level::Succ(l0))?;
        let l2 = push_level(&mut s, Level::Succ(l1))?;
        let lu = push_level(&mut s, Level::Param(u_local))?;
        let gul = s
            .own
            .store
            .intern_levels(&[lu])
            .ok_or_else(|| String::from("gul"))?;
        let gu = push_node(&mut s, ExportNode::Const(g_local, gul))?;
        let su = push_node(&mut s, ExportNode::Sort(lu))?;
        let s0 = push_node(&mut s, ExportNode::Sort(l0))?;
        let s1 = push_node(&mut s, ExportNode::Sort(l1))?;
        let bv0 = push_node(&mut s, ExportNode::BVar(0))?;
        let sub = push_node(&mut s, ExportNode::App(gu, bv0))?;
        let u1 = push_node(&mut s, ExportNode::Forall(su, sub))?;
        let u2 = push_node(&mut s, ExportNode::Lam(su, u1))?;
        let case_a = push_node(&mut s, ExportNode::App(u2, sub))?;
        let case_b = push_node(&mut s, ExportNode::App(sub, u2))?;
        let case_c = push_node(&mut s, ExportNode::Forall(u2, sub))?;
        s.checker
            .inside(&mut s.own.store, |core| {
                let res: Res<()> = (|| {
                    core.limits = LIMITS;
                    core.ceiling = LIMITS.max_steps;
                    let r_one = make_root_for(core, "G", &[l1])?;
                    let r_two = make_root_for(core, "G", &[l2])?;
                    let bound = alloc::vec![TermId(s0.0), TermId(s1.0)];
                    for &term_e in &[case_a, case_b, case_c] {
                        for &root in &[0, r_one, r_two] {
                            let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                            let tid = TermId(term_e.0);
                            let got = instantiate_in_frame(
                                core,
                                tid,
                                &bound,
                                root,
                                Some(&mut closed_cache),
                            )?;
                            let mut memo = BTreeMap::new();
                            let want = inst_ref(core, tid, &bound, root, 0, &mut memo)?;
                            assert_eq!(got, want, "switches={switches:?} root={root}");
                        }
                    }
                    Ok(())
                })();
                out = res;
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

#[test]
fn failed_and_aborted_instantiations_never_poison_caches() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let v_id = intern_name(&mut session, "v")?;
    let l_zero = push_level(&mut session, Level::Zero)?;
    let l_one = push_level(&mut session, Level::Succ(l_zero))?;
    let l_u = push_level(&mut session, Level::Param(u_id))?;
    let l_v = push_level(&mut session, Level::Param(v_id))?;
    let dag = push_shared_closed_dag(&mut session, l_u, l_v, 14)?;
    let loose = push_node(&mut session, ExportNode::BVar(5))?;
    let wrapped_loose = push_node(&mut session, ExportNode::Forall(dag, loose))?;

    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let r_a = make_root_for(core, "F", &[l_zero, l_one])?;
                let r_b = make_root_for(core, "F", &[l_one, l_zero])?;
                let dag_tid = TermId(dag.0);
                let loose_tid = TermId(wrapped_loose.0);

                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                core.steps = 0;
                core.limits.max_steps = 5;
                core.ceiling = 5;
                assert_eq!(
                    instantiate_in_frame(core, dag_tid, &[], r_a, Some(&mut closed_cache)),
                    Err(Code::STEPS)
                );

                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                core.steps = 0;
                core.limits.max_depth = 3;
                assert_eq!(
                    instantiate_in_frame(core, dag_tid, &[], r_a, Some(&mut closed_cache)),
                    Err(Code::DEPTH)
                );

                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                assert_eq!(
                    instantiate_in_frame(core, loose_tid, &[], r_a, Some(&mut closed_cache)),
                    Err(Fail::Loose.into())
                );

                let got_a = instantiate_in_frame(core, dag_tid, &[], r_a, Some(&mut closed_cache))?;
                let mut memo_a = BTreeMap::new();
                let want_a = inst_ref(core, dag_tid, &[], r_a, 0, &mut memo_a)?;
                assert_eq!(got_a, want_a);

                let got_b = instantiate_in_frame(core, dag_tid, &[], r_b, Some(&mut closed_cache))?;
                let mut memo_b = BTreeMap::new();
                let want_b = inst_ref(core, dag_tid, &[], r_b, 0, &mut memo_b)?;
                assert_eq!(got_b, want_b);
                assert_ne!(got_a, got_b);
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}

fn build_random_pool(
    session: &mut Session,
    u_id: NameId,
    v_id: NameId,
) -> Made<(Vec<ExportId>, LevelId, LevelId, LevelId)> {
    let f_name = intern_name(session, "F")?;
    let g_name = intern_name(session, "G")?;
    let l_zero = push_level(session, Level::Zero)?;
    let l_one = push_level(session, Level::Succ(l_zero))?;
    let l_two = push_level(session, Level::Succ(l_one))?;
    let l_u = push_level(session, Level::Param(u_id))?;
    let l_v = push_level(session, Level::Param(v_id))?;
    let l_max = push_level(session, Level::Max(l_u, l_v))?;
    let both_levels = session
        .own
        .store
        .intern_levels(&[l_u, l_v])
        .ok_or_else(|| String::from("both levels"))?;
    let first_levels = session
        .own
        .store
        .intern_levels(&[l_u])
        .ok_or_else(|| String::from("first levels"))?;
    let second_levels = session
        .own
        .store
        .intern_levels(&[l_v])
        .ok_or_else(|| String::from("second levels"))?;
    let mut pool = alloc::vec![
        push_node(session, ExportNode::Sort(l_zero))?,
        push_node(session, ExportNode::Sort(l_u))?,
        push_node(session, ExportNode::Sort(l_v))?,
        push_node(session, ExportNode::Sort(l_max))?,
        push_node(session, ExportNode::Const(f_name, both_levels))?,
        push_node(session, ExportNode::Const(g_name, first_levels))?,
        push_node(session, ExportNode::Const(g_name, second_levels))?,
        push_node(session, ExportNode::BVar(0))?,
        push_node(session, ExportNode::BVar(1))?,
        push_node(session, ExportNode::BVar(2))?,
    ];
    let mut rng = Rng::new(0x9e37_79b9_7f4a_7c15);
    for _ in 0..90_usize {
        let len = pool.len();
        let a = pool
            .get(rng.below(len))
            .copied()
            .ok_or_else(|| String::from("a"))?;
        let b = pool
            .get(rng.below(len))
            .copied()
            .ok_or_else(|| String::from("b"))?;
        let c = pool
            .get(rng.below(len))
            .copied()
            .ok_or_else(|| String::from("c"))?;
        let node = match rng.below(5) {
            0 => ExportNode::App(a, b),
            1 => ExportNode::Forall(a, b),
            2 => ExportNode::Lam(a, b),
            3 => ExportNode::Let(a, b, c),
            _ => ExportNode::Forall(a, push_node(session, ExportNode::App(b, a))?),
        };
        pool.push(push_node(session, node)?);
    }
    Ok((pool, l_zero, l_one, l_two))
}

#[test]
fn random_dag_differential_against_reference_and_switches_none() -> Made<()> {
    let script = base_script()?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..ALL_SETUP
        };
        let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
        session.run(&script).map_err(|e| format!("{e:?}"))?;
        let u_id = intern_name(&mut session, "u")?;
        let v_id = intern_name(&mut session, "v")?;
        let (pool, l_zero, l_one, l_two) = build_random_pool(&mut session, u_id, v_id)?;

        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                let res: Res<()> = (|| {
                    core.limits = LIMITS;
                    core.ceiling = LIMITS.max_steps;
                    let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                    let r1 = make_root_for(core, "F", &[l_zero, l_one])?;
                    let r2 = make_root_for(core, "F", &[l_two, l_zero])?;
                    let a_id = core.names.lookup("A").ok_or(Fail::Invalid)?;
                    let b_id = core.names.lookup("B").ok_or(Fail::Invalid)?;
                    let a_term = core.make(Node::Const {
                        name: a_id,
                        levels: 0,
                    })?;
                    let b_term = core.make(Node::Const {
                        name: b_id,
                        levels: 0,
                    })?;
                    let var_a = core.var(a_term)?;
                    let var_b = core.var(b_term)?;
                    let bounds: Vec<Vec<TermId>> = alloc::vec![
                        alloc::vec![],
                        alloc::vec![var_a],
                        alloc::vec![var_a, var_b],
                        alloc::vec![var_a, var_b, var_a],
                    ];
                    let import_before = core.import_cache.held();
                    for &expr in &pool {
                        let tid = TermId(expr.0);
                        for &root in &[0, r1, r2] {
                            for bound in &bounds {
                                let actual = instantiate_in_frame(
                                    core,
                                    tid,
                                    bound,
                                    root,
                                    Some(&mut closed_cache),
                                );
                                let mut memo = BTreeMap::new();
                                let expected = inst_ref(core, tid, bound, root, 0, &mut memo);
                                assert_eq!(
                                    actual, expected,
                                    "switches={switches:?} expr={} root={root}",
                                    expr.0
                                );
                            }
                        }
                    }
                    if switches == Switches::NONE {
                        assert_eq!(closed_cache.held(), 0);
                        assert_eq!(core.import_cache.held(), import_before);
                    }
                    Ok(())
                })();
                out = res;
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

#[test]
fn monotone_valid_budget_and_linear_scaling_for_shared_closed_binders() -> Made<()> {
    let script = base_script()?;
    let mut all_sess = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    all_sess.run(&script).map_err(|e| format!("{e:?}"))?;
    let mut none_sess = Session::open(&script, NONE_SETUP).map_err(|e| format!("{e:?}"))?;
    none_sess.run(&script).map_err(|e| format!("{e:?}"))?;

    let v_all = intern_name(&mut all_sess, "u")?;
    let v_none = intern_name(&mut none_sess, "u")?;
    let (_, tel_all, doms_all) =
        build_box_with_shared_closed_binders(&mut all_sess, v_all, 64, 40)?;
    let (_, tel_none, doms_none) =
        build_box_with_shared_closed_binders(&mut none_sess, v_none, 64, 40)?;
    let l0_all = push_level(&mut all_sess, Level::Zero)?;
    let l1_all = push_level(&mut all_sess, Level::Succ(l0_all))?;
    let l0_none = push_level(&mut none_sess, Level::Zero)?;
    let l1_none = push_level(&mut none_sess, Level::Succ(l0_none))?;

    let mut head_steps = 0_u64;
    let mut origin_steps = 0_u64;
    let mut out_all = Ok(());
    all_sess
        .checker
        .inside(&mut all_sess.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let root = make_root_for(core, "G", &[l1_all])?;
                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                let mut results_head = Vec::new();
                core.steps = 0;
                for &dom in &doms_all {
                    results_head.push(instantiate_in_frame(
                        core,
                        TermId(dom.0),
                        &[],
                        root,
                        Some(&mut closed_cache),
                    )?);
                }
                head_steps = core.steps;

                core.reset();
                let root2 = make_root_for(core, "G", &[l1_all])?;
                let mut results_origin = Vec::new();
                core.steps = 0;
                for &dom in &doms_all {
                    results_origin.push(inst_main_origin(core, TermId(dom.0), &[], root2)?);
                }
                origin_steps = core.steps;
                assert_eq!(results_head, results_origin);
                assert!(
                    head_steps.saturating_mul(20) < origin_steps,
                    "head_steps={head_steps} origin_steps={origin_steps}"
                );

                let mut tel_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                let (vars_head, tail_head) = telescope_term_with(
                    core,
                    TermId(tel_all.0),
                    root2,
                    &[],
                    64,
                    Some(&mut tel_cache),
                )?;
                assert_eq!(vars_head.len(), 64);
                let _ = tail_head;
                Ok(())
            })();
            out_all = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out_all.map_err(|e| format!("{e:?}"))?;

    let mut none_steps = 0_u64;
    let mut out_none = Ok(());
    none_sess
        .checker
        .inside(&mut none_sess.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = LIMITS;
                core.ceiling = LIMITS.max_steps;
                let root = make_root_for(core, "G", &[l1_none])?;
                core.steps = 0;
                let _ = telescope_term_with(core, TermId(tel_none.0), root, &[], 64, None)?;
                none_steps = core.steps;
                let first_dom = doms_none.first().copied().ok_or(Fail::Invalid)?;
                let got = instantiate_in_frame(core, TermId(first_dom.0), &[], root, None)?;
                let mut memo = BTreeMap::new();
                let want = inst_ref(core, TermId(first_dom.0), &[], root, 0, &mut memo)?;
                assert_eq!(got, want);
                Ok(())
            })();
            out_none = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out_none.map_err(|e| format!("{e:?}"))?;
    assert!(
        head_steps < none_steps,
        "head={head_steps} none={none_steps}"
    );
    Ok(())
}

#[test]
fn nested_poly_inductive_negative_controls_match_across_switches() -> Made<()> {
    for (non_positive, bad_universe) in [(true, false), (false, true)] {
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let script = base_script()?;
            let setup = Setup {
                switches,
                ..ALL_SETUP
            };
            let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
            session.run(&script).map_err(|e| format!("{e:?}"))?;
            let u_id = intern_name(&mut session, "u")?;
            let box_name = intern_name(&mut session, "Box")?;
            let box_ctor = intern_name(&mut session, "Box.mk")?;
            let block = build_poly_nested_block(
                &mut session,
                NestedSpec {
                    u_id,
                    box_name,
                    box_ctor,
                    pad_count: 4,
                    pad_depth: 8,
                    non_positive,
                    bad_universe,
                },
            )?;
            let mut out = Ok(None);
            session
                .checker
                .inside(&mut session.own.store, |core| {
                    core.limits = LIMITS;
                    core.ceiling = LIMITS.max_steps;
                    out = admit_family(core, &block);
                })
                .map_err(|e| format!("{e:?}"))?;
            assert!(
                out.is_err(),
                "expected rejection switches={switches:?} np={non_positive} bad_u={bad_universe}"
            );
            results.push(out);
        }
        assert_eq!(
            results.first(),
            results.get(1),
            "np={non_positive} bad_u={bad_universe}"
        );
    }
    Ok(())
}

#[test]
fn nested_poly_inductive_accepts_under_origin_minimum_budgets() -> Made<()> {
    let script = base_script()?;
    let mut ref_sess = Session::open(&script, NONE_SETUP).map_err(|e| format!("{e:?}"))?;
    ref_sess.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_ref = intern_name(&mut ref_sess, "u")?;
    let box_ref = intern_name(&mut ref_sess, "Box")?;
    let ctor_ref = intern_name(&mut ref_sess, "Box.mk")?;
    let block_ref = build_poly_nested_block(
        &mut ref_sess,
        NestedSpec {
            u_id: u_ref,
            box_name: box_ref,
            box_ctor: ctor_ref,
            pad_count: 8,
            pad_depth: 16,
            non_positive: false,
            bad_universe: false,
        },
    )?;

    let mut head_sess = Session::open(&script, ALL_SETUP).map_err(|e| format!("{e:?}"))?;
    head_sess.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_head = intern_name(&mut head_sess, "u")?;
    let box_head = intern_name(&mut head_sess, "Box")?;
    let ctor_head = intern_name(&mut head_sess, "Box.mk")?;
    let block_head = build_poly_nested_block(
        &mut head_sess,
        NestedSpec {
            u_id: u_head,
            box_name: box_head,
            box_ctor: ctor_head,
            pad_count: 8,
            pad_depth: 16,
            non_positive: false,
            bad_universe: false,
        },
    )?;

    let mut ref_steps = 0_u64;
    let mut ref_res = Ok(None);
    ref_sess
        .checker
        .inside(&mut ref_sess.own.store, |core| {
            core.limits = LIMITS;
            core.ceiling = LIMITS.max_steps;
            ref_res = admit_family(core, &block_ref);
            ref_steps = core.steps;
        })
        .map_err(|e| format!("{e:?}"))?;
    ref_res.map_err(|e| format!("ref failed: {e:?}"))?;

    let mut head_steps = 0_u64;
    let mut head_res = Ok(None);
    head_sess
        .checker
        .inside(&mut head_sess.own.store, |core| {
            let tight = Limits {
                max_steps: ref_steps,
                max_depth: LIMITS.max_depth,
                max_nodes: LIMITS.max_nodes,
            };
            core.limits = tight;
            core.ceiling = tight.max_steps;
            head_res = admit_family(core, &block_head);
            head_steps = core.steps;
        })
        .map_err(|e| format!("{e:?}"))?;
    head_res.map_err(|e| format!("head failed under ref_steps={ref_steps}: {e:?}"))?;
    assert!(head_steps <= ref_steps, "head={head_steps} ref={ref_steps}");

    let box_id_chk = head_sess
        .own
        .store
        .intern_name("Box")
        .ok_or_else(|| String::from("box"))?;
    let mut root_res = Ok(());
    head_sess
        .checker
        .inside(&mut head_sess.own.store, |core| {
            let res: Res<()> = (|| {
                let l_zero = core.levels.zero();
                let l_one = core.levels.succ(l_zero).ok_or(Fail::Nodes)?;
                let list_id = core.heap.terms.level_list(&[l_one])?;
                let (box_ty, root) = open_declared_type(core, box_id_chk, list_id)?;
                assert!(root != 0);
                let _ = box_ty;
                Ok(())
            })();
            root_res = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    root_res.map_err(|e| format!("{e:?}"))
}

fn push_balanced_sort_forall(
    session: &mut Session,
    level: LevelId,
    leaves: usize,
) -> Made<ExportId> {
    let mut layer = Vec::with_capacity(leaves);
    for _ in 0..leaves {
        layer.push(push_node(session, ExportNode::Sort(level))?);
    }
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len().saturating_add(1).wrapping_shr(1));
        let mut iter = layer.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                next.push(push_node(session, ExportNode::Forall(left, right))?);
            } else {
                next.push(left);
            }
        }
        layer = next;
    }
    layer
        .into_iter()
        .next()
        .ok_or_else(|| String::from("empty balanced tree"))
}

fn push_ordinary_imports(session: &mut Session, count: usize) -> Made<Vec<ExportId>> {
    let l0 = push_level(session, Level::Zero)?;
    let sort0 = push_node(session, ExportNode::Sort(l0))?;
    let mut cur = sort0;
    let mut items = Vec::with_capacity(count);
    for _ in 0..count {
        cur = push_node(session, ExportNode::Forall(sort0, cur))?;
        items.push(cur);
    }
    Ok(items)
}

#[test]
fn balanced_forall_65508_leaves_does_not_evict_import_cache() -> Made<()> {
    let script = Script::parse("(axiom H (w u) (-> (S w) (S u)))\n")?;
    let limits = Limits {
        max_steps: 295_545,
        max_depth: 32_768,
        max_nodes: 2_097_152,
    };
    let setup = Setup {
        switches: Switches::ALL,
        limits,
        v320: true,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let u_id = intern_name(&mut session, "u")?;
    let l_u = push_level(&mut session, Level::Param(u_id))?;
    let l_zero = push_level(&mut session, Level::Zero)?;
    let l_one = push_level(&mut session, Level::Succ(l_zero))?;
    let l_two = push_level(&mut session, Level::Succ(l_one))?;
    let ordinary = push_ordinary_imports(&mut session, 128)?;
    let big_dom = push_balanced_sort_forall(&mut session, l_u, 65_508)?;

    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.limits = limits;
                core.ceiling = limits.max_steps;
                for &expr in &ordinary {
                    let _ = core.imported(TermId(expr.0))?;
                }
                let import_before = core.import_cache.held();
                assert!(import_before >= 128);

                let root = make_root_for(core, "H", &[l_one, l_two])?;
                let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
                core.steps = 0;
                let first = instantiate_in_frame(
                    core,
                    TermId(big_dom.0),
                    &[],
                    root,
                    Some(&mut closed_cache),
                )?;
                for _ in 1..8_usize {
                    let again = instantiate_in_frame(
                        core,
                        TermId(big_dom.0),
                        &[],
                        root,
                        Some(&mut closed_cache),
                    )?;
                    assert_eq!(again, first);
                }
                let inst_steps = core.steps;
                assert!(
                    inst_steps <= 295_545,
                    "inst_steps={inst_steps} exceeded 295_545"
                );
                assert_eq!(
                    core.import_cache.held(),
                    import_before,
                    "closed instantiation cache must not pollute or evict core.import_cache"
                );

                core.steps = 0;
                for &expr in &ordinary {
                    let _ = core.imported(TermId(expr.0))?;
                }
                assert_eq!(
                    core.steps, 0,
                    "ordinary imports must remain cached without eviction"
                );
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}
