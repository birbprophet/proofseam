mod nested_builders_test;
mod nested_poly_test;
mod origin_and_random_test;
mod shared_dags_test;

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;

use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup, Store};
use super::super::state::{Core, Switches};
use super::super::table::index;
use super::super::term::{Node, TermId};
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
        let result = self.node(core, term, info.node(), depth, next);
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
            Node::App(f, x, _) => {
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
            Node::Lam(ty, body, _) => {
                let ty2 = self.at(core, ty, depth)?;
                let body2 = self.at(core, body, next)?;
                reuse_ref(
                    core,
                    term,
                    Node::lam(ty2, body2),
                    keep && ty2 == ty && body2 == body,
                )
            }
            Node::Pi(ty, body, _) => {
                let ty2 = self.at(core, ty, depth)?;
                let body2 = self.at(core, body, next)?;
                reuse_ref(
                    core,
                    term,
                    Node::pi(ty2, body2),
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
