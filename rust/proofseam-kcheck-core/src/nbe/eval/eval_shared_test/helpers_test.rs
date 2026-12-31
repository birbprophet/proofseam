use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::Res;
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::{Cell, Scope, Val};
use super::{
    WideSpec, bind_locals, build_let_dag, build_proj_dag, make_core, push_node, setup_base, term_of,
};
use crate::env::{Declaration, DeclarationHeader, InductiveFlags, RecursorRule};
use crate::expr::{ExportId, ExportNode, ExprId};
use crate::level::{Level, NameId};
use crate::limits::Limits;

pub(super) fn expr_of(tables: &Tables, id: ExportId) -> Made<ExprId> {
    tables
        .resolve_export(id)
        .ok_or_else(|| String::from("resolve_expr"))
}

pub(super) fn header(name: &str, ty: ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: String::from(name),
        level_params: Vec::new(),
        ty,
    }
}

pub(super) fn pair_decls(tables: &mut Tables, elem_ty: ExportId) -> Made<Vec<Declaration>> {
    let sort1 = {
        let zero = tables.push_level(Level::Zero).ok_or("zero")?;
        let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
        push_node(tables, ExportNode::Sort(one))?
    };
    let pair_name = tables.intern_name("Pair").ok_or("Pair")?;
    let mk_name = tables.intern_name("Pair.mk").ok_or("Pair.mk")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let pair_c = push_node(tables, ExportNode::Const(pair_name, empty))?;
    let mk_c = push_node(tables, ExportNode::Const(mk_name, empty))?;
    let bv0 = push_node(tables, ExportNode::BVar(0))?;
    let bv1 = push_node(tables, ExportNode::BVar(1))?;
    let bv2 = push_node(tables, ExportNode::BVar(2))?;
    let mk_ty_1 = push_node(tables, ExportNode::Forall(elem_ty, pair_c))?;
    let mk_ty = push_node(tables, ExportNode::Forall(elem_ty, mk_ty_1))?;

    let u = tables.intern_name("u").ok_or("u")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let sort_u = push_node(tables, ExportNode::Sort(pu))?;
    let motive_ty = push_node(tables, ExportNode::Forall(pair_c, sort_u))?;
    let mk_ab = {
        let t = push_node(tables, ExportNode::App(mk_c, bv1))?;
        push_node(tables, ExportNode::App(t, bv0))?
    };
    let motive_mk = push_node(tables, ExportNode::App(bv2, mk_ab))?;
    let minor_1 = push_node(tables, ExportNode::Forall(elem_ty, motive_mk))?;
    let minor_ty = push_node(tables, ExportNode::Forall(elem_ty, minor_1))?;
    let motive_t = push_node(tables, ExportNode::App(bv2, bv0))?;
    let rec_tail = push_node(tables, ExportNode::Forall(pair_c, motive_t))?;
    let rec_1 = push_node(tables, ExportNode::Forall(minor_ty, rec_tail))?;
    let rec_ty = push_node(tables, ExportNode::Forall(motive_ty, rec_1))?;
    let rhs_app = {
        let t = push_node(tables, ExportNode::App(bv2, bv1))?;
        push_node(tables, ExportNode::App(t, bv0))?
    };
    let rhs_1 = push_node(tables, ExportNode::Lam(elem_ty, rhs_app))?;
    let rhs_2 = push_node(tables, ExportNode::Lam(elem_ty, rhs_1))?;
    let rhs_3 = push_node(tables, ExportNode::Lam(minor_ty, rhs_2))?;
    let rhs = push_node(tables, ExportNode::Lam(motive_ty, rhs_3))?;

    Ok(vec![
        Declaration::Inductive {
            header: header("Pair", expr_of(tables, sort1)?),
            is_unsafe: false,
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            all: vec![String::from("Pair")],
            ctors: vec![String::from("Pair.mk")],
            is_rec: false,
            is_reflexive: false,
            flags: InductiveFlags::V320 {
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            },
        },
        Declaration::Constructor {
            header: header("Pair.mk", expr_of(tables, mk_ty)?),
            is_unsafe: false,
            induct: String::from("Pair"),
            cidx: 0,
            num_params: 0,
            num_fields: 2,
        },
        Declaration::Recursor {
            header: DeclarationHeader {
                name: String::from("Pair.rec"),
                level_params: vec![String::from("u")],
                ty: expr_of(tables, rec_ty)?,
            },
            is_unsafe: false,
            all: vec![String::from("Pair")],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: String::from("Pair.mk"),
                nfields: 2,
                rhs: expr_of(tables, rhs)?,
            }],
            k: false,
        },
    ])
}

pub(super) struct CheckerFixture {
    pub(super) tables: Tables,
    pub(super) pair_list: Vec<Declaration>,
    pub(super) axioms: [(&'static str, ExprId); 3],
    pub(super) lhs_name: NameId,
    pub(super) lhs_ty: ExportId,
    pub(super) lhs_lam: ExportId,
    pub(super) ok_name: NameId,
    pub(super) ok_ty: ExportId,
    pub(super) ok_val: ExportId,
    pub(super) bad_conv_name: NameId,
    pub(super) bad_conv_ty: ExportId,
    pub(super) bad_ty_name: NameId,
    pub(super) bad_ty: ExportId,
}

pub(super) fn build_pure_wide_dag(tables: &mut Tables, spec: &WideSpec) -> Made<ExportId> {
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(tables, ExportNode::Const(spec.comb, empty))?;
    let bv0 = push_node(tables, ExportNode::BVar(0))?;
    let mut seed = bv0;
    for idx in 1..spec.free_count {
        let bv = push_node(tables, ExportNode::BVar(idx))?;
        let a = push_node(tables, ExportNode::App(f, seed))?;
        seed = push_node(tables, ExportNode::App(a, bv))?;
    }
    if let Some(far) = spec.far_var {
        let bv = push_node(tables, ExportNode::BVar(far))?;
        let a = push_node(tables, ExportNode::App(f, seed))?;
        seed = push_node(tables, ExportNode::App(a, bv))?;
    }
    let mut cur = if let Some(struct_name) = spec.use_proj {
        push_node(tables, ExportNode::Proj(struct_name, 0, seed))?
    } else {
        push_node(tables, ExportNode::Let(spec.ty, seed, bv0))?
    };
    for _ in 0..spec.depth {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let b = push_node(tables, ExportNode::App(a, cur))?;
        cur = if let Some(struct_name) = spec.use_proj {
            push_node(tables, ExportNode::Proj(struct_name, 0, b))?
        } else {
            push_node(tables, ExportNode::Let(spec.ty, b, bv0))?
        };
    }
    Ok(cur)
}

pub(super) fn far_key(id: u32, len: usize, twist: u32) -> Vec<u32> {
    (0..len)
        .map(|at| {
            let at = u32::try_from(at).unwrap_or(u32::MAX);
            if at == 0 {
                id
            } else if at.trailing_zeros() >= 3 {
                0
            } else {
                id.wrapping_mul(0x9e37).wrapping_add(at).wrapping_add(twist)
            }
        })
        .collect()
}

pub(super) fn target_far(
    recall: &super::super::super::recall::Recall,
    deep: bool,
) -> &super::super::super::recall::SoftFar {
    if deep {
        &recall.soft_deep
    } else {
        &recall.soft_far
    }
}

pub(super) fn target_far_mut(
    recall: &mut super::super::super::recall::Recall,
    deep: bool,
) -> &mut super::super::super::recall::SoftFar {
    if deep {
        &mut recall.soft_deep
    } else {
        &mut recall.soft_far
    }
}

pub(super) fn store_into(
    sf: &mut super::super::super::recall::SoftFar,
    key: &[u32],
    hash: u32,
    value: Val,
    pending: bool,
) -> bool {
    let base = sf.buf.len();
    sf.buf.extend_from_slice(key);
    let end = sf.buf.len();
    let evicted = super::super::shared::store_far(sf, (base, end), hash, value, pending);
    sf.buf.truncate(base);
    evicted
}

pub(super) fn wrapped_dag(
    range: u32,
    wrappers: u32,
    is_proj: bool,
) -> Made<(Tables, Library, TermId, TermId)> {
    let (mut tables, library, comb, pair, prop) = setup_base(LIMITS)?;
    let far = range.saturating_sub(1);
    let mut root = if is_proj {
        build_proj_dag(&mut tables, comb, pair, far, 23)?
    } else {
        build_let_dag(&mut tables, comb, prop, far, 23)?
    };
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    for _ in 0..wrappers {
        let _ = push_node(&mut tables, ExportNode::App(prop, root))?;
        root = if is_proj {
            push_node(&mut tables, ExportNode::Proj(pair, 0, root))?
        } else {
            push_node(&mut tables, ExportNode::Let(prop, root, body))?
        };
    }
    let _ = push_node(&mut tables, ExportNode::App(root, root))?;
    let term = term_of(&tables, root)?;
    let ty = term_of(&tables, prop)?;
    Ok((tables, library, term, ty))
}

pub(super) fn wrapped_scope(core: &mut Core<'_>, ty: TermId, range: u32) -> Made<Scope> {
    core.eval(ty, &Scope::empty())
        .and_then(|val| bind_locals(core, range, val))
        .map_err(|e| format!("{e:?}"))
}

pub(super) fn fill_primary_to(
    sf: &mut super::super::super::recall::SoftFar,
    target: usize,
    value: Val,
) -> Made<()> {
    for id in 1_u32.. {
        let left = target.saturating_sub(sf.words.len());
        if left == 0 {
            return Ok(());
        }
        let key = far_key(id, left.min(512), 0);
        assert!(!store_into(sf, &key, id.wrapping_mul(3), value, false));
    }
    Err(String::from("primary fill"))
}

pub(super) fn fill_active_tables(core: &mut Core<'_>) -> Made<()> {
    use super::super::shared::ACTIVE_FRAME;
    for table in [true, false] {
        let sf = target_far_mut(&mut core.caches.recall, table);
        let live = u32::try_from(sf.buf_cap()).map_err(|_| "live")?;
        sf.buf.push(ACTIVE_FRAME | live);
    }
    Ok(())
}

pub(super) fn pure_proj_spine(
    tables: &mut Tables,
    struct_name: NameId,
    root: ExportId,
    depth: usize,
) -> Made<Vec<ExportId>> {
    let mut ids = Vec::with_capacity(depth.saturating_add(1));
    let mut cur = root;
    ids.push(cur);
    for _ in 0..depth {
        cur = push_node(tables, ExportNode::Proj(struct_name, 0, cur))?;
        ids.push(cur);
    }
    Ok(ids)
}

pub(super) fn min_nodes_for<F>(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    mut run: F,
) -> Made<u32>
where
    F: FnMut(&mut Core<'_>, &Tables) -> Res<Val>,
{
    let mut best = None;
    let mut lo = 0_u32;
    let mut hi = limits.max_nodes;
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let trial = Limits {
            max_nodes: mid,
            ..limits
        };
        let mut probe = make_core(tables, library, trial, switches);
        if run(&mut probe, tables).is_ok() {
            best = Some(mid);
            let Some(next) = mid.checked_sub(1) else {
                break;
            };
            hi = next;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    best.ok_or_else(|| String::from("min_nodes"))
}

pub(super) fn wrapped_scope_res(core: &mut Core<'_>, ty: TermId, range: u32) -> Res<Scope> {
    core.eval(ty, &Scope::empty())
        .and_then(|val| bind_locals(core, range, val))
}

pub(super) fn build_proj_chain(
    core: &mut Core<'_>,
    base: Val,
    struct_name: NameId,
    other_name: NameId,
    depth: usize,
    bad_name_at: Option<usize>,
    bad_idx_at: Option<usize>,
) -> Res<Val> {
    let mut cur = base;
    for step in 0..depth {
        let name = if bad_name_at == Some(step) {
            other_name
        } else {
            struct_name
        };
        let idx = u32::from(bad_idx_at == Some(step));
        cur = core.heap.make(Cell::Proj {
            name,
            idx,
            value: cur,
        })?;
    }
    Ok(cur)
}

pub(super) fn push_mixed_big_term(
    tables: &mut Tables,
    v0: ExportId,
    v1: ExportId,
    proj_v0: ExportId,
) -> Made<(ExportId, TermId)> {
    let mut big_spine = v0;
    for step in 0..5 {
        big_spine = push_node(
            tables,
            ExportNode::App(big_spine, if step % 2 == 0 { v1 } else { v0 }),
        )?;
    }
    let big_exp = push_node(tables, ExportNode::App(big_spine, proj_v0))?;
    Ok((big_exp, term_of(tables, big_exp)?))
}
