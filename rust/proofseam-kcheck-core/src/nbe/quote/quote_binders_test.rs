use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Side, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use super::super::words::Word;
use super::{BinderView, LocalIndex};
use crate::level::NameId;
use crate::limits::Limits;

const FAMILIES: &str = include_str!("../model/families.tape");

const BIG_LIMITS: Limits = Limits {
    max_steps: 50_000_000,
    max_depth: 65_536,
    max_nodes: 1 << 22,
};

const SMALL_DEPTH_LIMITS: Limits = Limits {
    max_steps: 50_000_000,
    max_depth: 16,
    max_nodes: 1 << 22,
};

const CORE_DEFAULT_DEPTH: u32 = 512;

fn without_quote_cache() -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(7)))
}

#[derive(Clone, Copy)]
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u32(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        u32::try_from(self.0 & u64::from(u32::MAX)).unwrap_or(0)
    }

    fn below(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        let val = usize::try_from(self.next_u32()).unwrap_or(0);
        val.checked_rem(bound).unwrap_or(0)
    }
}

fn quote_ref(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let known = core.caches.get(Side::Quote, at);
    if known != Val::NONE {
        return Ok(TermId(known.0));
    }
    core.tick()?;
    core.enter()?;
    let vars = core.heap.vars_len();
    let result = quote_cell_ref(core, at);
    core.heap.truncate_vars(vars);
    core.leave();
    let result = result?;
    core.caches.set(Side::Quote, at, Val(result.0));
    Ok(result)
}

fn quote_cell_ref(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let node = match core.heap.cell(at) {
        Cell::App { .. } | Cell::AppStep { .. } => return quote_spine_ref(core, at),
        Cell::Const { name, levels } => Node::Const { name, levels },
        Cell::Sort(level) => Node::Sort(level),
        Cell::Local { .. } => return core.local_term(at),
        Cell::Nat(id) => Node::Nat(id),
        Cell::Str(id) => Node::Str(id),
        Cell::Bytes(id) => Node::Bytes(id),
        Cell::Proj { name, idx, value } => Node::Proj {
            name,
            idx,
            value: quote_ref(core, value)?,
        },
        cell @ (Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)) => {
            let is_lam = matches!(cell, Cell::Lam { .. });
            let domain = core.domain(at)?;
            let local = core.open_with(&[at], domain)?;
            let next = core.codomain(at, local)?;
            if core.caches.get(Side::Quote, next) != Val::NONE
                || !matches!(
                    core.heap.cell(next),
                    Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)
                )
            {
                let body = quote_ref(core, next)?;
                let body = abstracted_ref(core, body, &[local.0])?;
                let ty = quote_ref(core, domain)?;
                if is_lam {
                    Node::Lam(ty, body)
                } else {
                    Node::Pi(ty, body)
                }
            } else {
                return quote_binders_ref(core, is_lam, domain, local, next);
            }
        }
        Cell::Thunk { .. } | Cell::Void | Cell::Erased => return Err(Fail::Invalid.into()),
    };
    core.make(node)
}

fn quote_spine_ref(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let (mut base, mut known, mut steps) = (at, Val::NONE, Vec::new());
    while known == Val::NONE
        && let Cell::AppStep { prev, arg, .. } = core.heap.cell(base)
    {
        steps.push((base, arg));
        base = prev;
        known = core.caches.get(Side::Quote, base);
    }
    let (mut term, flat) = if known == Val::NONE {
        (
            quote_ref(core, core.heap.head(base))?,
            core.heap.app_arity(base),
        )
    } else {
        (TermId(known.0), 0)
    };
    let cost = core.heap.app_arity(at).saturating_sub(1);
    core.spend(u64::try_from(cost).map_err(|_| Fail::Nodes)?)?;
    for past in (0..flat).rev() {
        let arg = quote_ref(core, core.heap.app_arg(base, past).ok_or(Fail::Invalid)?)?;
        term = core.heap.terms.app(term, arg)?;
    }
    if known == Val::NONE && !steps.is_empty() {
        core.caches.set(Side::Quote, base, Val(term.0));
    }
    while let Some((step, arg)) = steps.pop() {
        let arg = quote_ref(core, arg)?;
        term = core.heap.terms.app(term, arg)?;
        core.caches.set(Side::Quote, step, Val(term.0));
    }
    Ok(term)
}

fn quote_binders_ref(
    core: &mut Core<'_>,
    first_lam: bool,
    first_domain: Val,
    first_local: Val,
    mut cur: Val,
) -> Res<TermId> {
    let mut binders = vec![(first_lam, first_domain)];
    let mut locals = vec![first_local.0];
    let mut min_levels = vec![core.heap.level(first_local).max(1)];
    let mut entered = 0_u32;
    let outcome = (|| -> Res<TermId> {
        loop {
            core.tick()?;
            core.enter()?;
            entered = entered.wrapping_add(1);
            let is_lam = matches!(core.heap.cell(cur), Cell::Lam { .. });
            let domain = core.domain(cur)?;
            let local = core.open_with(&[cur], domain)?;
            let next = core.codomain(cur, local)?;
            let local_level = core.heap.level(local).max(1);
            let next_min = min_levels
                .last()
                .copied()
                .unwrap_or(local_level)
                .min(local_level);
            binders.push((is_lam, domain));
            locals.push(local.0);
            min_levels.push(next_min);
            cur = next;
            if core.caches.get(Side::Quote, cur) != Val::NONE
                || !matches!(
                    core.heap.cell(cur),
                    Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)
                )
            {
                break;
            }
        }
        let body = quote_ref(core, cur)?;
        let mut lookup = LocalIndex::build(&locals)?;
        let min_level = min_levels.last().copied().unwrap_or(1);
        let mut body = abstracted_with_ref(
            core,
            body,
            BinderView::local(&locals, min_level, lookup.as_ref()),
        )?;
        while let Some((is_lam, domain)) = binders.pop() {
            if let Some(popped) = locals.pop()
                && let Some(lookup) = &mut lookup
            {
                lookup.pop(popped);
            }
            min_levels.pop();
            let ty = quote_ref(core, domain)?;
            if !binders.is_empty() {
                core.leave();
                entered = entered.wrapping_sub(1);
            }
            let ty = match min_levels.last().copied() {
                Some(min_level) => abstracted_with_ref(
                    core,
                    ty,
                    BinderView::local(&locals, min_level, lookup.as_ref()),
                )?,
                None => ty,
            };
            body = core.make(if is_lam {
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            })?;
        }
        Ok(body)
    })();
    for _ in 0..entered {
        core.leave();
    }
    outcome
}

fn abstracted_ref(core: &mut Core<'_>, term: TermId, locals: &[u32]) -> Res<TermId> {
    let min_level = locals
        .iter()
        .map(|&id| core.heap.level(Val(id)))
        .min()
        .unwrap_or(0)
        .max(1);
    if core.heap.terms.level(term) < min_level || locals.is_empty() {
        return Ok(term);
    }
    let lookup = LocalIndex::build(locals)?;
    abstracted_with_ref(
        core,
        term,
        BinderView::local(locals, min_level, lookup.as_ref()),
    )
}

fn abstracted_with_ref(core: &mut Core<'_>, term: TermId, view: BinderView<'_>) -> Res<TermId> {
    let level = core.heap.terms.level(term);
    let empty = view.locals.is_empty() && view.outer.is_none_or(|(outer, _)| outer.is_empty());
    if level == 0 || empty || level < view.min_level {
        return Ok(term);
    }
    core.quote_map.begin();
    abstract_at_ref(core, term, view, 0)
}

fn abstract_at_ref(
    core: &mut Core<'_>,
    term: TermId,
    view: BinderView<'_>,
    depth: u32,
) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    if core.heap.terms.level(term) < view.min_level {
        return Ok(term);
    }
    let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
    if let Some(known) = core.quote_map.find(term, next) {
        return Ok(known);
    }
    core.tick()?;
    core.enter()?;
    let result = (|| -> Res<TermId> {
        match info.node {
            Node::FVar { id, .. } => match view.position(id)? {
                Some(at) => core.make(Node::BVar(depth.checked_add(at).ok_or(Fail::Nodes)?)),
                None => Ok(term),
            },
            Node::App(f, x) => {
                let f2 = abstract_at_ref(core, f, view, depth)?;
                let x2 = abstract_at_ref(core, x, view, depth)?;
                if f2 == f && x2 == x {
                    Ok(term)
                } else {
                    core.heap.terms.app(f2, x2)
                }
            }
            Node::Proj { name, idx, value } => {
                let next_val = abstract_at_ref(core, value, view, depth)?;
                if next_val == value {
                    Ok(term)
                } else {
                    core.make(Node::Proj {
                        name,
                        idx,
                        value: next_val,
                    })
                }
            }
            Node::Lam(ty, body) | Node::Pi(ty, body) => {
                let ty2 = abstract_at_ref(core, ty, view, depth)?;
                let body2 = abstract_at_ref(core, body, view, next)?;
                let node = if matches!(info.node, Node::Lam(..)) {
                    Node::Lam(ty2, body2)
                } else {
                    Node::Pi(ty2, body2)
                };
                if ty2 == ty && body2 == body {
                    Ok(term)
                } else {
                    core.make(node)
                }
            }
            Node::Let(ty, value, body) => {
                let ty2 = abstract_at_ref(core, ty, view, depth)?;
                let val2 = abstract_at_ref(core, value, view, depth)?;
                let body2 = abstract_at_ref(core, body, view, next)?;
                if ty2 == ty && val2 == value && body2 == body {
                    Ok(term)
                } else {
                    core.make(Node::Let(ty2, val2, body2))
                }
            }
            _ => Ok(term),
        }
    })();
    core.leave();
    let result = result?;
    core.quote_map.note(term, next, result);
    Ok(result)
}

fn with_session<T>(
    switches: Switches,
    limits: Limits,
    f: impl FnOnce(&mut Core<'_>, NameId) -> Made<T>,
) -> Made<T> {
    let script = Script::parse(FAMILIES)?;
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let vec_name = session.own.store.intern_name("Vec").ok_or("missing Vec")?;
    let own = &mut session.own.store;
    let mut outcome: Made<Option<T>> = Ok(None);
    session
        .checker
        .inside(own, |core| {
            outcome = f(core, vec_name).map(Some);
        })
        .map_err(|err| format!("{err:?}"))?;
    outcome?.ok_or_else(|| String::from("missing result"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Measure {
    term: TermId,
    steps: u64,
    terms: u32,
    cells: u32,
    depth_after: u32,
    vars_after: usize,
    cached: Val,
}

fn measure_quote(core: &mut Core<'_>, val: Val, use_ref: bool) -> Res<Measure> {
    let vars_before = core.heap.vars_len();
    let steps_before = core.steps;
    let terms_before = core.heap.terms.scratch_len();
    let cells_before = core.heap.size();
    let term = if use_ref {
        quote_ref(core, val)?
    } else {
        core.quote(val)?
    };
    Ok(Measure {
        term,
        steps: core.steps.saturating_sub(steps_before),
        terms: u32::try_from(core.heap.terms.scratch_len().saturating_sub(terms_before))
            .unwrap_or(0),
        cells: u32::try_from(core.heap.size().saturating_sub(cells_before)).unwrap_or(0),
        depth_after: core.depth,
        vars_after: core.heap.vars_len().saturating_sub(vars_before),
        cached: core.caches.get(Side::Quote, val),
    })
}

fn fresh_core<'a>(base: &Core<'a>, limits: Limits, switches: Switches) -> Core<'a> {
    let mut core = Core::new(base.tables, base.library, limits, switches, base.v320, None);
    core.look_back(base.visible);
    core
}

fn build_mixed_telescope(
    core: &mut Core<'_>,
    vec_name: NameId,
    rng: &mut Rng,
    len: usize,
    include_let: bool,
) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let vec_const = core.con(vec_name, &[])?;
    let outer_n = core.var(nat)?;
    let outer_vec = core.app(vec_const, outer_n)?;
    let mut kinds = Vec::with_capacity(len);
    let mut nat_positions = Vec::new();
    let mut domains = Vec::with_capacity(len);
    for idx in 0..len {
        let is_lam = rng.below(2) == 0;
        kinds.push(is_lam);
        let choice = rng.below(4);
        let domain = if choice == 0 || nat_positions.is_empty() {
            if rng.below(2) == 0 {
                nat_positions.push(idx);
                nat
            } else {
                outer_vec
            }
        } else if choice == 1 {
            outer_vec
        } else if choice == 2 {
            let target = nat_positions
                .get(rng.below(nat_positions.len()))
                .copied()
                .unwrap_or(0);
            let dist = u32::try_from(idx.saturating_sub(target).saturating_sub(1)).unwrap_or(0);
            let bvar = core.make(Node::BVar(dist))?;
            core.app(vec_const, bvar)?
        } else {
            let target = nat_positions
                .get(rng.below(nat_positions.len()))
                .copied()
                .unwrap_or(0);
            let dist = u32::try_from(idx.saturating_sub(target).saturating_sub(1)).unwrap_or(0);
            let bvar = core.make(Node::BVar(dist))?;
            let applied = core.app(vec_const, bvar)?;
            let proj = core.make(Node::Proj {
                name: vec_name,
                idx: 0,
                value: applied,
            })?;
            core.app(applied, proj)?
        };
        domains.push(domain);
    }
    let mut term = if let Some(&target) = nat_positions.first() {
        let dist = u32::try_from(len.saturating_sub(target).saturating_sub(1)).unwrap_or(0);
        let bvar = core.make(Node::BVar(dist))?;
        let leaf = core.app(vec_const, bvar)?;
        let paired = core.app(leaf, leaf)?;
        if include_let {
            let inner = core.make(Node::BVar(0))?;
            let body = core.app(inner, paired)?;
            core.make(Node::Let(nat, bvar, body))?
        } else {
            paired
        }
    } else {
        outer_vec
    };
    for (&is_lam, &domain) in kinds.iter().zip(domains.iter()).rev() {
        term = core.make(if is_lam {
            Node::Lam(domain, term)
        } else {
            Node::Pi(domain, term)
        })?;
    }
    Ok(term)
}

fn build_deep_pi_term(core: &mut Core<'_>, vec_name: NameId, depth: usize) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let vec_const = core.con(vec_name, &[])?;
    let last_dist = u32::try_from(depth.saturating_sub(1)).unwrap_or(0);
    let body_bvar = core.make(Node::BVar(last_dist))?;
    let mut term = core.app(vec_const, body_bvar)?;
    for idx in (1..depth).rev() {
        let dist = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
        let bvar = core.make(Node::BVar(dist))?;
        let domain = core.app(vec_const, bvar)?;
        term = core.make(Node::Pi(domain, term))?;
    }
    core.make(Node::Pi(nat, term))
}

fn build_deep_lam_term(core: &mut Core<'_>, vec_name: NameId, depth: usize) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let vec_const = core.con(vec_name, &[])?;
    let last_dist = u32::try_from(depth.saturating_sub(1)).unwrap_or(0);
    let body_bvar = core.make(Node::BVar(last_dist))?;
    let mut term = core.app(vec_const, body_bvar)?;
    for idx in (1..depth).rev() {
        let dist = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
        let bvar = core.make(Node::BVar(dist))?;
        let domain = core.app(vec_const, bvar)?;
        term = core.make(Node::Lam(domain, term))?;
    }
    core.make(Node::Lam(nat, term))
}

fn build_const_telescope(core: &mut Core<'_>, depth: usize, is_lam: bool) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let mut term = nat;
    for _ in 0..depth {
        term = core.make(if is_lam {
            Node::Lam(nat, term)
        } else {
            Node::Pi(nat, term)
        })?;
    }
    Ok(term)
}

fn build_self_application(core: &mut Core<'_>) -> Res<TermId> {
    let nat = core.word_app(Word::Nat, &[])?;
    let x = core.make(Node::BVar(1))?;
    let xx = core.app(x, x)?;
    let lam_y = core.make(Node::Lam(nat, xx))?;
    let f = core.make(Node::Lam(nat, lam_y))?;
    let b0 = core.make(Node::BVar(0))?;
    let ff = core.app(b0, b0)?;
    core.make(Node::Let(nat, f, ff))
}

fn build_deep_abstract_dag(
    core: &mut Core<'_>,
    vec_name: NameId,
    depth: usize,
) -> Made<(TermId, Vec<u32>, u32)> {
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let mut locals = Vec::with_capacity(4);
    let mut min_level = u32::MAX;
    for _ in 0..4_usize {
        let var = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let Node::FVar { id, level } = core.node(var) else {
            return Err(String::from("expected fvar"));
        };
        locals.push(id);
        min_level = min_level.min(level.max(1));
    }
    let fvar0 = core
        .local_term(Val(*locals.first().ok_or("missing local")?))
        .map_err(|e| format!("{e:?}"))?;
    let fvar3 = core
        .local_term(Val(*locals.last().ok_or("missing local")?))
        .map_err(|e| format!("{e:?}"))?;
    let mut term = core.app(fvar0, fvar3).map_err(|e| format!("{e:?}"))?;
    for idx in 0..depth {
        let branch = idx & 3;
        term = match branch {
            0 => core.make(Node::Pi(nat, term)),
            1 => core.make(Node::Lam(fvar0, term)),
            2 => core.make(Node::Let(nat, fvar3, term)),
            _ => {
                let proj = core.make(Node::Proj {
                    name: vec_name,
                    idx: 0,
                    value: term,
                });
                match proj {
                    Ok(p) => core.app(vec_const, p),
                    Err(e) => Err(e),
                }
            }
        }
        .map_err(|e| format!("{e:?}"))?;
    }
    Ok((term, locals, min_level))
}

fn find_min_depth_for_quote(
    base: &Core<'_>,
    switches: Switches,
    use_ref: bool,
    upper: u32,
    build: &dyn Fn(&mut Core<'_>) -> Res<Val>,
) -> Made<u32> {
    let run = |cap: u32| -> Res<bool> {
        let mut core = fresh_core(base, BIG_LIMITS, switches);
        let val = build(&mut core)?;
        let vars_before = core.heap.vars_len();
        core.limits = Limits {
            max_depth: cap,
            ..BIG_LIMITS
        };
        core.depth = 0;
        let res = if use_ref {
            quote_ref(&mut core, val)
        } else {
            core.quote(val)
        };
        assert_eq!(core.depth, 0, "depth leaked at cap={cap}");
        assert_eq!(
            core.heap.vars_len(),
            vars_before,
            "vars leaked at cap={cap}"
        );
        match res {
            Ok(_) => Ok(true),
            Err(Code::DEPTH) => {
                assert_eq!(core.caches.get(Side::Quote, val), Val::NONE);
                Ok(false)
            }
            Err(err) => Err(err),
        }
    };
    let (mut lo, mut hi) = (0_u32, upper);
    while lo < hi {
        let mid = lo.midpoint(hi);
        if run(mid).map_err(|e| format!("{e:?}"))? {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    assert!(
        run(lo).map_err(|e| format!("{e:?}"))?,
        "no depth <= {upper} accepted"
    );
    assert!(
        lo == 0 || !run(lo.saturating_sub(1)).map_err(|e| format!("{e:?}"))?,
        "depth cliff failed at {lo}"
    );
    Ok(lo)
}

fn find_min_nodes_for_quote(
    base: &Core<'_>,
    switches: Switches,
    use_ref: bool,
    upper: u32,
    build: &dyn Fn(&mut Core<'_>) -> Res<Val>,
) -> Made<u32> {
    let nodes_err = Code::from(Fail::Nodes);
    let run = |cap: u32| -> Res<bool> {
        let limits = Limits {
            max_nodes: cap,
            ..BIG_LIMITS
        };
        let mut core = fresh_core(base, limits, switches);
        let vars_before = core.heap.vars_len();
        let res = match build(&mut core) {
            Ok(val) => {
                let q_vars = core.heap.vars_len();
                let out = if use_ref {
                    quote_ref(&mut core, val)
                } else {
                    core.quote(val)
                };
                assert_eq!(core.depth, 0, "depth leaked at max_nodes={cap}");
                assert_eq!(
                    core.heap.vars_len(),
                    q_vars,
                    "vars leaked at max_nodes={cap}"
                );
                if out.is_err() {
                    assert_eq!(core.caches.get(Side::Quote, val), Val::NONE);
                }
                out
            }
            Err(err) => {
                assert_eq!(
                    core.depth, 0,
                    "depth leaked during build at max_nodes={cap}"
                );
                assert_eq!(
                    core.heap.vars_len(),
                    vars_before,
                    "vars leaked during build at max_nodes={cap}"
                );
                Err(err)
            }
        };
        match res {
            Ok(_) => Ok(true),
            Err(err) if err == nodes_err => Ok(false),
            Err(err) => Err(err),
        }
    };
    let (mut lo, mut hi) = (0_u32, upper);
    while lo < hi {
        let mid = lo.midpoint(hi);
        if run(mid).map_err(|e| format!("{e:?}"))? {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    assert!(
        run(lo).map_err(|e| format!("{e:?}"))?,
        "no max_nodes <= {upper} accepted"
    );
    assert!(
        lo == 0 || !run(lo.saturating_sub(1)).map_err(|e| format!("{e:?}"))?,
        "max_nodes cliff failed at {lo}"
    );
    Ok(lo)
}

fn assert_step_cliff(
    core: &mut Core<'_>,
    val: Val,
    exact_steps: u64,
    build: impl Fn(&mut Core<'_>) -> Made<Val>,
) -> Made<()> {
    let saved_limits = core.limits;
    let saved_steps = core.steps;
    let saved_ceiling = core.ceiling;
    let vars_before = core.heap.vars_len();
    core.caches.set(Side::Quote, val, Val::NONE);
    let exact_cap = saved_steps.saturating_add(exact_steps);
    core.limits = Limits {
        max_steps: exact_cap,
        ..saved_limits
    };
    core.ceiling = exact_cap;
    let ok = core.quote(val);
    assert!(ok.is_ok(), "exact_steps={exact_steps} failed: {ok:?}");
    assert_eq!(core.depth, 0);
    assert_eq!(core.heap.vars_len(), vars_before);

    if exact_steps > 0 {
        core.reset();
        core.limits = saved_limits;
        core.ceiling = saved_limits.max_steps;
        let fresh = build(core)?;
        let fresh_vars = core.heap.vars_len();
        let short_cap = core.steps.saturating_add(exact_steps.saturating_sub(1));
        core.limits = Limits {
            max_steps: short_cap,
            ..saved_limits
        };
        core.ceiling = short_cap;
        let err = core.quote(fresh);
        assert_eq!(err, Err(Code::STEPS));
        assert_eq!(core.depth, 0);
        assert_eq!(core.heap.vars_len(), fresh_vars);
        assert_eq!(core.caches.get(Side::Quote, fresh), Val::NONE);
    }
    core.steps = saved_steps;
    core.ceiling = saved_ceiling;
    core.limits = saved_limits;
    Ok(())
}

fn measure_mixed_case(
    switches: Switches,
    seed_rng: Rng,
    len: usize,
    include_let: bool,
    use_ref: bool,
) -> Made<(Measure, u32, u32)> {
    let depth_upper = u32::try_from(len.saturating_add(16)).unwrap_or(64);
    let nodes_upper = u32::try_from(len.saturating_mul(16).saturating_add(256)).unwrap_or(4096);
    with_session(switches, BIG_LIMITS, |core, vec_name| {
        let build_val = |c: &mut Core<'_>| -> Res<Val> {
            let mut r = seed_rng;
            let term = build_mixed_telescope(c, vec_name, &mut r, len, include_let)?;
            c.open_term(term)
        };
        let mut r1 = seed_rng;
        let term = build_mixed_telescope(core, vec_name, &mut r1, len, include_let)
            .map_err(|e| format!("{e:?}"))?;
        let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
        let m = measure_quote(core, val, use_ref).map_err(|e| format!("{e:?}"))?;
        if !include_let {
            assert_eq!(m.term, term, "len={len} let={include_let} {switches:?}");
        }
        assert_eq!(m.depth_after, 0);
        assert_eq!(m.vars_after, 0);
        if !use_ref {
            if switches.has(7) {
                assert_eq!(m.cached, Val(m.term.0));
            } else {
                assert_eq!(m.cached, Val::NONE);
            }
        }
        let min_d = find_min_depth_for_quote(core, switches, use_ref, depth_upper, &build_val)?;
        let min_n = find_min_nodes_for_quote(core, switches, use_ref, nodes_upper, &build_val)?;
        if !use_ref {
            assert_step_cliff(core, val, m.steps, |c| {
                build_val(c).map_err(|e| format!("{e:?}"))
            })?;
        }
        Ok((m, min_d, min_n))
    })
}

#[test]
fn iterative_quote_and_abstract_match_recursive_reference_and_cliffs() -> Made<()> {
    let mut rng = Rng::new(0x277e_76c3_953a_cbf9);
    for len in [1_usize, 2, 15, 16, 17, 32, 48] {
        for include_let in [false, true] {
            let seed_rng = rng;
            let mut pr_all = None;
            let mut pr_none = None;
            for switches in [Switches::ALL, Switches::NONE, without_quote_cache()] {
                let (pr, pr_d, pr_n) =
                    measure_mixed_case(switches, seed_rng, len, include_let, false)?;
                let (rf, ref_d, ref_n) =
                    measure_mixed_case(switches, seed_rng, len, include_let, true)?;
                assert_eq!(pr.term, rf.term);
                assert_eq!(
                    pr.steps, rf.steps,
                    "steps len={len} let={include_let} {switches:?} pr={pr:?} rf={rf:?}"
                );
                assert_eq!(
                    pr.terms, rf.terms,
                    "terms len={len} let={include_let} {switches:?} pr={pr:?} rf={rf:?}"
                );
                assert_eq!(
                    pr.cells, rf.cells,
                    "cells len={len} let={include_let} {switches:?} pr={pr:?} rf={rf:?}"
                );
                assert!(
                    pr_d <= ref_d,
                    "depth len={len} let={include_let} {switches:?} pr_d={pr_d} ref_d={ref_d}"
                );
                assert_eq!(
                    pr_n, ref_n,
                    "nodes len={len} let={include_let} {switches:?} pr_n={pr_n} ref_n={ref_n}"
                );
                if switches == Switches::ALL {
                    pr_all = Some((pr, pr_d, pr_n, ref_n));
                } else if switches == Switches::NONE {
                    pr_none = Some((pr, pr_d, pr_n, ref_n));
                }
            }
            let _ = rng.next_u32();
            let (all_m, all_d, all_n, all_ref_n) = pr_all.ok_or("missing ALL")?;
            let (none_m, none_d, none_n, none_ref_n) = pr_none.ok_or("missing NONE")?;
            assert!(all_m.steps <= none_m.steps);
            assert!(all_m.terms <= none_m.terms);
            assert!(all_m.cells <= none_m.cells);
            assert!(all_d <= none_d);
            if all_ref_n <= none_ref_n {
                assert!(
                    all_n <= none_n,
                    "len={len} let={include_let} all_n={all_n} none_n={none_n}"
                );
            } else {
                assert_eq!(len, 48);
                assert!(include_let);
                assert_eq!(all_n, all_ref_n);
                assert_eq!(none_n, none_ref_n);
            }
        }
    }
    Ok(())
}

#[test]
fn iterative_quote_handles_piof_pending_rollback_reset_and_cycles() -> Made<()> {
    with_session(Switches::ALL, BIG_LIMITS, |core, vec_name| {
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let mut lam_term = nat;
        for _ in 0..24_usize {
            lam_term = core
                .make(Node::Lam(nat, lam_term))
                .map_err(|e| format!("{e:?}"))?;
        }
        let lam_val = core.open_term(lam_term).map_err(|e| format!("{e:?}"))?;
        let pi_of = core
            .heap
            .make(Cell::PiOf(lam_val))
            .map_err(|e| format!("{e:?}"))?;
        let pr_res = measure_quote(core, pi_of, false).map_err(|e| format!("{e:?}"))?;
        core.reset();
        let nat2 = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let mut lam_term2 = nat2;
        for _ in 0..24_usize {
            lam_term2 = core
                .make(Node::Lam(nat2, lam_term2))
                .map_err(|e| format!("{e:?}"))?;
        }
        let lam_val2 = core.open_term(lam_term2).map_err(|e| format!("{e:?}"))?;
        let pi_of2 = core
            .heap
            .make(Cell::PiOf(lam_val2))
            .map_err(|e| format!("{e:?}"))?;
        let rf_res = measure_quote(core, pi_of2, true).map_err(|e| format!("{e:?}"))?;
        assert_eq!(pr_res.term, rf_res.term);
        assert_eq!(pr_res.steps, rf_res.steps);
        assert_eq!(pr_res.terms, rf_res.terms);
        assert_eq!(pr_res.cells, rf_res.cells);

        core.reset();
        let deep = build_deep_pi_term(core, vec_name, 32).map_err(|e| format!("{e:?}"))?;
        let deep_val = core.open_term(deep).map_err(|e| format!("{e:?}"))?;
        core.caches.begin_pending();
        let pending_quoted = core.quote(deep_val);
        assert_eq!(pending_quoted, Ok(deep));
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val(deep.0));
        core.caches.end_pending();
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val::NONE);

        let warmed = core.quote(deep_val);
        assert_eq!(warmed, Ok(deep));
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val(deep.0));
        let steps_before = core.steps;
        assert_eq!(core.quote(deep_val), Ok(deep));
        assert_eq!(core.steps, steps_before);
        core.reset();
        assert_eq!(core.caches.get(Side::Quote, deep_val), Val::NONE);
        assert_eq!(core.quote_map.held(), 0);

        let err_term = build_deep_pi_term(core, vec_name, 64).map_err(|e| format!("{e:?}"))?;
        let err_val = core.open_term(err_term).map_err(|e| format!("{e:?}"))?;
        let vars_before = core.heap.vars_len();
        let cap = core.steps.saturating_add(5);
        core.limits = Limits {
            max_steps: cap,
            ..BIG_LIMITS
        };
        core.ceiling = cap;
        let exhausted = core.quote(err_val);
        assert_eq!(exhausted, Err(Code::STEPS));
        assert_eq!(core.depth, 0);
        assert_eq!(core.heap.vars_len(), vars_before);
        assert_eq!(core.caches.get(Side::Quote, err_val), Val::NONE);
        Ok(())
    })
}

#[test]
fn iterative_abstract_matches_reference_with_outer_view_and_overflow() -> Made<()> {
    with_session(Switches::ALL, BIG_LIMITS, |core, vec_name| {
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
        let a = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let b = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let c = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let (
            Node::FVar { id: aid, level: al },
            Node::FVar { id: bid, level: bl },
            Node::FVar { id: cid, level: cl },
        ) = (core.node(a), core.node(b), core.node(c))
        else {
            return Err(String::from("expected fvar"));
        };
        let outer = [aid];
        let locals = [bid, cid];
        let min_level = al.min(bl).min(cl).max(1);
        let pair_ab = core.app(a, b).map_err(|e| format!("{e:?}"))?;
        let dag = core.app(pair_ab, pair_ab).map_err(|e| format!("{e:?}"))?;
        let with_proj = core
            .make(Node::Proj {
                name: vec_name,
                idx: 0,
                value: dag,
            })
            .map_err(|e| format!("{e:?}"))?;
        let with_let = core
            .make(Node::Let(nat, c, with_proj))
            .map_err(|e| format!("{e:?}"))?;
        let with_pi = core
            .make(Node::Pi(with_proj, with_let))
            .map_err(|e| format!("{e:?}"))?;
        let root = core.app(vec_const, with_pi).map_err(|e| format!("{e:?}"))?;
        let view = BinderView {
            locals: &locals,
            min_level,
            lookup: None,
            outer: Some((&outer, None)),
        };
        let before_pr = core.steps;
        let pr = core.abstracted_with(root, view);
        let pr_steps = core.steps.saturating_sub(before_pr);
        let before_rf = core.steps;
        let rf = abstracted_with_ref(core, root, view);
        let rf_steps = core.steps.saturating_sub(before_rf);
        assert_eq!(pr, rf);
        assert_eq!(pr_steps, rf_steps);
        assert_eq!(core.depth, 0);

        let closed = core.app(vec_const, nat).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.abstracted_with(closed, view), Ok(closed));

        let ovf_pr = core.abstract_at(root, view, u32::MAX);
        let ovf_rf = abstract_at_ref(core, root, view, u32::MAX);
        assert_eq!(ovf_pr, ovf_rf);
        assert_eq!(ovf_pr, Err(Fail::Nodes.into()));
        assert_eq!(core.depth, 0);

        let (deep_term, deep_locals, deep_min) = build_deep_abstract_dag(core, vec_name, 32_770)?;
        let lookup = LocalIndex::build(&deep_locals).map_err(|e| format!("{e:?}"))?;
        let deep_view = BinderView::local(&deep_locals, deep_min, lookup.as_ref());
        core.limits = SMALL_DEPTH_LIMITS;
        core.depth = 0;
        let abstracted = core.abstracted_with(deep_term, deep_view);
        assert!(abstracted.is_ok(), "deep abstract failed: {abstracted:?}");
        assert_eq!(core.depth, 0);
        assert_ne!(abstracted, Ok(deep_term));
        Ok(())
    })
}

fn check_deep_pi_512_cliffs(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
    limits: Limits,
    used_steps: u64,
) -> Made<u32> {
    let build_val = |c: &mut Core<'_>| -> Res<Val> {
        let t = build_deep_pi_term(c, vec_name, 512)?;
        c.open_term(t)
    };
    let pr_n = find_min_nodes_for_quote(core, switches, false, 16_384, &build_val)?;
    let ref_n = find_min_nodes_for_quote(core, switches, true, 16_384, &build_val)?;
    assert_eq!(
        pr_n, ref_n,
        "pi 512 nodes {switches:?} pr_n={pr_n} ref_n={ref_n}"
    );

    core.reset();
    let pi_term2 = build_deep_pi_term(core, vec_name, 512).map_err(|e| format!("{e:?}"))?;
    let pi_val2 = core.open_term(pi_term2).map_err(|e| format!("{e:?}"))?;
    let exact = core.steps.saturating_add(used_steps);
    core.limits = Limits {
        max_steps: exact,
        ..limits
    };
    core.ceiling = exact;
    assert_eq!(core.quote(pi_val2), Ok(pi_term2));
    assert_eq!(core.depth, 0);

    core.reset();
    core.limits = limits;
    core.ceiling = limits.max_steps;
    let pi_term3 = build_deep_pi_term(core, vec_name, 512).map_err(|e| format!("{e:?}"))?;
    let pi_val3 = core.open_term(pi_term3).map_err(|e| format!("{e:?}"))?;
    let short = core.steps.saturating_add(used_steps.saturating_sub(1));
    core.limits = Limits {
        max_steps: short,
        ..limits
    };
    core.ceiling = short;
    assert_eq!(core.quote(pi_val3), Err(Code::STEPS));
    assert_eq!(core.depth, 0);
    assert_eq!(core.caches.get(Side::Quote, pi_val3), Val::NONE);
    Ok(pr_n)
}

#[test]
fn deep_open_binders_pass_at_constant_kernel_depth_under_all_and_none() -> Made<()> {
    for (len, max_depth) in [
        (512_usize, CORE_DEFAULT_DEPTH),
        (2_048_usize, 16_u32),
        (32_770_usize, 16_u32),
    ] {
        let mut all_m = None;
        let mut none_m = None;
        let mut all_n = None;
        let mut none_n = None;
        for switches in [Switches::ALL, Switches::NONE] {
            let limits = Limits {
                max_steps: 50_000_000,
                max_depth,
                max_nodes: 1 << 22,
            };
            let (measured, min_nodes) = with_session(switches, limits, |core, vec_name| {
                let pi_term =
                    build_deep_pi_term(core, vec_name, len).map_err(|e| format!("{e:?}"))?;
                let pi_val = core.open_term(pi_term).map_err(|e| format!("{e:?}"))?;
                let measured = measure_quote(core, pi_val, false).map_err(|e| format!("{e:?}"))?;
                assert_eq!(measured.term, pi_term, "pi len={len} {switches:?}");
                assert_eq!(measured.depth_after, 0);
                assert_eq!(measured.vars_after, 0);
                if switches.has(7) {
                    assert_eq!(measured.cached, Val(pi_term.0));
                } else {
                    assert_eq!(measured.cached, Val::NONE);
                }
                let min_nodes = if len == 512 {
                    Some(check_deep_pi_512_cliffs(
                        core,
                        vec_name,
                        switches,
                        limits,
                        measured.steps,
                    )?)
                } else {
                    None
                };
                Ok((measured, min_nodes))
            })?;
            if switches == Switches::ALL {
                all_m = Some(measured);
                all_n = min_nodes;
            } else {
                none_m = Some(measured);
                none_n = min_nodes;
            }
        }
        let all_m = all_m.ok_or("missing ALL")?;
        let none_m = none_m.ok_or("missing NONE")?;
        assert!(all_m.steps <= none_m.steps, "pi len={len} steps");
        assert!(all_m.terms <= none_m.terms, "pi len={len} terms");
        assert!(all_m.cells <= none_m.cells, "pi len={len} cells");
        if let (Some(an), Some(nn)) = (all_n, none_n) {
            assert!(an <= nn, "pi len={len} min_nodes {an} > {nn}");
        }
    }

    let mut lam_all = None;
    let mut lam_none = None;
    for switches in [Switches::ALL, Switches::NONE] {
        let measured = with_session(switches, SMALL_DEPTH_LIMITS, |core, vec_name| {
            let lam_term =
                build_deep_lam_term(core, vec_name, 2_048).map_err(|e| format!("{e:?}"))?;
            let lam_val = core.open_term(lam_term).map_err(|e| format!("{e:?}"))?;
            let measured = measure_quote(core, lam_val, false).map_err(|e| format!("{e:?}"))?;
            assert_eq!(measured.term, lam_term, "lam 2048 {switches:?}");
            assert_eq!(measured.depth_after, 0);
            assert_eq!(measured.vars_after, 0);
            Ok(measured)
        })?;
        if switches == Switches::ALL {
            lam_all = Some(measured);
        } else {
            lam_none = Some(measured);
        }
    }
    let lam_all = lam_all.ok_or("missing lam ALL")?;
    let lam_none = lam_none.ok_or("missing lam NONE")?;
    assert!(lam_all.steps <= lam_none.steps);
    assert!(lam_all.terms <= lam_none.terms);
    assert!(lam_all.cells <= lam_none.cells);
    Ok(())
}

#[test]
fn cyclic_self_application_is_bounded_by_max_nodes_well_below_max_steps() -> Made<()> {
    let nodes_err = Code::from(Fail::Nodes);
    for switches in [Switches::ALL, Switches::NONE, without_quote_cache()] {
        let limits = Limits {
            max_steps: 100_000,
            max_depth: 16,
            max_nodes: 64,
        };
        let steps_64 = with_session(switches, BIG_LIMITS, |base, _| {
            let mut core = fresh_core(base, limits, switches);
            let term = build_self_application(&mut core).map_err(|e| format!("{e:?}"))?;
            let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
            let vars_before = core.heap.vars_len();
            let steps_before = core.steps;
            let res = core.quote(val);
            let used = core.steps.saturating_sub(steps_before);
            assert_eq!(res, Err(nodes_err), "{switches:?}");
            assert_eq!(core.depth, 0, "{switches:?}");
            assert_eq!(core.heap.vars_len(), vars_before, "{switches:?}");
            assert_eq!(core.caches.get(Side::Quote, val), Val::NONE, "{switches:?}");
            assert!(used < 1_000, "too many steps {used} under {switches:?}");
            assert!(
                used < limits.max_steps,
                "hit max_steps instead of nodes bound under {switches:?}"
            );
            if switches == Switches::ALL {
                assert!(
                    core.heap.size() < 64,
                    "expected interned closure cells < 64, got {}",
                    core.heap.size()
                );
            }
            Ok(used)
        })?;
        if switches == Switches::ALL {
            let steps_32 = with_session(switches, BIG_LIMITS, |base, _| {
                let smaller = Limits {
                    max_steps: 100_000,
                    max_depth: 16,
                    max_nodes: 32,
                };
                let mut core = fresh_core(base, smaller, switches);
                let term = build_self_application(&mut core).map_err(|e| format!("{e:?}"))?;
                let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                let vars_before = core.heap.vars_len();
                let steps_before = core.steps;
                let res = core.quote(val);
                let used = core.steps.saturating_sub(steps_before);
                assert_eq!(res, Err(nodes_err));
                assert_eq!(core.depth, 0);
                assert_eq!(core.heap.vars_len(), vars_before);
                assert_eq!(core.caches.get(Side::Quote, val), Val::NONE);
                assert!(core.heap.size() < 32);
                Ok(used)
            })?;
            let delta = steps_64.saturating_sub(steps_32);
            assert!(
                delta >= 32,
                "expected linear binder bound scaling: {steps_32} -> {steps_64}"
            );
            assert_eq!(
                delta.checked_rem(32),
                Some(0),
                "expected exact 32-binder step delta: {steps_32} -> {steps_64}"
            );
            let step_per_binder = delta.checked_div(32).ok_or("zero divisor")?;
            assert!(
                steps_64 <= step_per_binder.saturating_mul(64).saturating_add(16),
                "binder count exceeded max_nodes=64: steps_64={steps_64} per_binder={step_per_binder}"
            );
        }
    }

    with_session(Switches::ALL, BIG_LIMITS, |core, _| {
        let two_binders = build_const_telescope(core, 2, false).map_err(|e| format!("{e:?}"))?;
        let val = core.open_term(two_binders).map_err(|e| format!("{e:?}"))?;
        for cap in [0_u32, 1_u32] {
            let vars_before = core.heap.vars_len();
            let saved = core.limits;
            core.limits = Limits {
                max_nodes: cap,
                ..saved
            };
            let res = core.quote(val);
            core.limits = saved;
            assert_eq!(res, Err(nodes_err), "cap={cap}");
            assert_eq!(core.depth, 0, "cap={cap}");
            assert_eq!(core.heap.vars_len(), vars_before, "cap={cap}");
            assert_eq!(core.caches.get(Side::Quote, val), Val::NONE, "cap={cap}");
        }
        Ok(())
    })
}

#[test]
fn constant_body_telescopes_preserve_depth_and_node_budgets() -> Made<()> {
    for is_lam in [false, true] {
        for len in [2_usize, 16, 64, 512] {
            let depth_upper = u32::try_from(len.saturating_add(16)).unwrap_or(1024);
            let nodes_upper =
                u32::try_from(len.saturating_mul(8).saturating_add(128)).unwrap_or(8192);
            let mut all_res = None;
            let mut none_res = None;
            for switches in [Switches::ALL, Switches::NONE] {
                let (pr, pr_d, pr_n) = with_session(switches, BIG_LIMITS, |core, _| {
                    let build_val = |c: &mut Core<'_>| -> Res<Val> {
                        let t = build_const_telescope(c, len, is_lam)?;
                        c.open_term(t)
                    };
                    let term =
                        build_const_telescope(core, len, is_lam).map_err(|e| format!("{e:?}"))?;
                    let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                    let pr = measure_quote(core, val, false).map_err(|e| format!("{e:?}"))?;
                    assert_eq!(pr.term, term);
                    assert_eq!(pr.depth_after, 0);
                    assert_eq!(pr.vars_after, 0);
                    let pr_d =
                        find_min_depth_for_quote(core, switches, false, depth_upper, &build_val)?;
                    let pr_n =
                        find_min_nodes_for_quote(core, switches, false, nodes_upper, &build_val)?;
                    Ok((pr, pr_d, pr_n))
                })?;
                let (rf, ref_d, ref_n) = with_session(switches, BIG_LIMITS, |core, _| {
                    let build_val = |c: &mut Core<'_>| -> Res<Val> {
                        let t = build_const_telescope(c, len, is_lam)?;
                        c.open_term(t)
                    };
                    let term =
                        build_const_telescope(core, len, is_lam).map_err(|e| format!("{e:?}"))?;
                    let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                    let rf = measure_quote(core, val, true).map_err(|e| format!("{e:?}"))?;
                    assert_eq!(rf.term, term);
                    let ref_d =
                        find_min_depth_for_quote(core, switches, true, depth_upper, &build_val)?;
                    let ref_n =
                        find_min_nodes_for_quote(core, switches, true, nodes_upper, &build_val)?;
                    Ok((rf, ref_d, ref_n))
                })?;
                assert_eq!(pr.term, rf.term);
                assert_eq!(pr.steps, rf.steps);
                assert_eq!(pr.terms, rf.terms);
                assert_eq!(pr.cells, rf.cells);
                assert!(
                    pr_d <= ref_d,
                    "const is_lam={is_lam} len={len} {switches:?} pr_d={pr_d} ref_d={ref_d}"
                );
                assert_eq!(
                    pr_n, ref_n,
                    "const is_lam={is_lam} len={len} {switches:?} pr_n={pr_n} ref_n={ref_n}"
                );
                if switches == Switches::ALL {
                    all_res = Some((pr, pr_d, pr_n));
                } else {
                    none_res = Some((pr, pr_d, pr_n));
                }
            }
            let (all_m, all_d, all_n) = all_res.ok_or("missing ALL")?;
            let (none_m, none_d, none_n) = none_res.ok_or("missing NONE")?;
            assert!(all_m.steps <= none_m.steps);
            assert!(all_m.terms <= none_m.terms);
            assert!(all_m.cells <= none_m.cells);
            assert!(all_d <= none_d);
            assert!(all_n <= none_n);
        }

        for len in [2_048_usize, 32_770] {
            let mut all_m = None;
            let mut none_m = None;
            for switches in [Switches::ALL, Switches::NONE] {
                let measured = with_session(switches, SMALL_DEPTH_LIMITS, |core, _| {
                    let term =
                        build_const_telescope(core, len, is_lam).map_err(|e| format!("{e:?}"))?;
                    let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
                    let measured = measure_quote(core, val, false).map_err(|e| format!("{e:?}"))?;
                    assert_eq!(measured.term, term);
                    assert_eq!(measured.depth_after, 0);
                    assert_eq!(measured.vars_after, 0);
                    Ok(measured)
                })?;
                if switches == Switches::ALL {
                    all_m = Some(measured);
                } else {
                    none_m = Some(measured);
                }
            }
            let all_m = all_m.ok_or("missing ALL")?;
            let none_m = none_m.ok_or("missing NONE")?;
            assert!(all_m.steps <= none_m.steps);
            assert!(all_m.terms <= none_m.terms);
            assert!(all_m.cells <= none_m.cells);
        }
    }
    Ok(())
}

#[test]
fn tampered_abstraction_shift_is_rejected_against_reference() -> Made<()> {
    with_session(Switches::ALL, BIG_LIMITS, |core, vec_name| {
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
        let x = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let Node::FVar { id, level } = core.node(x) else {
            return Err(String::from("expected fvar"));
        };
        let body = core.app(vec_const, x).map_err(|e| format!("{e:?}"))?;
        let wrapped = core
            .make(Node::Pi(nat, body))
            .map_err(|e| format!("{e:?}"))?;
        let ids = [id];
        let view = BinderView::local(&ids, level.max(1), None);
        let expected = abstracted_with_ref(core, wrapped, view).map_err(|e| format!("{e:?}"))?;
        let actual = core
            .abstracted_with(wrapped, view)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(actual, expected);
        let wrong_bvar = core.make(Node::BVar(0)).map_err(|e| format!("{e:?}"))?;
        let wrong_body = core
            .app(vec_const, wrong_bvar)
            .map_err(|e| format!("{e:?}"))?;
        let tampered = core
            .make(Node::Pi(nat, wrong_body))
            .map_err(|e| format!("{e:?}"))?;
        assert_ne!(actual, tampered);
        Ok(())
    })
}
