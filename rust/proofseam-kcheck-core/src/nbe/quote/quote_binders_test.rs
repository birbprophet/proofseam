mod deep_binders_and_cycles_test;
mod iterative_parity_test;
mod reference_model_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Side, Switches};
use super::super::term::{Node, TermId};
use super::super::value::Val;
use super::super::words::Word;
use crate::level::NameId;
use crate::limits::Limits;
use reference_model_test::quote_ref;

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
