use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made, Random};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::inner_memo::FITS_INNER_LIMIT;
use super::{
    BIG_LIMITS, LimitSetter, TOP, assert_clean, base_tables, build_lam_body_quad, push_node,
    run_check, snap, term_of,
};
use crate::expr::ExportNode;
use crate::limits::Limits;

#[test]
fn inner_lam_body_memo_guards_none_pending_and_capacity() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let root = build_lam_body_quad(&mut tables, ty0, prop, 32)?;
    let term = term_of(&tables, root)?;

    let mut none_core = Core::new(&tables, &library, BIG_LIMITS, Switches::NONE, true, None);
    assert!(none_core.check(term, &TOP, false).is_ok());
    assert_eq!(none_core.caches.bodies.held(), 0);
    assert_eq!(none_core.caches.fits.held(), 0);

    let mut pending_core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let fits_before = pending_core.caches.fits.held();
    let bodies_before = pending_core.caches.bodies.held();
    pending_core.caches.begin_pending();
    assert!(pending_core.check(term, &TOP, false).is_ok());
    pending_core.caches.end_pending();
    assert_eq!(pending_core.caches.fits.held(), fits_before);
    assert_eq!(pending_core.caches.bodies.held(), bodies_before);

    let mut cap_bodies = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let sentinel = 0x5a5a_0002_u64;
    cap_bodies.caches.bodies.set(sentinel, 1);
    let mut seq = 0x2000_0001_u64;
    while cap_bodies.caches.bodies.size() < FITS_INNER_LIMIT {
        cap_bodies.caches.bodies.set(seq, 1);
        seq = seq.wrapping_add(1);
    }
    assert!(cap_bodies.check(term, &TOP, false).is_ok());
    assert_eq!(
        cap_bodies.caches.bodies.get(sentinel),
        Some(1),
        "inner body memo writes must never trigger Memo::clear()"
    );
    assert_eq!(
        cap_bodies.caches.fits.held(),
        0,
        "inner body memo writes must never touch caches.fits"
    );

    let mut cap_fits = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    cap_fits.caches.fits.set(sentinel, 1);
    let mut fseq = 0x3000_0001_u64;
    while cap_fits.caches.fits.size() < FITS_INNER_LIMIT {
        cap_fits.caches.fits.set(fseq, 1);
        fseq = fseq.wrapping_add(1);
    }
    assert!(cap_fits.check(term, &TOP, false).is_ok());
    assert_eq!(cap_fits.caches.fits.get(sentinel), Some(1));
    assert!(
        cap_fits.caches.bodies.held() > 0,
        "saturated fits must never suppress caches.bodies"
    );
    Ok(())
}

#[test]
fn bodies_capacity_never_suppresses_fits_goal_cache() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let mut g_lam = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
    let mut g_pi = push_node(&mut tables, ExportNode::Forall(prop, ty0))?;
    for _ in 1..32_usize {
        g_lam = push_node(&mut tables, ExportNode::Lam(prop, g_lam))?;
        g_pi = push_node(&mut tables, ExportNode::Forall(prop, g_pi))?;
    }
    let mut root = prop;
    for j in 0..2_usize {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(&mut tables, ExportNode::Lam(dom, g_lam))?;
        let w_pi = push_node(&mut tables, ExportNode::Forall(dom, g_pi))?;
        root = push_node(&mut tables, ExportNode::Let(w_pi, w_lam, root))?;
    }
    for iter in 0..257_usize {
        let mut l = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
        let mut ty = push_node(&mut tables, ExportNode::Forall(prop, ty0))?;
        for step in 1..257_usize {
            let dom = if step <= 9 && (iter >> step.wrapping_sub(1)) & 1 != 0 {
                ty0
            } else {
                prop
            };
            l = push_node(&mut tables, ExportNode::Lam(dom, l))?;
            ty = push_node(&mut tables, ExportNode::Forall(dom, ty))?;
            let _shared_ref = push_node(&mut tables, ExportNode::Lam(ty0, l))?;
        }
        let wrap = push_node(&mut tables, ExportNode::Lam(ty0, l))?;
        let app = push_node(&mut tables, ExportNode::App(wrap, prop))?;
        root = push_node(&mut tables, ExportNode::Let(ty, app, root))?;
    }
    let term = term_of(&tables, root)?;
    let mut core_all = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let mut core_none = Core::new(&tables, &library, BIG_LIMITS, Switches::NONE, true, None);
    assert!(core_all.check(term, &TOP, false).is_ok());
    assert!(core_none.check(term, &TOP, false).is_ok());
    assert!(
        core_all.caches.bodies.held() > 65_000,
        "expected bodies to saturate past 65,000 entries, got {}",
        core_all.caches.bodies.held()
    );
    assert!(
        core_all.caches.fits.held() > 0,
        "expected fits goal cache to remain populated independently of bodies"
    );
    assert!(
        core_all.steps <= core_none.steps,
        "all_steps={} > none_steps={}",
        core_all.steps,
        core_none.steps
    );
    let tight = Limits {
        max_steps: core_none.steps,
        max_nodes: BIG_LIMITS.max_nodes,
        max_depth: BIG_LIMITS.max_depth,
    };
    let (res_tight, tight_steps) = run_check(
        &tables,
        &library,
        tight,
        Switches::ALL,
        term,
        false,
        "astra_257x257",
    );
    assert!(
        res_tight.is_ok(),
        "rejected at NONE step budget {}: {res_tight:?}",
        core_none.steps
    );
    assert!(tight_steps <= core_none.steps);
    Ok(())
}

fn assert_budget_monotone_strict(
    tables: &Tables,
    library: &Library,
    term: TermId,
    want: bool,
    label: &str,
) -> Made<()> {
    let hi_steps = 250_000_u64;
    let base = Limits {
        max_steps: hi_steps,
        max_depth: 400,
        max_nodes: 1 << 16,
    };
    let min_at = |switches: Switches, hi: u64, set: LimitSetter| -> Option<u64> {
        let check_at = |val: u64| {
            let mut core = Core::new(tables, library, set(base, val), switches, true, None);
            let before = snap(&core);
            let ok = core.check(term, &TOP, want).is_ok();
            assert_clean(&core, before, label);
            ok
        };
        if !check_at(hi) {
            return None;
        }
        let (mut lo, mut high) = (1_u64, hi);
        while lo < high {
            let mid = lo.wrapping_add(high.wrapping_sub(lo).wrapping_shr(1));
            if check_at(mid) {
                high = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        Some(lo)
    };
    let limits: [(&str, u64, LimitSetter); 3] = [
        ("steps", hi_steps, |l: Limits, v: u64| Limits {
            max_steps: v,
            ..l
        }),
        ("depth", 400_u64, |l: Limits, v: u64| Limits {
            max_depth: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
        ("nodes", (1_u64 << 16), |l: Limits, v: u64| Limits {
            max_nodes: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
    ];
    for (axis, hi, set) in limits {
        let base_min = min_at(Switches::NONE, hi, set)
            .ok_or_else(|| format!("{label}: NONE unexpectedly failed on {axis}"))?;
        let head_min = min_at(Switches::ALL, hi, set)
            .ok_or_else(|| format!("{label}: ALL failed where NONE succeeded on {axis}"))?;
        assert!(
            head_min <= base_min,
            "{label}: {axis} regression head_min={head_min} > base_min={base_min}"
        );
        let (res, _) = run_check(
            tables,
            library,
            set(base, base_min),
            Switches::ALL,
            term,
            want,
            label,
        );
        assert!(
            res.is_ok(),
            "{label}: ALL rejected at NONE's exact {axis}={base_min}: {res:?}"
        );
    }
    Ok(())
}

#[test]
fn nested_lam_tight_budgets_never_regress_across_sizes() -> Made<()> {
    let library = Library::new(Vec::new());
    for n in [2_usize, 3, 4, 8, 16, 32, 64] {
        let (mut tc, prop_c, ty0_c, _) = base_tables(LIMITS)?;
        let closed_root = build_lam_body_quad(&mut tc, ty0_c, prop_c, n)?;
        let closed_term = term_of(&tc, closed_root)?;
        assert_budget_monotone_strict(&tc, &library, closed_term, false, &format!("lam_c_{n}"))?;

        let (mut ts, prop_s, ty0_s, _) = base_tables(LIMITS)?;
        let mut chain = prop_s;
        for _ in 0..n {
            chain = push_node(&mut ts, ExportNode::Lam(ty0_s, chain))?;
        }
        let unshared = term_of(&ts, chain)?;
        assert_budget_monotone_strict(&ts, &library, unshared, false, &format!("lam_u_{n}"))?;

        for fv in [1_usize, 2, 3] {
            let (mut to, prop_o, ty0_o, _) = base_tables(LIMITS)?;
            let mut inner = prop_o;
            for slot in (0..fv).rev() {
                let idx = slot.saturating_mul(2).saturating_add(1);
                let bv = push_node(
                    &mut to,
                    ExportNode::BVar(u32::try_from(idx).unwrap_or(u32::MAX)),
                )?;
                inner = push_node(&mut to, ExportNode::Forall(bv, inner))?;
            }
            let mut lam = push_node(&mut to, ExportNode::Lam(prop_o, inner))?;
            let mut ty = push_node(&mut to, ExportNode::Forall(prop_o, ty0_o))?;
            let mut cur = prop_o;
            for _ in 1..n {
                lam = push_node(&mut to, ExportNode::Lam(prop_o, lam))?;
                ty = push_node(&mut to, ExportNode::Forall(prop_o, ty))?;
                let mut wrapped = lam;
                for _ in 0..fv {
                    wrapped = push_node(&mut to, ExportNode::Let(ty0_o, prop_o, wrapped))?;
                }
                cur = push_node(&mut to, ExportNode::Let(ty, wrapped, cur))?;
            }
            let term = term_of(&to, cur)?;
            assert_budget_monotone_strict(&to, &library, term, false, &format!("lam_o_{fv}_{n}"))?;
        }
    }
    Ok(())
}

#[test]
fn random_shared_lam_dags_match_none_and_budgets() -> Made<()> {
    let library = Library::new(Vec::new());
    for seed in 1_u64..=12 {
        let mut rng = Random::new(seed.wrapping_mul(0xd6e8_feb8_6659_fd93));
        let (mut tables, prop, ty0, _) = base_tables(LIMITS)?;
        let b0 = push_node(&mut tables, ExportNode::BVar(0))?;
        let mut lams = vec![
            (
                push_node(&mut tables, ExportNode::Lam(ty0, prop))?,
                push_node(&mut tables, ExportNode::Forall(ty0, ty0))?,
            ),
            (
                push_node(&mut tables, ExportNode::Lam(prop, prop))?,
                push_node(&mut tables, ExportNode::Forall(prop, ty0))?,
            ),
        ];
        for _ in 0..12_usize {
            let (body, body_ty) = match rng.below(3) {
                0 => {
                    let at = rng.below(lams.len());
                    lams.get(at).copied().ok_or("pick lam")?
                }
                1 => (
                    push_node(&mut tables, ExportNode::Lam(ty0, b0))?,
                    push_node(&mut tables, ExportNode::Forall(ty0, ty0))?,
                ),
                _ => (
                    push_node(&mut tables, ExportNode::Lam(prop, prop))?,
                    push_node(&mut tables, ExportNode::Forall(prop, ty0))?,
                ),
            };
            let dom = if rng.below(2) == 0 { prop } else { ty0 };
            let next = push_node(&mut tables, ExportNode::Lam(dom, body))?;
            let next_ty = push_node(&mut tables, ExportNode::Forall(dom, body_ty))?;
            lams.push((next, next_ty));
        }
        let mut root = prop;
        for _ in 0..8_usize {
            let at = rng.below(lams.len());
            let (lam, lam_ty) = lams.get(at).copied().ok_or("pick root lam")?;
            let w_lam = push_node(&mut tables, ExportNode::Lam(ty0, lam))?;
            let app = push_node(&mut tables, ExportNode::App(w_lam, prop))?;
            root = push_node(&mut tables, ExportNode::Let(lam_ty, app, root))?;
        }
        let root_term = term_of(&tables, root)?;
        let label = format!("rand_lam_{seed}");
        let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        let ra = core_all.check(root_term, &TOP, false);
        let rn = core_none.check(root_term, &TOP, false);
        assert!(ra.is_ok(), "{label}: ALL rejected valid DAG: {ra:?}");
        assert!(rn.is_ok(), "{label}: NONE rejected valid DAG: {rn:?}");
        assert!(
            core_all.caches.bodies.held() > 0,
            "{label}: expected body cache population on shared DAG"
        );
        assert!(
            core_all.steps <= core_none.steps,
            "{label}: all_steps={} > none_steps={}",
            core_all.steps,
            core_none.steps
        );
        assert_budget_monotone_strict(&tables, &library, root_term, false, &label)?;
    }
    Ok(())
}
