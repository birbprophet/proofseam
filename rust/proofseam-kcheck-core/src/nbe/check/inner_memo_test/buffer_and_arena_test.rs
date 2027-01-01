use alloc::vec::Vec;

use super::super::{Fail, Far, FitProbe, Host, Res, Scope, TermId, Val, memoized};
use super::{capture_term, deep_pair_with_extra, direct, probe, push_node};
use crate::expr::ExportNode;
use crate::level::Level;
use crate::limits::Limits;
use crate::nbe::library::Library;
use crate::nbe::state::{Core, Switches};
use crate::nbe::tables::Tables;

fn stitch_0b214289_pair(
    tables: &mut Tables,
    outer_depth: usize,
    diamond_depth: usize,
    far_range: u32,
    tamper: bool,
) -> Res<(TermId, TermId, TermId, u32)> {
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = push_node(tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(tables, ExportNode::Sort(one))?;

    let mut lam_at = Vec::with_capacity(diamond_depth.saturating_add(1));
    let mut pi_at = Vec::with_capacity(diamond_depth.saturating_add(1));

    let base_depth = far_range
        .saturating_add(u32::try_from(outer_depth).map_err(|_| Fail::Invalid)?)
        .saturating_add(u32::try_from(diamond_depth.saturating_mul(3)).map_err(|_| Fail::Invalid)?)
        .saturating_add(2);
    let far_bvar = push_node(tables, ExportNode::BVar(base_depth))?;
    let mut lam = push_node(tables, ExportNode::Lam(prop, far_bvar))?;
    lam = push_node(tables, ExportNode::Lam(prop, lam))?;
    let leaf_goal = if tamper { prop } else { ty0 };
    let mut pi = push_node(tables, ExportNode::Forall(prop, leaf_goal))?;
    pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    lam_at.push(lam);
    pi_at.push(pi);

    let pair_inner = push_node(tables, ExportNode::Lam(ty0, prop))?;
    let pair_fn = push_node(tables, ExportNode::Lam(ty0, pair_inner))?;

    for k in 1..=diamond_depth {
        let prev_lam = *lam_at.get(k.saturating_sub(1)).ok_or(Fail::Invalid)?;
        let prev_pi = *pi_at.get(k.saturating_sub(1)).ok_or(Fail::Invalid)?;
        let w_lam_even = push_node(tables, ExportNode::Lam(prop, prev_lam))?;
        let w_pi_even = push_node(tables, ExportNode::Forall(prop, prev_pi))?;
        let w_lam_odd = push_node(tables, ExportNode::Lam(ty0, prev_lam))?;
        let w_pi_odd = push_node(tables, ExportNode::Forall(ty0, prev_pi))?;
        let c_even = push_node(tables, ExportNode::Let(w_pi_even, w_lam_even, prop))?;
        let c_odd = push_node(tables, ExportNode::Let(w_pi_odd, w_lam_odd, prop))?;
        let partial = push_node(tables, ExportNode::App(pair_fn, c_even))?;
        let both = push_node(tables, ExportNode::App(partial, c_odd))?;
        let k_lam = push_node(tables, ExportNode::Lam(prop, both))?;
        let k_lam = push_node(tables, ExportNode::Lam(prop, k_lam))?;
        let k_pi = push_node(tables, ExportNode::Forall(prop, ty0))?;
        let k_pi = push_node(tables, ExportNode::Forall(prop, k_pi))?;
        lam_at.push(k_lam);
        pi_at.push(k_pi);
    }

    let mut lam = *lam_at.last().ok_or(Fail::Invalid)?;
    let mut pi = *pi_at.last().ok_or(Fail::Invalid)?;
    let outer_far = push_node(tables, ExportNode::BVar(far_range))?;
    for i in 0..outer_depth {
        let dom = if i == 0 { outer_far } else { prop };
        lam = push_node(tables, ExportNode::Lam(dom, lam))?;
        pi = push_node(tables, ExportNode::Forall(dom, pi))?;
    }
    let lam_id = TermId(tables.resolve_export(lam).ok_or(Fail::Invalid)?.0);
    let pi_id = TermId(tables.resolve_export(pi).ok_or(Fail::Invalid)?.0);
    let ty0_id = TermId(tables.resolve_export(ty0).ok_or(Fail::Invalid)?.0);
    Ok((lam_id, pi_id, ty0_id, base_depth.saturating_add(1)))
}

#[test]
fn stitch_0b214289_deep_outer_frames_preserve_k20_diamond_memo() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 22,
    };
    let lib = Library::new(Vec::new());
    let outer_depth = 35_usize;
    let far_range = 2100_u32;

    for (diamond_depth, expect_none_ok) in [(10_usize, true), (20_usize, false)] {
        for tamper in [false, true] {
            let mut tables = Tables::new(limits, limits.max_nodes);
            let (lam, pi, ty0, scope_depth) =
                stitch_0b214289_pair(&mut tables, outer_depth, diamond_depth, far_range, tamper)?;
            let run = |switches: Switches| -> (Res<Val>, u64, usize, usize, usize, usize) {
                let mut core = Core::new(&tables, &lib, limits, switches, true, None);
                let value = match core.eval(ty0, &Scope::empty()) {
                    Ok(v) => v,
                    Err(e) => return (Err(e), core.steps, 0, 0, 0, 0),
                };
                let mut scope = Scope::empty();
                for depth in 0..scope_depth {
                    let local = match core.heap.local(depth, value) {
                        Ok(v) => v,
                        Err(e) => return (Err(e), core.steps, 0, 0, 0, 0),
                    };
                    scope = match core.heap.deepen(&scope, local) {
                        Ok(s) => s,
                        Err(e) => return (Err(e), core.steps, 0, 0, 0, 0),
                    };
                }
                let goal = match core.eval(pi, &scope) {
                    Ok(g) => g,
                    Err(e) => return (Err(e), core.steps, 0, 0, 0, 0),
                };
                let res = core.check_goal(lam, &scope, goal, false);
                let steps = core.steps;
                let far_size = core.caches.far.iter().flatten().map(Far::size).sum();
                let deep_held = core.memo(false).map_or(0, |(_, _, far)| far.deep.held());
                let live = core.memo(false).map_or(0, |(_, _, far)| {
                    far.deep.live.saturating_add(far.regular.live)
                });
                let buf_len = core.memo(false).map_or(0, |(_, _, far)| {
                    far.deep.buf.len().saturating_add(far.regular.buf.len())
                });
                (res, steps, far_size, deep_held, live, buf_len)
            };
            let (res_all, steps_all, _size_all, deep_held, live_all, buf_all) = run(Switches::ALL);
            let (res_none, steps_none, size_none, _, live_none, buf_none) = run(Switches::NONE);
            assert_eq!(res_all.is_ok(), !tamper);
            assert_eq!(live_all, 0);
            assert_eq!(buf_all, 0);
            assert_eq!(size_none, 0);
            assert_eq!(live_none, 0);
            assert_eq!(buf_none, 0);
            if tamper {
                assert_eq!(res_all.err(), res_none.err());
                assert!(matches!(
                    res_all.err().map(|c| c.fail(0)),
                    Some(Fail::Mismatch(_))
                ));
            } else {
                assert!(deep_held > 0);
                assert!(steps_none > steps_all.saturating_mul(50));
                if expect_none_ok {
                    assert!(res_none.is_ok());
                } else {
                    assert_eq!(res_none.err(), Some(Fail::Steps.into()));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn full_buffer_hits_cached_entries_and_skips_misses_without_growth() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 20,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let compact_term = capture_term(&mut tables, 4096)?;
    let compact_miss = capture_term(&mut tables, 4097)?;
    let literal_term = capture_term(&mut tables, 1200)?;
    let literal_miss = capture_term(&mut tables, 1201)?;
    let filler_terms = (0..32_u32)
        .map(|i| capture_term(&mut tables, 2077_u32.saturating_add(i & 1)))
        .collect::<Res<Vec<_>>>()?;

    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let value = core.sort(core.levels.zero())?;
    let chain_scope = direct(&mut core, 4200, value, None)?;
    let mut literal_scope = Scope::empty();
    for _ in 0..1300 {
        core.heap.extend(&mut literal_scope, value)?;
    }

    assert!(!probe(&mut core, compact_term, &chain_scope, None, true)?);
    assert!(!probe(&mut core, literal_term, &literal_scope, None, true)?);
    assert!(probe(&mut core, compact_term, &chain_scope, None, true)?);
    assert!(probe(&mut core, literal_term, &literal_scope, None, true)?);

    memoized(&mut core, true, |core, missed| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        for &term in &filler_terms {
            if let FitProbe::Miss(key) = far.probe(heap, term, &chain_scope, None) {
                missed.push(key);
            }
        }
        assert!(far.deep.buf.len() <= far.deep.live);
        assert!(far.deep.buf.len() < 200);
        assert!(far.deep.live <= super::super::MAX_BUFFER);

        let pad = super::super::MAX_BUFFER.saturating_sub(far.deep.buf.len());
        far.deep.buf.resize(super::super::MAX_BUFFER, 0);
        far.deep.live = super::super::MAX_BUFFER;
        let full_cap = far.deep.buf.capacity();

        assert!(matches!(
            far.probe(heap, compact_term, &chain_scope, None),
            FitProbe::Hit
        ));
        assert!(matches!(
            far.probe(heap, literal_term, &literal_scope, None),
            FitProbe::Hit
        ));
        assert!(matches!(
            far.probe(heap, compact_miss, &chain_scope, None),
            FitProbe::Skip
        ));
        assert!(matches!(
            far.probe(heap, literal_miss, &literal_scope, None),
            FitProbe::Skip
        ));
        assert_eq!(far.deep.buf.len(), super::super::MAX_BUFFER);
        assert_eq!(far.deep.live, super::super::MAX_BUFFER);
        assert_eq!(far.deep.buf.capacity(), full_cap);

        far.deep.live = usize::MAX;
        assert!(matches!(
            far.probe(heap, compact_term, &chain_scope, None),
            FitProbe::Hit
        ));
        assert!(matches!(
            far.probe(heap, compact_miss, &chain_scope, None),
            FitProbe::Skip
        ));
        assert_eq!(far.deep.buf.len(), super::super::MAX_BUFFER);
        assert_eq!(far.deep.buf.capacity(), full_cap);

        far.deep
            .buf
            .truncate(super::super::MAX_BUFFER.saturating_sub(pad));
        far.deep.live = far.deep.buf.len();
        Ok(())
    })?;

    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.live, 0);
    assert_eq!(far.deep.buf, [0_u32; 0]);
    assert_eq!(far.regular.live, 0);
    assert_eq!(far.regular.buf, [0_u32; 0]);

    core.reset();
    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.live, 0);
    assert_eq!(far.regular.live, 0);
    assert_eq!(far.deep.charged, 0);
    assert_eq!(far.regular.charged, 0);
    assert_eq!(far.held(), 0);
    Ok(())
}

#[test]
fn arena_live_matches_buffered_words_across_nesting_and_rollback() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 20,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let deep_terms = (0..40_u32)
        .map(|i| capture_term(&mut tables, 2200_u32.saturating_add(i)))
        .collect::<Res<Vec<_>>>()?;
    let reg_terms = (0..4_u32)
        .map(|i| capture_term(&mut tables, 64_u32.saturating_add(i)))
        .collect::<Res<Vec<_>>>()?;
    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let value = core.sort(core.levels.zero())?;
    let scope = direct(&mut core, 2300, value, None)?;

    let res = memoized(&mut core, true, |core, missed| {
        for &term in &deep_terms {
            let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
            if let FitProbe::Miss(key) = far.probe(heap, term, &scope, None) {
                missed.push(key);
            }
            assert!(far.deep.buf.len() < 200);
            assert!(far.deep.live <= super::super::MAX_BUFFER);
        }
        let inner = memoized(core, true, |core, inner_missed| {
            for &term in &reg_terms {
                let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
                if let FitProbe::Miss(key) = far.probe(heap, term, &scope, None) {
                    inner_missed.push(key);
                }
                assert_eq!(far.regular.live, far.regular.buf.len());
            }
            Err::<(), _>(Fail::Invalid.into())
        });
        assert_eq!(inner, Err(Fail::Invalid.into()));
        let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        assert_eq!(far.regular.live, 0);
        assert_eq!(far.regular.buf, [0_u32; 0]);
        assert!(far.deep.buf.len() < 200);
        assert!(far.deep.live <= super::super::MAX_BUFFER);
        Ok(())
    });
    assert_eq!(res, Ok(()));
    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.live, 0);
    assert_eq!(far.deep.buf, [0_u32; 0]);
    assert_eq!(far.regular.live, 0);
    assert_eq!(far.regular.buf, [0_u32; 0]);
    assert_eq!(far.deep.held(), deep_terms.len());
    far.clear();
    assert_eq!(far.deep.live, 0);
    assert_eq!(far.regular.live, 0);
    assert_eq!(far.deep.charged, 0);
    assert_eq!(far.regular.charged, 0);
    assert_eq!(far.held(), 0);
    Ok(())
}

#[test]
fn mixed_pressure_compact_keys_do_not_displace_literal_keys() -> Res<()> {
    let widths = [40_000_u32, 40_001, 40_002, 40_003, 40_004, 40_005];
    let linked = [0_usize, 1, 2, 3];
    let depth = 40_010_u32;
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 65_536,
        max_nodes: 1 << 20,
    };
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = tables
        .push_export(ExportNode::Sort(zero))
        .ok_or(Fail::Nodes)?;
    let ty = tables
        .push_export(ExportNode::Sort(one))
        .ok_or(Fail::Nodes)?;
    let pairs = widths
        .iter()
        .map(|&width| deep_pair_with_extra(&mut tables, prop, ty, width, true))
        .collect::<Res<Vec<_>>>()?;
    let prop = TermId(tables.resolve_export(prop).ok_or(Fail::Invalid)?.0);
    let lib = Library::new(Vec::new());

    let run = |switches: Switches| -> Res<(u64, u64, usize)> {
        let mut core = Core::new(&tables, &lib, limits, switches, true, None);
        let value = core.eval(prop, &Scope::empty())?;
        let chain = direct(&mut core, depth, value, None)?;
        let mut literal = Scope::empty();
        for _ in 0..depth {
            core.heap.extend(&mut literal, value)?;
        }
        let mut charged_after_third = 0_usize;
        let mut final_replay_steps = 0_u64;
        for (i, &(lam, pi)) in pairs.iter().enumerate() {
            let scope = if linked.contains(&i) {
                &chain
            } else {
                &literal
            };
            let goal = core.eval(pi, scope)?;
            core.check_goal(lam, scope, goal, false)?;
            if i == 2
                && let Some((_, _, far)) = core.memo(false)
            {
                charged_after_third = far.deep.charged;
            }
            if i.saturating_add(1) == pairs.len() {
                let before = core.steps;
                core.check_goal(lam, scope, goal, false)?;
                final_replay_steps = core.steps.saturating_sub(before);
            }
        }
        Ok((core.steps, final_replay_steps, charged_after_third))
    };

    let (steps_all, replay_all, charged_after_third) = run(Switches::ALL)?;
    let (steps_none, _replay_none, _) = run(Switches::NONE)?;
    assert_eq!(charged_after_third, 120_003);
    assert_eq!(replay_all, 1);
    assert!(steps_all <= 172);
    assert!(steps_all <= steps_none);
    Ok(())
}
