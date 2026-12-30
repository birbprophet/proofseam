use alloc::vec::Vec;

use super::{Capture, Entry, Fail, Far, FitProbe, Heap, Host, Res, Scope, TermId, Val, memoized};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;
use crate::limits::Limits;
use crate::nbe::library::Library;
use crate::nbe::model::script::LIMITS;
use crate::nbe::state::{Core, Switches};
use crate::nbe::tables::Tables;
use crate::nbe::value::Shape;

fn capture_term(tables: &mut Tables, range: u32) -> Res<TermId> {
    let near = tables
        .push_export(ExportNode::BVar(30))
        .ok_or(Fail::Nodes)?;
    let last = tables
        .push_export(ExportNode::BVar(range.saturating_sub(1)))
        .ok_or(Fail::Nodes)?;
    let app = tables
        .push_export(ExportNode::App(near, last))
        .ok_or(Fail::Nodes)?;
    Ok(TermId(tables.resolve_export(app).ok_or(Fail::Invalid)?.0))
}

fn full(heap: &Heap<'_>, term: TermId, scope: &Scope) -> Vec<Val> {
    let info = heap.terms.get(term);
    (30..heap.terms.range(term, info))
        .map(|i| heap.peek(scope, i))
        .collect()
}

fn probe(
    core: &mut Core<'_>,
    term: TermId,
    scope: &Scope,
    goal: Option<&Scope>,
    commit: bool,
) -> Res<bool> {
    memoized(core, goal.is_none(), |core, missed| {
        let (heap, _, far) = core.memo(goal.is_none()).ok_or(Fail::Invalid)?;
        match far.probe(heap, term, scope, goal.map(|frame| (term, frame))) {
            FitProbe::Hit => Ok(true),
            FitProbe::Miss(key) => {
                missed.push(key);
                if commit {
                    Ok(false)
                } else {
                    Err(Fail::Invalid.into())
                }
            }
            FitProbe::Skip => Err(Fail::Nodes.into()),
        }
    })
}

fn direct(core: &mut Core<'_>, depth: u32, value: Val, changed: Option<u32>) -> Res<Scope> {
    let mut scope = Scope::empty();
    for i in (0..depth).rev() {
        scope = core
            .heap
            .deepen(&scope, if changed == Some(i) { Val::NONE } else { value })?;
    }
    Ok(scope)
}

fn opened(core: &mut Core<'_>, term: TermId, scope: &Scope) -> Res<Scope> {
    let closure = core.heap.close(Shape::Thunk, term, scope)?;
    core.heap.opened(closure)
}

#[test]
fn chain_and_literal_keys_match_bounded_capture_oracle() -> Res<()> {
    let lib = Library::new(Vec::new());
    for range in [32_u32, 33, 129, 1052, 1053] {
        let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let term = capture_term(&mut tables, range)?;
        let outer = capture_term(&mut tables, range.saturating_add(129))?;
        let mut core = Core::new(&tables, &lib, LIMITS, Switches::ALL, true, None);
        let value = core.sort(core.levels.zero())?;
        let depth = range.saturating_add(130);
        let original = direct(&mut core, depth, value, None)?;
        let chain = opened(&mut core, outer, &original)?;
        let mut scopes = Vec::from([original, chain]);
        for changed in [29, 30, 31, range.saturating_sub(1), range] {
            let scope = direct(&mut core, depth, value, Some(changed))?;
            scopes.push(opened(&mut core, outer, &scope)?);
        }
        for locals in [1, 30, 31, 32, 33] {
            for changed in [None, Some(30), Some(31)] {
                let mut frame = chain;
                for i in (0..locals).rev() {
                    core.heap.extend(
                        &mut frame,
                        if changed == Some(i) { Val::NONE } else { value },
                    )?;
                }
                assert_eq!(
                    Capture::new(&core.heap, term, &frame)
                        .chain(&core.heap)
                        .is_some(),
                    locals <= 31 && range > 32
                );
                scopes.push(frame);
            }
        }
        let short = opened(&mut core, term, &original)?;
        assert!(
            core.heap
                .capture_chain(&short, range.saturating_add(1))
                .is_none()
        );
        let expected = full(&core.heap, term, &original);
        for scope in scopes {
            let same = full(&core.heap, term, &scope) == expected;
            for (a, b) in [(&original, &scope), (&scope, &original)] {
                for paired in [false, true] {
                    let goal = paired.then_some(&original);
                    core.caches.far.iter_mut().flatten().for_each(Far::clear);
                    assert!(!probe(&mut core, term, a, goal, true)?);
                    assert_eq!(probe(&mut core, term, b, goal, true)?, same);
                    if paired {
                        assert_eq!(probe(&mut core, term, a, Some(&scope), true)?, same);
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn dense_captures_survive_pressure_and_discard_speculation() -> Res<()> {
    assert_eq!(size_of::<Entry>(), size_of::<(u32, u32)>());
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let terms = (0..40)
        .map(|n| capture_term(&mut tables, 8192_u32.saturating_sub(n)))
        .collect::<Res<Vec<_>>>()?;
    let small = capture_term(&mut tables, 1052)?;
    let large = capture_term(&mut tables, 1053)?;
    let lib = Library::new(Vec::new());
    let mut core = Core::new(&tables, &lib, LIMITS, Switches::ALL, true, None);
    for _ in 0..2 {
        let value = core.sort(core.levels.zero())?;
        let scope = direct(&mut core, 8192, value, None)?;
        let other = direct(&mut core, 8192, value, Some(31))?;
        assert!(!probe(&mut core, small, &scope, None, true)?);
        assert!(!probe(&mut core, large, &scope, None, true)?);
        for &term in &terms {
            assert!(!probe(&mut core, term, &scope, None, true)?);
        }
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        assert_eq!(far.regular.held(), 1);
        assert_eq!(far.deep.held(), terms.len().saturating_add(1));
        assert_eq!(far.deep.words.len(), far.deep.held().saturating_mul(4));
        let (at, extra) = far
            .deep
            .slots()
            .iter()
            .enumerate()
            .find(|(_, entry)| entry.end & super::TAG != 0)
            .ok_or(Fail::Invalid)?;
        let key = extra.key(&far.deep.words).ok_or(Fail::Invalid)?;
        let hash = u32::try_from(at).map_err(|_| Fail::Invalid)?;
        assert!(matches!(
            far.deep.locate(heap, key, hash, true),
            super::Slot::Hit
        ));
        assert!(
            matches!(far.deep.locate(heap, key, hash, false), super::Slot::Vacant(pos) if pos == at)
        );
        let first = far
            .deep
            .slots()
            .iter()
            .position(|slot| slot.end != 0)
            .ok_or(Fail::Invalid)?;
        let hint = u16::try_from(first.saturating_add(1)).map_err(|_| Fail::Nodes)?;
        for slot in far.deep.slots.as_deref_mut().ok_or(Fail::Invalid)? {
            slot.hint = hint;
        }
        let last = *terms.last().ok_or(Fail::Invalid)?;
        let stored = far.deep.words.len();
        assert_eq!(
            probe(&mut core, last, &other, None, false),
            Err(Fail::Invalid.into())
        );
        assert_eq!(
            core.memo(true).ok_or(Fail::Invalid)?.2.deep.words.len(),
            stored
        );
        for &term in &terms {
            assert!(probe(&mut core, term, &scope, None, true)?);
            assert!(!probe(&mut core, term, &other, None, true)?);
        }
        assert!(probe(&mut core, small, &scope, None, true)?);
        assert_eq!(
            probe(&mut core, large, &other, None, false),
            Err(Fail::Invalid.into())
        );
        core.caches.begin_pending();
        assert!(!probe(&mut core, large, &other, None, true)?);
        assert!(probe(&mut core, large, &other, None, true)?);
        core.caches.end_pending();
        assert!(probe(&mut core, large, &scope, None, true)?);
        assert!(!probe(&mut core, large, &other, None, true)?);
        core.reset();
        assert!(core.caches.far.iter().flatten().all(|far| far.held() == 0));
        assert!(core.heap.capture_chain(&scope, 8192).is_none());
        assert_eq!(
            probe(&mut core, large, &scope, None, true),
            Err(Fail::Nodes.into())
        );
    }
    Ok(())
}

fn deep_pair_with_extra(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    width: u32,
    extra_inner: bool,
) -> Res<(TermId, TermId)> {
    let mut push = |node| tables.push_export(node).ok_or(Fail::Nodes);
    let capture = push(ExportNode::BVar(width.saturating_add(26)))?;
    let (mut lam, mut pi) = (prop, ty);
    for i in (0..26).rev() {
        if extra_inner && i == 0 {
            let _ = push(ExportNode::Lam(ty, lam))?;
        }
        lam = push(ExportNode::Lam(if i == 25 { capture } else { prop }, lam))?;
        pi = push(ExportNode::Forall(prop, pi))?;
    }
    let _ = push(ExportNode::Lam(ty, lam))?;
    let wrapper = push(ExportNode::Lam(prop, lam))?;
    let goal = push(ExportNode::Forall(prop, pi))?;
    Ok((
        TermId(tables.resolve_export(wrapper).ok_or(Fail::Invalid)?.0),
        TermId(tables.resolve_export(goal).ok_or(Fail::Invalid)?.0),
    ))
}

fn deep_pair(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    width: u32,
) -> Res<(TermId, TermId)> {
    deep_pair_with_extra(tables, prop, ty, width, false)
}

fn pressure(widths: &[u32], linked: &[usize], depth: u32, max_steps: u64) -> Res<()> {
    let limits = Limits {
        max_steps,
        ..LIMITS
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
        .map(|&width| deep_pair(&mut tables, prop, ty, width))
        .collect::<Res<Vec<_>>>()?;
    let prop = TermId(tables.resolve_export(prop).ok_or(Fail::Invalid)?.0);
    let lib = Library::new(Vec::new());
    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let value = core.eval(prop, &Scope::empty())?;
    let chain = direct(&mut core, depth, value, None)?;
    let mut literal = Scope::empty();
    for _ in 0..depth {
        core.heap.extend(&mut literal, value)?;
    }
    let mut model = Vec::<u32>::new();
    let mut scratch = Vec::<u32>::new();
    let mut held = 0_usize;
    for (i, (&width, &(lam, pi))) in widths.iter().zip(&pairs).enumerate() {
        let scope = if linked.contains(&i) {
            &chain
        } else {
            &literal
        };
        let goal = core.eval(pi, scope)?;
        core.check_goal(lam, scope, goal, false)?;
        scratch.clear();
        for word in 0..width {
            scratch.push(word);
        }
        if model.len().saturating_add(scratch.len()) <= super::MAX_WORDS {
            model.extend_from_slice(&scratch);
            held = held.saturating_add(1);
        }
        let bytes = 32_768_usize.saturating_add(
            model
                .capacity()
                .saturating_add(scratch.capacity())
                .saturating_mul(4),
        );
        let (_, _, far) = core.memo(false).ok_or(Fail::Invalid)?;
        let arena = far.arena(scratch.len() > super::MAX_KEY);
        assert_eq!(arena.charged, model.len());
        assert!(arena.held() >= held);
        assert!(arena.words.len() <= model.len());
        assert!(arena.words.capacity() <= model.capacity());
        assert!(far.size() <= bytes);
        if i.saturating_add(1) == widths.len() {
            if scratch.len() <= super::MAX_KEY {
                assert_eq!(far.regular.words.len(), 1100);
                assert_eq!(far.regular.words.capacity(), 1200);
                assert_eq!(far.size(), 39_616);
            }
            let before = core.steps;
            core.check_goal(lam, scope, goal, false)?;
            assert_eq!(core.steps.saturating_sub(before), 1);
        }
    }
    assert!(core.steps <= max_steps);
    Ok(())
}

#[test]
fn mixed_chain_admission_matches_literal_capacity_model() -> Res<()> {
    let widths = [60_000, 60_001, 60_002, 60_003, 60_004, 22_138];
    for linked in [[4].as_slice(), &[0, 4], &[0, 1, 2, 3, 4]] {
        pressure(&widths, linked, 60_010, 172)?;
    }
    pressure(&[40, 184, 376, 392, 108], &[1], 410, LIMITS.max_steps)
}

fn push_node(tables: &mut Tables, node: ExportNode) -> Res<ExportId> {
    tables.push_export(node).ok_or_else(|| Fail::Nodes.into())
}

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
        assert!(far.deep.live <= super::MAX_BUFFER);

        let pad = super::MAX_BUFFER.saturating_sub(far.deep.buf.len());
        far.deep.buf.resize(super::MAX_BUFFER, 0);
        far.deep.live = super::MAX_BUFFER;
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
        assert_eq!(far.deep.buf.len(), super::MAX_BUFFER);
        assert_eq!(far.deep.live, super::MAX_BUFFER);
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
        assert_eq!(far.deep.buf.len(), super::MAX_BUFFER);
        assert_eq!(far.deep.buf.capacity(), full_cap);

        far.deep.buf.truncate(super::MAX_BUFFER.saturating_sub(pad));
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
            assert!(far.deep.live <= super::MAX_BUFFER);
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
        assert!(far.deep.live <= super::MAX_BUFFER);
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

#[test]
fn lookup_only_bounds_extreme_capture_ranges_and_aligns_overflow_filter() -> Res<()> {
    let extreme_range = u32::try_from(super::MAX_BUFFER)
        .map_err(|_| Fail::Invalid)?
        .saturating_add(100);
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 20,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let extreme_term = capture_term(&mut tables, extreme_range)?;
    let compact_term = capture_term(&mut tables, 8192)?;
    let seed_term = capture_term(&mut tables, 8191)?;
    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let value = core.sort(core.levels.zero())?;
    let chain_scope = direct(&mut core, extreme_range.saturating_add(10), value, None)?;
    let mut literal_scope = Scope::empty();
    for _ in 0..extreme_range.saturating_add(10) {
        core.heap.extend(&mut literal_scope, value)?;
    }

    let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    let _ = super::ensure_slots(&mut far.deep.slots).ok_or(Fail::Nodes)?;

    for (scope, is_compact) in [(&chain_scope, true), (&literal_scope, false)] {
        let cap = Capture::new(heap, extreme_term, scope);
        let chain = cap.chain(heap);
        assert_eq!(chain.is_some(), is_compact);
        let len = cap.len().ok_or(Fail::Invalid)?;
        let key_len = cap.key_len(chain).ok_or(Fail::Invalid)?;
        assert!(len > super::MAX_BUFFER);
        let query = super::Lookup {
            term: &cap,
            term_chain: chain,
            goal: None,
            goal_chain: None,
            len,
            key_len,
            compact: key_len < len,
        };
        assert!(matches!(far.deep.lookup_only(heap, &query), FitProbe::Skip));
        assert!(matches!(
            far.probe(heap, extreme_term, scope, None),
            FitProbe::Skip
        ));
    }
    assert_eq!(far.deep.held(), 0);
    assert_eq!(far.deep.words, [0_u32; 0]);
    assert_eq!(far.deep.buf, [0_u32; 0]);

    memoized(&mut core, true, |core, missed| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        if let FitProbe::Miss(key) = far.probe(heap, seed_term, &chain_scope, None) {
            missed.push(key);
        }
        far.deep.live = super::MAX_BUFFER;
        if let FitProbe::Miss(key) = far.probe(heap, compact_term, &chain_scope, None) {
            missed.push(key);
        }
        Ok(())
    })?;

    let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    let cap = Capture::new(heap, compact_term, &chain_scope);
    let chain = cap.chain(heap);
    let len = cap.len().ok_or(Fail::Invalid)?;
    let key_len = cap.key_len(chain).ok_or(Fail::Invalid)?;
    let query = super::Lookup {
        term: &cap,
        term_chain: chain,
        goal: None,
        goal_chain: None,
        len,
        key_len,
        compact: key_len < len,
    };
    let hash = super::digest(query.full_words(heap));
    assert!(!far.deep.hit_words(heap, &query, hash, false));
    assert!(far.deep.hit_words(heap, &query, hash, true));

    far.clear();
    assert_eq!(far.deep.held(), 0);
    assert_eq!(far.deep.charged, 0);
    assert_eq!(far.deep.live, 0);
    Ok(())
}

#[test]
fn mixed_saturation_evicts_extra_to_enforce_max_words_ceiling() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 65_536,
        max_nodes: 1 << 20,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let seed_lit = capture_term(&mut tables, 40_029)?;
    let extra_compact = capture_term(&mut tables, 40_500)?;
    let extra_literal = capture_term(&mut tables, 25_028)?;
    let sat_widths = [55_532_u32, 55_535, 55_537, 55_539];
    let sat_terms = sat_widths
        .iter()
        .map(|&w| capture_term(&mut tables, w.saturating_add(28)))
        .collect::<Res<Vec<_>>>()?;

    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let value = core.sort(core.levels.zero())?;
    let chain_scope = direct(&mut core, 40_600, value, None)?;
    let mut literal_scope = Scope::empty();
    for _ in 0..55_600 {
        core.heap.extend(&mut literal_scope, value)?;
    }

    assert!(!probe(&mut core, seed_lit, &literal_scope, None, true)?);
    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.charged, 40_001);
    assert_eq!(far.deep.words.len(), 40_001);
    assert!(far.deep.words.capacity() <= super::MAX_WORDS);

    memoized(&mut core, true, |core, missed| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        far.deep.live = super::MAX_BUFFER;
        match far.probe(
            heap,
            extra_compact,
            &chain_scope,
            Some((extra_literal, &literal_scope)),
        ) {
            FitProbe::Miss(key @ super::FitKey::Extra { .. }) => missed.push(key),
            _ => return Err(Fail::Invalid.into()),
        }
        Ok(())
    })?;
    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.charged, 40_001);
    assert_eq!(far.deep.words.len(), 65_005);
    assert!(far.deep.words.capacity() <= super::MAX_WORDS);
    assert!(
        far.deep
            .slots()
            .iter()
            .any(|entry| entry.end & super::TAG != 0)
    );

    for &term in &sat_terms {
        assert!(!probe(&mut core, term, &literal_scope, None, true)?);
        let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        assert!(far.deep.words.len() <= super::MAX_WORDS);
        assert!(far.deep.words.capacity() <= super::MAX_WORDS);
    }

    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.charged, super::MAX_WORDS);
    assert_eq!(far.deep.words.len(), super::MAX_WORDS);
    assert!(far.deep.words.capacity() <= super::MAX_WORDS);
    assert!(
        far.deep
            .slots()
            .iter()
            .all(|entry| entry.end & super::TAG == 0)
    );

    assert!(probe(&mut core, seed_lit, &literal_scope, None, true)?);
    for &term in &sat_terms {
        assert!(probe(&mut core, term, &literal_scope, None, true)?);
    }

    memoized(&mut core, true, |core, _| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        far.deep.live = super::MAX_BUFFER;
        assert!(matches!(
            far.probe(
                heap,
                extra_compact,
                &chain_scope,
                Some((extra_literal, &literal_scope)),
            ),
            FitProbe::Skip
        ));
        Ok(())
    })?;
    Ok(())
}

#[test]
fn nested_outer_fit_keys_survive_inner_evict_extra() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 65_536,
        max_nodes: 1 << 20,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let seed_lit = capture_term(&mut tables, 40_029)?;
    let kept_compact = capture_term(&mut tables, 1_053)?;
    let outer_far = capture_term(&mut tables, 1_054)?;
    let outer_extra = capture_term(&mut tables, 1_055)?;
    let extra_compact = capture_term(&mut tables, 40_500)?;
    let extra_literal = capture_term(&mut tables, 25_028)?;
    let lit_a = capture_term(&mut tables, 55_532_u32.saturating_add(28))?;
    let lit_b = capture_term(&mut tables, 55_535_u32.saturating_add(28))?;
    let lit_c = capture_term(&mut tables, 55_537_u32.saturating_add(28))?;
    let lit_d = capture_term(&mut tables, 53_488_u32.saturating_add(28))?;

    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let value = core.sort(core.levels.zero())?;
    let chain_scope = direct(&mut core, 40_600, value, None)?;
    let mut literal_scope = Scope::empty();
    for _ in 0..55_600 {
        core.heap.extend(&mut literal_scope, value)?;
    }

    assert!(!probe(&mut core, seed_lit, &literal_scope, None, true)?);
    assert!(!probe(&mut core, kept_compact, &chain_scope, None, true)?);

    memoized(&mut core, true, |core, missed| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        match far.probe(heap, outer_far, &chain_scope, None) {
            FitProbe::Miss(key @ super::FitKey::Far { .. }) => missed.push(key),
            _ => return Err(Fail::Invalid.into()),
        }
        let saved_live = far.deep.live;
        far.deep.live = super::MAX_BUFFER;
        match far.probe(heap, outer_extra, &chain_scope, None) {
            FitProbe::Miss(key @ super::FitKey::Extra { .. }) => missed.push(key),
            _ => return Err(Fail::Invalid.into()),
        }
        far.deep.live = saved_live;

        memoized(core, true, |core, inner_missed| {
            let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
            far.deep.live = super::MAX_BUFFER;
            match far.probe(
                heap,
                extra_compact,
                &chain_scope,
                Some((extra_literal, &literal_scope)),
            ) {
                FitProbe::Miss(key @ super::FitKey::Extra { .. }) => inner_missed.push(key),
                _ => return Err(Fail::Invalid.into()),
            }
            Ok(())
        })?;
        for term in [lit_a, lit_b, lit_c, lit_d] {
            assert!(!probe(core, term, &literal_scope, None, true)?);
        }
        let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        assert!(far.deep.words.len() <= super::MAX_WORDS);
        assert!(far.deep.words.capacity() <= super::MAX_WORDS);
        assert!(
            far.deep
                .slots()
                .iter()
                .all(|entry| entry.end & super::TAG == 0)
        );
        Ok(())
    })?;

    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.charged, super::MAX_WORDS);
    assert!(far.deep.words.len() <= super::MAX_WORDS);
    assert!(far.deep.words.capacity() <= super::MAX_WORDS);

    for term in [seed_lit, lit_a, lit_b, lit_c, lit_d] {
        assert!(probe(&mut core, term, &literal_scope, None, true)?);
    }
    for term in [kept_compact, outer_far, outer_extra] {
        assert!(probe(&mut core, term, &chain_scope, None, true)?);
    }
    memoized(&mut core, true, |core, _| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        far.deep.live = super::MAX_BUFFER;
        assert!(matches!(
            far.probe(
                heap,
                extra_compact,
                &chain_scope,
                Some((extra_literal, &literal_scope)),
            ),
            FitProbe::Skip
        ));
        Ok(())
    })?;
    Ok(())
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Far>() == 160);
#[cfg(target_pointer_width = "32")]
const _: () = assert!(size_of::<Far>() == 88);

#[test]
fn local_cache_packs_bounds_grows_and_falls_back_on_oom() -> Res<()> {
    assert_eq!(super::LocalCache::pack(TermId(0)), Some(1));
    assert_eq!(
        super::LocalCache::pack(TermId(super::TAG.wrapping_sub(2))),
        Some(super::TAG.wrapping_sub(1))
    );
    assert_eq!(
        super::LocalCache::pack(TermId(super::TAG.wrapping_sub(1))),
        None
    );
    assert_eq!(super::LocalCache::pack(TermId(u32::MAX)), None);

    assert!(super::LocalCache::try_new_with(|_, _| None).is_none());
    assert!(super::LocalCache::try_new_with(|_, _| Some(())).is_none());

    let mut far = Far::new();
    assert_eq!(far.size(), 0);
    assert!(far.local.is_none());
    assert_eq!(far.fast, [0, 0]);

    far.local_insert(TermId(0), false);
    assert!(far.local.is_none());
    assert_eq!(far.size(), 0);
    assert_eq!(far.local_get(TermId(0)), Some(false));
    assert_eq!(far.local_get(TermId(1)), None);

    far.local_insert(TermId(1), true);
    assert!(far.local.is_none());
    assert_eq!(far.size(), 0);
    assert_eq!(far.local_get(TermId(0)), Some(false));
    assert_eq!(far.local_get(TermId(1)), Some(true));
    assert_eq!(far.local_get(TermId(2)), None);

    far.local_insert(TermId(0), false);
    far.local_insert(TermId(1), true);
    assert!(far.local.is_none());
    assert_eq!(far.size(), 0);

    far.local_insert(TermId(super::TAG.wrapping_sub(1)), false);
    assert!(far.local.is_none());
    assert_eq!(far.local_get(TermId(super::TAG.wrapping_sub(1))), None);

    far.local_insert(TermId(2), false);
    assert!(far.local.is_some());
    assert_eq!(far.local_get(TermId(0)), Some(false));
    assert_eq!(far.local_get(TermId(1)), Some(true));
    assert_eq!(far.local_get(TermId(2)), Some(false));
    let expected_init = super::INITIAL_LOCAL_SLOTS
        .saturating_mul(size_of::<u32>())
        .saturating_add(size_of::<super::LocalCache>());
    assert_eq!(far.size(), expected_init);

    far.local_insert(TermId(super::TAG.wrapping_sub(1)), false);
    assert_eq!(far.local_get(TermId(super::TAG.wrapping_sub(1))), None);

    let [cache] = far.local.as_deref_mut().ok_or(Fail::Invalid)?;
    for id in 3..32_u32 {
        assert!(cache.insert_packed_with(id.saturating_add(1), |words, n| {
            words.try_reserve_exact(n).ok()
        }));
    }
    assert_eq!(cache.slots.len(), super::INITIAL_LOCAL_SLOTS);
    assert!(!cache.insert_packed_with(0x21_u32 | super::TAG, |_, _| None));
    assert_eq!(cache.slots.len(), super::INITIAL_LOCAL_SLOTS);
    assert_eq!(cache.get_packed(1), Some(false));
    assert_eq!(cache.get_packed(2), Some(true));
    assert_eq!(cache.get_packed(3), Some(false));
    assert_eq!(cache.get_packed(33), None);

    for id in 32..17_000_u32 {
        let entry = id.saturating_add(1);
        if entry >= super::TAG {
            return Err(Fail::Invalid.into());
        }
        let packed = if id & 1 == 0 {
            entry
        } else {
            entry | super::TAG
        };
        let _ = cache.insert_packed(packed);
    }
    assert_eq!(cache.slots.len(), super::MAX_LOCAL_SLOTS);
    assert!(cache.len <= super::MAX_LOCAL_SLOTS);
    assert!(cache.slots.len().saturating_mul(size_of::<u32>()) <= 65_536);
    let max_size = super::MAX_LOCAL_SLOTS
        .saturating_mul(size_of::<u32>())
        .saturating_add(size_of::<super::LocalCache>());
    assert_eq!(far.size(), max_size);

    far.clear();
    assert_eq!(far.fast, [0, 0]);
    assert_eq!(far.local_get(TermId(0)), None);
    assert_eq!(far.local_get(TermId(1)), None);
    assert_eq!(far.local_get(TermId(2)), None);
    assert_eq!(far.size(), max_size);
    let [cache] = far.local.as_deref().ok_or(Fail::Invalid)?;
    assert_eq!(cache.len, 0);
    Ok(())
}

fn shared_far_suffix_terms(
    tables: &mut Tables,
    count: usize,
    suffix_depth: usize,
) -> Res<(Vec<TermId>, TermId)> {
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = push_node(tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(tables, ExportNode::Sort(one))?;
    let outer = 35_u32;
    let depth_u32 = u32::try_from(suffix_depth).map_err(|_| Fail::Invalid)?;
    let mut suffixes = Vec::with_capacity(count);
    for i in 0..count {
        let shift = u32::try_from(i & 7).map_err(|_| Fail::Invalid)?;
        let bv = push_node(
            tables,
            ExportNode::BVar(
                outer
                    .saturating_sub(1)
                    .saturating_add(depth_u32)
                    .saturating_sub(shift),
            ),
        )?;
        let mut cur = push_node(tables, ExportNode::Forall(bv, prop))?;
        for _ in 0..suffix_depth {
            let dom = if i & 1 == 0 { prop } else { ty0 };
            cur = push_node(tables, ExportNode::Forall(dom, cur))?;
        }
        let _ = push_node(tables, ExportNode::Lam(prop, cur))?;
        let _ = push_node(tables, ExportNode::Lam(ty0, cur))?;
        suffixes.push(TermId(tables.resolve_export(cur).ok_or(Fail::Invalid)?.0));
    }
    let leaf_bv = push_node(tables, ExportNode::BVar(outer.saturating_add(1)))?;
    let mut used_term = push_node(tables, ExportNode::Forall(leaf_bv, prop))?;
    for k in 0..34_u32 {
        let dom = if k == 0 {
            push_node(tables, ExportNode::BVar(33))?
        } else {
            prop
        };
        used_term = push_node(tables, ExportNode::Forall(dom, used_term))?;
    }
    let _ = push_node(tables, ExportNode::Lam(prop, used_term))?;
    let _ = push_node(tables, ExportNode::Lam(ty0, used_term))?;
    let used_id = TermId(tables.resolve_export(used_term).ok_or(Fail::Invalid)?.0);
    Ok((suffixes, used_id))
}

#[test]
fn stitch_d29e00d5_shared_far_suffixes_cache_exact() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let (suffixes, used_term) = shared_far_suffix_terms(&mut tables, 8, 600)?;

    let mut core_all = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let mut core_none = Core::new(&tables, &lib, limits, Switches::NONE, true, None);
    for (idx, &term) in suffixes.iter().enumerate() {
        assert!(!super::bound(&mut core_all, term, true, true));
        assert!(super::bound(&mut core_none, term, true, true));
        if idx < 2 {
            assert!(core_all.caches.far[0][1].local.is_none());
            assert_eq!(core_all.caches.far[0][1].size(), 0);
        } else {
            assert!(core_all.caches.far[0][1].local.is_some());
        }
    }
    assert!(core_none.caches.far[0][1].local.is_none());
    assert_eq!(core_none.caches.far[0][1].fast, [0, 0]);
    assert_eq!(core_none.caches.far[0][1].size(), 0);

    for _ in 0..50 {
        for &term in &suffixes {
            assert!(!super::bound(&mut core_all, term, true, true));
            assert_eq!(core_all.caches.far[0][1].local_get(term), Some(false));
        }
    }

    assert!(super::bound(&mut core_all, used_term, true, true));
    assert_eq!(core_all.caches.far[0][1].local_get(used_term), Some(true));
    for _ in 0..20 {
        assert!(super::bound(&mut core_all, used_term, true, true));
    }

    let mut fresh_tables = Tables::new(limits, limits.max_nodes);
    let (fresh_suffixes, _) = shared_far_suffix_terms(&mut fresh_tables, 2, 600)?;
    let uncached = *fresh_suffixes.first().ok_or(Fail::Invalid)?;
    let mut fresh_core = Core::new(&fresh_tables, &lib, limits, Switches::ALL, true, None);
    assert!(!super::bound(&mut fresh_core, uncached, true, true));
    assert_eq!(fresh_core.caches.far[0][1].local_get(uncached), Some(false));
    assert!(fresh_core.caches.far[0][1].local.is_none());

    fresh_core.reset();
    assert_eq!(fresh_core.caches.far[0][1].fast, [0, 0]);
    assert_eq!(fresh_core.caches.far[0][1].local_get(uncached), None);
    assert!(!super::bound(&mut fresh_core, uncached, true, true));
    Ok(())
}

#[test]
fn stitch_d29e00d5_depth_zero_short_circuit() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let outer = 35_u32;
    let depth = 600_u32;
    let bv = push_node(
        &mut tables,
        ExportNode::BVar(outer.saturating_sub(1).saturating_add(depth)),
    )?;
    let mut sub_unused_exp = push_node(&mut tables, ExportNode::Forall(bv, prop))?;
    for _ in 0..depth {
        sub_unused_exp = push_node(&mut tables, ExportNode::Forall(prop, sub_unused_exp))?;
    }
    let _ = push_node(&mut tables, ExportNode::Lam(prop, sub_unused_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, sub_unused_exp))?;
    let sub_unused = TermId(
        tables
            .resolve_export(sub_unused_exp)
            .ok_or(Fail::Invalid)?
            .0,
    );
    let leaf_bv = push_node(&mut tables, ExportNode::BVar(outer.saturating_add(1)))?;
    let mut used_exp = push_node(&mut tables, ExportNode::Forall(leaf_bv, prop))?;
    for k in 0..34_u32 {
        let dom = if k == 0 {
            push_node(&mut tables, ExportNode::BVar(33))?
        } else {
            prop
        };
        used_exp = push_node(&mut tables, ExportNode::Forall(dom, used_exp))?;
    }
    let _ = push_node(&mut tables, ExportNode::Lam(prop, used_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, used_exp))?;
    let used = TermId(tables.resolve_export(used_exp).ok_or(Fail::Invalid)?.0);
    let wrap_unused = push_node(&mut tables, ExportNode::Forall(sub_unused_exp, prop))?;
    let wrap_used = push_node(&mut tables, ExportNode::Forall(used_exp, prop))?;
    let wrap_unused_id = TermId(tables.resolve_export(wrap_unused).ok_or(Fail::Invalid)?.0);
    let wrap_used_id = TermId(tables.resolve_export(wrap_used).ok_or(Fail::Invalid)?.0);
    let core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let mut probe_far = Far::new();
    probe_far.local_insert(sub_unused, false);
    probe_far.local_insert(used, true);
    let reserve = |words: &mut Vec<u64>, n| words.try_reserve_exact(n).ok();
    assert_eq!(
        super::uses_local_cached(&core.heap, wrap_unused_id, Some(&probe_far), reserve),
        (false, true)
    );
    assert_eq!(
        super::uses_local_cached(&core.heap, wrap_used_id, Some(&probe_far), reserve),
        (true, true)
    );
    assert_eq!(
        super::uses_local_cached(&core.heap, wrap_unused_id, None, reserve),
        (false, true)
    );
    assert_eq!(
        super::uses_local_cached(&core.heap, wrap_used_id, None, reserve),
        (true, true)
    );
    Ok(())
}

#[test]
fn stitch_d29e00d5_limit_exhaustion_is_not_cached() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 65_536,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let outer = 35_u32;
    let depth = 33_000_u32;
    let make_branch = |tables: &mut Tables, dom: ExportId| -> Res<(ExportId, TermId)> {
        let bv = push_node(
            tables,
            ExportNode::BVar(outer.saturating_sub(1).saturating_add(depth)),
        )?;
        let mut cur = push_node(tables, ExportNode::Forall(bv, prop))?;
        for _ in 0..depth {
            cur = push_node(tables, ExportNode::Forall(dom, cur))?;
        }
        let _ = push_node(tables, ExportNode::Lam(prop, cur))?;
        let _ = push_node(tables, ExportNode::Lam(ty0, cur))?;
        let id = TermId(tables.resolve_export(cur).ok_or(Fail::Invalid)?.0);
        Ok((cur, id))
    };
    let (left_exp, left) = make_branch(&mut tables, prop)?;
    let (right_exp, right) = make_branch(&mut tables, ty0)?;
    let root_exp = push_node(&mut tables, ExportNode::App(left_exp, right_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(prop, root_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, root_exp))?;
    let root = TermId(tables.resolve_export(root_exp).ok_or(Fail::Invalid)?.0);
    let parent_exp = push_node(&mut tables, ExportNode::Forall(root_exp, prop))?;
    let _ = push_node(&mut tables, ExportNode::Lam(prop, parent_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, parent_exp))?;
    let parent = TermId(tables.resolve_export(parent_exp).ok_or(Fail::Invalid)?.0);

    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let reserve = |words: &mut Vec<u64>, n| words.try_reserve_exact(n).ok();
    assert!(super::bound(&mut core, root, true, true));
    assert_eq!(core.caches.far[0][1].local_get(root), None);

    assert!(!super::bound(&mut core, left, true, true));
    assert_eq!(core.caches.far[0][1].local_get(left), Some(false));
    assert!(!super::bound(&mut core, right, true, true));
    assert_eq!(core.caches.far[0][1].local_get(right), Some(false));

    assert_eq!(
        super::uses_local_cached(&core.heap, root, Some(&core.caches.far[0][1]), reserve),
        (false, true)
    );
    assert!(!super::bound(&mut core, root, true, true));
    assert_eq!(core.caches.far[0][1].local_get(root), Some(false));

    assert_eq!(
        super::uses_local_cached(&core.heap, parent, Some(&core.caches.far[0][1]), reserve),
        (false, true)
    );
    Ok(())
}

fn first_passing(mut lo: u64, mut hi: u64, mut check: impl FnMut(u64) -> bool) -> u64 {
    assert!(check(hi));
    while lo < hi {
        let mid = lo.saturating_add(hi.wrapping_sub(lo).wrapping_shr(1));
        if check(mid) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

#[test]
fn stitch_d29e00d5_nine_hundred_shared_pi_suffix_cliff_matches_main() -> Res<()> {
    let base_limits = Limits {
        max_steps: 500_000,
        max_depth: 16_384,
        max_nodes: 1 << 20,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(base_limits, base_limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let two = tables.push_level(Level::Succ(one)).ok_or(Fail::Nodes)?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let binders = 900_usize;
    let distinct = 450_usize;
    let binders_u32 = u32::try_from(binders).map_err(|_| Fail::Invalid)?;
    let leaf = push_node(&mut tables, ExportNode::BVar(binders_u32))?;
    let mut cur = push_node(&mut tables, ExportNode::Forall(leaf, prop))?;
    let mut prev_dom = prop;
    for i in 0..binders {
        let dom = if i < distinct {
            prev_dom = push_node(&mut tables, ExportNode::Forall(prop, prev_dom))?;
            prev_dom
        } else {
            prop
        };
        cur = push_node(&mut tables, ExportNode::Forall(dom, cur))?;
        let _ = push_node(&mut tables, ExportNode::Lam(prop, cur))?;
        let _ = push_node(&mut tables, ExportNode::Lam(ty0, cur))?;
    }
    let body = push_node(&mut tables, ExportNode::Forall(ty0, cur))?;
    let goal = push_node(&mut tables, ExportNode::Sort(two))?;
    let body_id = TermId(tables.resolve_export(body).ok_or(Fail::Invalid)?.0);
    let goal_id = TermId(tables.resolve_export(goal).ok_or(Fail::Invalid)?.0);
    let run = |switches: Switches, limits: Limits| -> (Res<Val>, u64, usize) {
        let mut core = Core::new(&tables, &lib, limits, switches, true, None);
        let expected = match core.eval(goal_id, &Scope::empty()) {
            Ok(v) => v,
            Err(e) => return (Err(e), core.steps, core.heap.size()),
        };
        let res = core.check_goal(body_id, &Scope::empty(), expected, false);
        (res, core.steps, core.heap.size())
    };
    let (res_all, steps_all, heap_all) = run(Switches::ALL, base_limits);
    let (res_none, _, _) = run(Switches::NONE, base_limits);
    assert!(res_all.is_ok());
    assert!(res_none.is_ok());
    let nodes = |s| {
        first_passing(1, u64::from(base_limits.max_nodes), |mid| {
            let max_nodes = u32::try_from(mid).unwrap_or(u32::MAX);
            run(
                s,
                Limits {
                    max_nodes,
                    ..base_limits
                },
            )
            .0
            .is_ok()
        })
    };
    let steps = |s| {
        first_passing(1, base_limits.max_steps, |max_steps| {
            run(
                s,
                Limits {
                    max_steps,
                    ..base_limits
                },
            )
            .0
            .is_ok()
        })
    };
    let depth = |s| {
        first_passing(1, u64::from(base_limits.max_depth), |mid| {
            let max_depth = u32::try_from(mid).unwrap_or(u32::MAX);
            run(
                s,
                Limits {
                    max_depth,
                    ..base_limits
                },
            )
            .0
            .is_ok()
        })
    };
    let nodes_all = nodes(Switches::ALL);
    let depth_all = depth(Switches::ALL);
    assert_eq!(nodes_all, 903);
    assert_eq!(steps_all, 1_359);
    assert_eq!(heap_all, 3_345);
    assert_eq!(depth_all, 2);
    assert!(nodes_all <= nodes(Switches::NONE));
    assert!(steps(Switches::ALL) <= steps(Switches::NONE));
    assert!(depth_all <= depth(Switches::NONE));
    Ok(())
}

#[test]
fn stitch_d29e00d5_all_vs_none_equivalence_and_tamper_rejection() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    for tamper in [false, true] {
        let mut tables = Tables::new(limits, limits.max_nodes);
        let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
        let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
        let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
        let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
        let outer = 35_u32;
        let depth = 80_usize;
        let depth_u32 = u32::try_from(depth).map_err(|_| Fail::Invalid)?;
        let leaf_bv = push_node(
            &mut tables,
            ExportNode::BVar(outer.saturating_sub(1).saturating_add(depth_u32)),
        )?;
        let mut cur = push_node(&mut tables, ExportNode::Forall(leaf_bv, prop))?;
        for _ in 0..depth {
            cur = push_node(&mut tables, ExportNode::Forall(prop, cur))?;
        }
        let _ = push_node(&mut tables, ExportNode::Lam(ty0, cur))?;
        let _ = push_node(&mut tables, ExportNode::Lam(prop, cur))?;
        let mut val = cur;
        let mut goal = if tamper { prop } else { ty0 };
        for _ in 0..outer {
            val = push_node(&mut tables, ExportNode::Lam(ty0, val))?;
            goal = push_node(&mut tables, ExportNode::Forall(ty0, goal))?;
        }
        let val_id = TermId(tables.resolve_export(val).ok_or(Fail::Invalid)?.0);
        let goal_id = TermId(tables.resolve_export(goal).ok_or(Fail::Invalid)?.0);

        let run = |switches: Switches| -> (Res<Val>, u64, usize) {
            let mut core = Core::new(&tables, &lib, limits, switches, true, None);
            let expected = match core.eval(goal_id, &Scope::empty()) {
                Ok(v) => v,
                Err(e) => return (Err(e), core.steps, 0),
            };
            let res = core.check_goal(val_id, &Scope::empty(), expected, false);
            let far_size = core.caches.far.iter().flatten().map(Far::size).sum();
            (res, core.steps, far_size)
        };
        let (res_all, steps_all, _size_all) = run(Switches::ALL);
        let (res_none, steps_none, size_none) = run(Switches::NONE);
        assert_eq!(res_all.is_ok(), !tamper);
        assert_eq!(res_none.is_ok(), !tamper);
        assert_eq!(size_none, 0);
        assert!(steps_all <= steps_none);
        if tamper {
            assert_eq!(res_all.err(), res_none.err());
        }
    }
    Ok(())
}

#[test]
fn replay_invariant_used_binder_is_fresh_for_its_evaluated_domain() -> Res<()> {
    let lib = Library::new(Vec::new());
    let mut wider = 0;
    let mut farther = 0;
    for depth in 126..=130 {
        let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
        let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
        let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
        let ty = push_node(&mut tables, ExportNode::Sort(one))?;
        let outer = push_node(&mut tables, ExportNode::BVar(depth))?;
        let pi = push_node(&mut tables, ExportNode::Forall(outer, prop))?;
        let domain = push_node(&mut tables, ExportNode::Let(ty, prop, pi))?;
        let body = push_node(&mut tables, ExportNode::BVar(0))?;
        let lam = push_node(&mut tables, ExportNode::Lam(domain, body))?;
        let previous = push_node(&mut tables, ExportNode::BVar(1))?;
        let both = push_node(&mut tables, ExportNode::Let(prop, previous, previous))?;
        let nested = push_node(&mut tables, ExportNode::Lam(previous, both))?;
        let pair = push_node(&mut tables, ExportNode::Lam(prop, nested))?;
        let resolve = |id| {
            tables
                .resolve_export(id)
                .map(|t| TermId(t.0))
                .ok_or(Fail::Invalid)
        };
        let mut core = Core::new(&tables, &lib, LIMITS, Switches::ALL, true, None);
        let sort = core.eval(resolve(ty)?, &Scope::empty())?;
        let mut scope = Scope::empty();
        for level in 0..depth {
            let local = core.heap.local(level, sort)?;
            scope = core.heap.deepen(&scope, local)?;
        }
        for (binder, dom, inner) in [(lam, domain, body), (pair, prop, nested)] {
            let term = resolve(binder)?;
            let reach = core.heap.reach(term, &scope)?;
            let mut newest = Val::NONE;
            let (_, entered) = super::enter_binder(
                &mut core,
                term,
                &scope,
                &mut newest,
                resolve(dom)?,
                resolve(inner)?,
            )?;
            let local = core.heap.lookup(&entered, 0)?;
            let super::Cell::Local { level, ty } = core.heap.cell(local) else {
                return Err(Fail::Invalid.into());
            };
            let captured = core.heap.level(ty);
            assert_eq!(newest, local);
            farther += usize::from(reach > captured);
            wider += usize::from(captured > reach);
            assert!(
                level >= reach && level >= captured,
                "depth {depth}, local {level}, reach {reach}, domain {captured}"
            );
            if binder == pair {
                let next = resolve(nested)?;
                let exact = core.heap.reach(next, &entered)?;
                let (_, deeper) = super::enter_binder(
                    &mut core,
                    next,
                    &entered,
                    &mut newest,
                    resolve(previous)?,
                    resolve(both)?,
                )?;
                assert_eq!(core.heap.lookup(&deeper, 0)?, newest);
                let super::Cell::Local { level, ty } = core.heap.cell(newest) else {
                    return Err(Fail::Invalid.into());
                };
                assert_eq!(level, exact.max(core.heap.level(ty)));
            }
        }
    }
    assert!(farther > 0);
    assert!(wider > 0);
    Ok(())
}
