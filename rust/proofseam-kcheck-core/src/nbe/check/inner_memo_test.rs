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

fn deep_pair(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    width: u32,
) -> Res<(TermId, TermId)> {
    let mut push = |node| tables.push_export(node).ok_or(Fail::Nodes);
    let capture = push(ExportNode::BVar(width.saturating_add(26)))?;
    let (mut lam, mut pi) = (prop, ty);
    for i in (0..26).rev() {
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
