use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::recall::Key;
use super::super::source::Source;
use super::super::table::{hash1, pair};
use super::super::term::{Node, TermId};
use super::{Cell, DEEP, Heap, ID_LIMIT, NEAR, Reach, Scope, Shape, UNKNOWN, UNOPENED, Val};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::Nat;

const NODES: u32 = 1 << 16;
const SHAPES: [Shape; 3] = [Shape::Lam, Shape::Pi, Shape::Thunk];

fn links(way: u32, level: u32) -> bool {
    match way {
        0 => false,
        1 => true,
        2 => level >= DEEP,
        3 => level < DEEP,
        _ => hash1(pair(way, level)) & 1 == 0,
    }
}

fn step(
    heap: &mut Heap<'_>,
    scope: &Scope,
    value: Val,
    way: u32,
    level: u32,
) -> Result<Scope, Code> {
    if links(way, level) {
        heap.deepen(scope, value)
    } else {
        heap.bind(scope, value)
    }
}

fn applied(heap: &mut Heap<'_>, levels: &LevelArena, uses: &[u32]) -> Result<TermId, Code> {
    let mut term = heap.terms.make(
        levels,
        Node::Const {
            name: NameId(0),
            levels: 0,
        },
    )?;
    for &idx in uses {
        let variable = heap.terms.make(levels, Node::BVar(idx))?;
        term = heap.terms.app(term, variable)?;
    }
    Ok(term)
}

fn filled(heap: &mut Heap<'_>, count: u32, way: u32) -> Result<(Scope, Vec<Val>), Code> {
    let mut scope = Scope::empty();
    let mut values = Vec::new();
    for level in 0..count {
        let value = heap.local(level, Val::NONE)?;
        scope = step(heap, &scope, value, way, level)?;
        values.insert(0, value);
    }
    Ok((scope, values))
}

fn captured(uses: &[u32], idx: u32) -> bool {
    let range = uses.iter().max().map_or(0, |most| most.saturating_add(1));
    idx < range && (range > DEEP || idx >= NEAR || uses.contains(&idx))
}

fn check_reads(heap: &mut Heap<'_>, uses: &[u32], at: Val, values: &[Val]) -> Result<(), Code> {
    let mut scope = heap.opened(at)?;
    for bound in 0..3 {
        for (idx, &value) in (0..).zip(values) {
            let wanted = if captured(uses, idx) && value != Val::NONE {
                Ok(value)
            } else {
                Err(Code::from(Fail::Loose))
            };
            assert_eq!(
                heap.lookup(&scope, idx.wrapping_add(bound)),
                wanted,
                "{uses:?} {idx}"
            );
        }
        assert_eq!(heap.lookup(&scope, 1 << 12), Err(Fail::Loose.into()));
        heap.extend(&mut scope, Val(1))?;
    }
    Ok(())
}

#[test]
fn direct_arguments_match_the_collected_spine_at_every_width() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let mut args = Vec::new();
    for level in 0..130 {
        args.push(heap.local(level, Val::NONE)?);
    }
    let root = heap.local(500, Val::NONE)?;
    for width in 0..=args.len() {
        let at = heap.apply(root, args.get(..width).unwrap_or_default())?;
        let mut spine = Vec::new();
        heap.extend_args(at, &mut spine)?;
        assert_eq!(spine.len(), width);
        for past in 0..width.saturating_add(3) {
            let wanted = spine.get(past).copied();
            assert_eq!(heap.app_arg(at, past), wanted, "{width} {past}");
        }
        assert_eq!(heap.app_arg(at, usize::MAX), None);
    }
    Ok(())
}

#[test]
fn keys_stay_inline_exactly_up_to_fourteen_captures() -> Result<(), Code> {
    let levels = LevelArena::new();
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let mut scope = Scope::empty();
    for level in 0..31 {
        let value = heap.local(level, Val::NONE)?;
        scope = heap.bind(&scope, value)?;
    }
    for count in 1..=31_u32 {
        for start in 0..=31_u32.saturating_sub(count) {
            let uses: Vec<u32> = (start..start.saturating_add(count)).collect();
            let term = applied(&mut heap, &levels, &uses)?;
            let mut key = Key::EMPTY;
            heap.key(term, &scope, &mut key)?;
            let size = usize::try_from(count).unwrap_or(0).saturating_add(2);
            assert_eq!(
                key.used,
                if count <= 14 { size } else { 0 },
                "{start} {count}"
            );
            assert_eq!(key.cell == Val::NONE, count <= 14, "{start} {count}");
        }
    }
    Ok(())
}

#[test]
fn closures_read_only_what_they_captured() -> Result<(), Code> {
    let levels = LevelArena::new();
    let mut state = 1_u64;
    let mut next = |bound: u32| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state % u64::from(bound)).unwrap_or(0)
    };
    let edges = [0, 30, 31, 32, 33, 126, 127, 128, 129, 150];
    for way in 0..8 {
        for shape in SHAPES {
            for edge in edges {
                for extra in 0..4 {
                    let source = Source::new(NODES);
                    let mut heap = Heap::new(&source, NODES, true, true);
                    let (scope, values) = filled(&mut heap, 160, way)?;
                    let mut first = Vec::from([edge]);
                    first.extend((0..extra).map(|_| next(edge + 1)));
                    let second = [next(160), next(160)];
                    let mut closed = Vec::new();
                    for uses in [first.as_slice(), &second] {
                        let term = applied(&mut heap, &levels, uses)?;
                        closed.push((uses, heap.close(shape, term, &scope)?));
                    }
                    for near in [31, 40, 127] {
                        let term = applied(&mut heap, &levels, &[near])?;
                        heap.close(shape, term, &scope)?;
                    }
                    for (uses, at) in closed {
                        check_reads(&mut heap, uses, at, &values)?;
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn closures_never_regain_what_an_outer_closure_dropped() -> Result<(), Code> {
    let levels = LevelArena::new();
    let mut state = 1_u64;
    let mut next = |bound: u32| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state % u64::from(bound)).unwrap_or(0)
    };
    for way in 0..8 {
        for edge in [30, 31, 32, 126, 127, 128, 129, 130, 150] {
            for added in [0, 1, 2, 30, 40] {
                for past in 0..6 {
                    let source = Source::new(NODES);
                    let mut heap = Heap::new(&source, NODES, true, true);
                    let (mut scope, mut view) = filled(&mut heap, 160, way)?;
                    let mut last = edge;
                    for round in 0..4 {
                        let uses = [last, next(last + 1)];
                        let term = applied(&mut heap, &levels, &uses)?;
                        let at = heap.close(Shape::Thunk, term, &scope)?;
                        check_reads(&mut heap, &uses, at, &view)?;
                        scope = heap.opened(at)?;
                        for (idx, value) in (0..).zip(&mut view) {
                            if !captured(&uses, idx) {
                                *value = Val::NONE;
                            }
                        }
                        for own in 0..added {
                            let level = 200 + round * 50 + own;
                            let value = heap.local(level, Val::NONE)?;
                            scope = step(&mut heap, &scope, value, way, level)?;
                            view.insert(0, value);
                        }
                        last = (last + added + past).saturating_sub(1);
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn covers_compares_one_closure_with_its_own_captures() -> Result<(), Code> {
    let levels = LevelArena::new();
    let sets: [&[u32]; 9] = [
        &[31],
        &[33],
        &[32],
        &[0],
        &[0, 31],
        &[2, 30],
        &[1, 40],
        &[127],
        &[128],
    ];
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let mut scopes = Vec::new();
    for changed in [None, Some(31), Some(33), Some(0), Some(40), Some(127)] {
        let mut scope = Scope::empty();
        let mut view = Vec::new();
        for idx in (0..160_u32).rev() {
            let value = if idx == 32 {
                Val::NONE
            } else if changed == Some(idx) {
                heap.local(33, Val::NONE)?
            } else {
                heap.local(idx, Val::NONE)?
            };
            scope = heap.deepen(&scope, value)?;
            view.insert(0, value);
        }
        scopes.push((scope, view));
    }
    let reads = |uses: &[u32], view: &[Val]| -> Vec<Val> {
        (0..)
            .zip(view)
            .filter(|&(idx, _)| captured(uses, idx))
            .map(|(_, &value)| value)
            .collect()
    };
    let mut closed = Vec::new();
    for uses in sets {
        let term = applied(&mut heap, &levels, uses)?;
        for (scope, view) in &scopes {
            let at = heap.close(Shape::Lam, term, scope)?;
            closed.push((uses, at, reads(uses, view)));
        }
    }
    for uses in sets {
        let term = applied(&mut heap, &levels, uses)?;
        for (scope, view) in &scopes {
            for (own, at, captures) in &closed {
                let same = *own == uses && *captures == reads(uses, view);
                let shallow = uses.iter().all(|&idx| idx < DEEP);
                let found = heap.covers(term, scope, *at);
                assert_eq!(found, same && shallow, "{uses:?} {own:?}");
            }
            for &value in view {
                assert!(!heap.covers(term, scope, value));
            }
        }
    }
    Ok(())
}

#[test]
fn every_mix_of_binding_steps_builds_the_same_closure() -> Result<(), Code> {
    let levels = LevelArena::new();
    for count in [1, 31, 32, 127, 128, 129, 130, 131, 160] {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let uses = [count - 1];
        let term = applied(&mut heap, &levels, &uses)?;
        let (scope, _) = filled(&mut heap, count, 0)?;
        let wanted = heap.close(Shape::Thunk, term, &scope)?;
        assert!(heap.reach(term, &scope)?.within(heap.level(wanted)));
        for way in 0..64 {
            let (scope, values) = filled(&mut heap, count, way)?;
            let at = heap.close(Shape::Thunk, term, &scope)?;
            assert_eq!(at, wanted, "{count} {way}");
            assert!(heap.reach(term, &scope)?.within(heap.level(at)));
            check_reads(&mut heap, &uses, at, &values)?;
        }
    }
    Ok(())
}

#[test]
fn missing_handles_are_refused_and_add_nothing() -> Result<(), Code> {
    let levels = LevelArena::new();
    let invalid = Code::from(Fail::Invalid);
    for stored in 0..6 {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, NODES, true, true);
        let mut terms = Vec::new();
        for idx in 0..stored {
            terms.push(heap.terms.make(&levels, Node::BVar(idx * 40))?);
        }
        let (mut scope, _) = filled(&mut heap, stored * 40, 1)?;
        let mut closed = Vec::new();
        for &term in &terms {
            closed.push(heap.close(Shape::Pi, term, &scope)?);
        }
        let size = heap.size();
        let vars = heap.vars_len();
        for past in 0..4_u32 {
            for bad in [past, (1 << 31) + stored + past, u32::MAX - past].map(TermId) {
                for shape in SHAPES {
                    for scope in [Scope::empty(), scope] {
                        assert_eq!(heap.close(shape, bad, &scope), Err(invalid));
                    }
                }
                assert_eq!(heap.key(bad, &scope, &mut Key::EMPTY.clone()), Err(invalid));
                assert_eq!(heap.reach(bad, &scope), Err(invalid));
                assert!(!heap.terms.params_declared(bad, &[]));
                for &at in &closed {
                    assert!(!heap.covers(bad, &scope, at));
                }
                for &good in terms.iter().chain([&bad]) {
                    for node in [
                        Node::App(bad, good),
                        Node::App(good, bad),
                        Node::Lam(bad, good),
                        Node::Pi(good, bad),
                        Node::Let(bad, good, good),
                        Node::Let(good, bad, good),
                        Node::Let(good, good, bad),
                        Node::Proj {
                            name: NameId(0),
                            idx: 0,
                            value: bad,
                        },
                    ] {
                        assert_eq!(heap.terms.make(&levels, node), Err(invalid));
                    }
                    assert_eq!(heap.terms.app(bad, good), Err(invalid));
                    assert_eq!(heap.terms.app(good, bad), Err(invalid));
                }
            }
            let slots = u32::try_from(heap.slots.len()).map_err(|_| Fail::Nodes)?;
            for bad in [slots + past, u32::MAX - past].map(Val) {
                for good in [Val::NONE, Val(1), bad] {
                    assert_eq!(heap.app(bad, good), Err(invalid));
                    assert_eq!(heap.app(good, bad), Err(invalid));
                }
                let proj = Cell::Proj {
                    name: NameId(0),
                    idx: 0,
                    value: bad,
                };
                assert_eq!(heap.make(proj), Err(invalid));
                assert_eq!(heap.make(Cell::PiOf(bad)), Err(invalid));
                assert_eq!(heap.local(0, bad), Err(invalid));
                assert_eq!(heap.bind(&scope, bad).err(), Some(invalid));
                assert_eq!(heap.deepen(&scope, bad).err(), Some(invalid));
                assert_eq!(heap.extend(&mut scope, bad), Err(invalid));
                assert_eq!(heap.opened(bad).err(), Some(invalid));
            }
            assert_eq!(heap.root(0, past + 1), Err(invalid));
            assert_eq!(heap.scope(past + 1).err(), Some(invalid));
            let unrooted = Scope {
                root: past + 1,
                ..heap.scope(0)?
            };
            for &term in &terms {
                assert_eq!(heap.close(Shape::Lam, term, &unrooted), Err(invalid));
                assert_eq!(heap.reach(term, &unrooted), Err(invalid));
            }
        }
        assert_eq!((heap.size(), heap.vars_len()), (size, vars));
    }
    Ok(())
}

fn sizes(heap: &Heap<'_>) -> [usize; 6] {
    [
        heap.slots.len(),
        heap.pool.len(),
        heap.vars.len(),
        heap.roots.len(),
        heap.contexts.len(),
        heap.terms.scratch_len(),
    ]
}

fn check_refused(heap: &mut Heap<'_>, scope: &Scope, terms: &[TermId]) {
    for idx in [0, 1, 30, 31, 128, u32::MAX] {
        assert_eq!(heap.lookup(scope, idx), Err(Fail::Invalid.into()));
        assert_eq!(heap.peek(scope, idx), Val::NONE);
    }
    check_unusable(heap, scope, terms);
}

fn check_unusable(heap: &mut Heap<'_>, scope: &Scope, terms: &[TermId]) {
    let invalid = Code::from(Fail::Invalid);
    let before = sizes(heap);
    for value in [Val::NONE, Val(1)] {
        assert_eq!(heap.bind(scope, value).err(), Some(invalid));
        assert_eq!(heap.deepen(scope, value).err(), Some(invalid));
        assert_eq!(heap.extend(&mut scope.clone(), value), Err(invalid));
        let (mut own, mut other) = (*scope, *scope);
        assert_eq!(heap.bind_pair(&mut own, &mut other, value), Err(invalid));
    }
    for &term in terms {
        for shape in SHAPES {
            assert_eq!(heap.close(shape, term, scope), Err(invalid));
        }
        assert_eq!(heap.reach(term, scope), Err(invalid));
        assert_eq!(heap.key(term, scope, &mut Key::EMPTY.clone()), Err(invalid));
    }
    assert_eq!(sizes(heap), before);
    for (id, context) in (0_u32..).zip(&heap.contexts).skip(1) {
        assert!(context.parent < id && context.level().word() < ID_LIMIT);
    }
}

#[test]
fn a_scope_from_before_a_clear_cannot_link_to_itself() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, 1024, true, true);
    let root = Scope::empty();
    let first = heap.local(0, Val::NONE)?;
    let old = heap.deepen(&root, first)?;
    heap.clear();
    let second = heap.local(1, Val::NONE)?;
    heap.bind(&root, second)?;
    check_refused(&mut heap, &old, &[]);
    Ok(())
}

#[test]
fn scopes_work_only_in_the_heap_and_epoch_that_made_them() -> Result<(), Code> {
    let levels = LevelArena::new();
    for count in [1, 2, 31, 32, 129, 160] {
        for way in 0..6 {
            let source = Source::new(NODES);
            let mut heaps = [
                Heap::new(&source, NODES, true, true),
                Heap::new(&source, NODES, true, true),
            ];
            let mut old: Vec<Scope> = Vec::new();
            for round in 0..5_u32 {
                for heap in &mut heaps {
                    for _ in 0..=round & 1 {
                        heap.clear();
                    }
                    let mut terms = Vec::new();
                    for uses in [&[][..], &[0], &[count - 1]] {
                        terms.push(applied(heap, &levels, uses)?);
                    }
                    let (scope, values) = filled(heap, count, way)?;
                    let mut made = Vec::from([scope]);
                    for &term in &terms {
                        let at = heap.close(Shape::Lam, term, &scope)?;
                        let shallow = heap.terms.range(term, heap.terms.get(term)) <= DEEP;
                        assert_eq!(heap.covers(term, &scope, at), shallow);
                        for stale in &old {
                            assert!(!heap.covers(term, stale, at));
                        }
                        made.push(heap.opened(at)?);
                    }
                    assert_eq!(heap.lookup(&scope, 0).ok(), values.first().copied());
                    for stale in &old {
                        check_refused(heap, stale, &terms);
                    }
                    for scope in &made {
                        heap.bind(scope, Val::NONE)?;
                        heap.deepen(scope, Val::NONE)?;
                    }
                    old.extend(made);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn roots_with_equal_ids_do_not_carry_over() -> Result<(), Code> {
    let mut levels = LevelArena::new();
    let level = levels.param(NameId(0)).ok_or(Fail::Invalid)?;
    for count in 1..5_u32 {
        let source = Source::new(NODES);
        let mut heaps = [
            Heap::new(&source, NODES, true, true),
            Heap::new(&source, NODES, true, true),
        ];
        let mut old: Vec<(Scope, (u32, u32))> = Vec::new();
        for round in 0..4_u32 {
            for (side, heap) in (0_u32..).zip(&mut heaps) {
                heap.clear();
                let term = heap.terms.make(&levels, Node::Sort(level))?;
                heap.make(Cell::Sort(level))?;
                let mut fresh = Vec::new();
                for id in 1..=count {
                    let parts = (round * 100 + side * 10 + id, 0);
                    assert_eq!(heap.root(parts.0, parts.1), Ok(id));
                    fresh.push((heap.scope(id)?, parts));
                }
                for (scope, parts) in &fresh {
                    assert_eq!(heap.root_parts(scope.root), Some(*parts));
                    let at = heap.close(Shape::Lam, term, scope)?;
                    assert_eq!(heap.opened(at)?.root, scope.root);
                    assert!(heap.covers(term, scope, at));
                    for (stale, parts) in &old {
                        assert_ne!(heap.root_parts(stale.root), Some(*parts));
                        assert!(!heap.covers(term, stale, at));
                    }
                    let loose = Scope {
                        epoch: UNOPENED,
                        ..*scope
                    };
                    assert!(!heap.covers(term, &loose, at));
                    check_refused(heap, &loose, &[term]);
                }
                for (stale, _) in &old {
                    check_refused(heap, stale, &[term]);
                }
                for scope in [Scope::empty(), heap.scope(0)?] {
                    let inner = heap.bind(&scope, Val(1))?;
                    assert_eq!(heap.lookup(&inner, 0), Ok(Val(1)));
                }
                old.extend(fresh);
            }
        }
    }
    Ok(())
}

#[test]
fn scopes_with_missing_parts_are_refused_and_change_nothing() -> Result<(), Code> {
    let levels = LevelArena::new();
    for roots in 0..4_u32 {
        for count in [1, 31, 129] {
            let source = Source::new(NODES);
            let mut heap = Heap::new(&source, NODES, true, true);
            for params in 0..roots {
                heap.root(params, 0)?;
            }
            let term = applied(&mut heap, &levels, &[count - 1])?;
            let (scope, _) = filled(&mut heap, count, 1)?;
            let contexts = u32::try_from(heap.contexts.len()).map_err(|_| Fail::Nodes)?;
            for past in [0, 1, 7] {
                for root in [roots + 1 + past, u32::MAX - past] {
                    assert_eq!(heap.scope(root).err(), Some(Fail::Invalid.into()));
                    let bare = heap.scope(0)?;
                    check_unusable(&mut heap, &Scope { root, ..bare }, &[term]);
                    check_unusable(&mut heap, &Scope { root, ..scope }, &[term]);
                }
                for context in [contexts + past, UNKNOWN - 1 - past] {
                    check_unusable(&mut heap, &Scope { context, ..scope }, &[term]);
                }
                let gap = usize::try_from(past).unwrap_or(0);
                let before = sizes(&heap);
                for bad in [
                    Scope {
                        top: heap.vars.len() + 1 + gap,
                        ..scope
                    },
                    Scope { top: 0, ..scope },
                    Scope {
                        count: u32::MAX - past,
                        ..scope
                    },
                ] {
                    let invalid = Some(Code::from(Fail::Invalid));
                    assert_eq!(heap.bind(&bad, Val(1)).err(), invalid);
                    assert_eq!(heap.deepen(&bad, Val(1)).err(), invalid);
                    assert_eq!(heap.extend(&mut bad.clone(), Val(1)).err(), invalid);
                }
                assert_eq!(sizes(&heap), before);
            }
            for root in 0..=roots {
                let value = heap.local(count, Val::NONE)?;
                let scope = heap.deepen(&heap.scope(root)?, value)?;
                assert_eq!(heap.lookup(&scope, 0), Ok(value));
            }
        }
    }
    Ok(())
}

#[test]
fn a_full_heap_refuses_to_deepen_without_binding() -> Result<(), Code> {
    for room in 2..40 {
        let source = Source::new(NODES);
        let mut heap = Heap::new(&source, room, true, true);
        let value = heap.local(0, Val::NONE)?;
        let mut scope = Scope::empty();
        for _ in 1..room {
            scope = heap.deepen(&scope, value)?;
        }
        let before = sizes(&heap);
        assert_eq!(heap.deepen(&scope, value).err(), Some(Fail::Nodes.into()));
        assert_eq!(sizes(&heap), before);
    }
    Ok(())
}

#[test]
fn only_closures_open_or_cover() -> Result<(), Code> {
    let levels = LevelArena::new();
    for uses in [&[0_u32][..], &[31], &[33], &[0, 40], &[128], &[]] {
        let mut source = Source::new(NODES);
        source.intern_nat(Nat::ZERO).ok_or(Fail::Nodes)?;
        source.intern_text("").ok_or(Fail::Nodes)?;
        let mut heap = Heap::new(&source, NODES, true, true);
        let (scope, values) = filled(&mut heap, 160, 1)?;
        let term = applied(&mut heap, &levels, uses)?;
        let mut closed = Vec::new();
        for shape in SHAPES {
            let at = heap.close(shape, term, &scope)?;
            closed.push(at);
            check_reads(&mut heap, uses, at, &values)?;
            assert_eq!(heap.covers(term, &scope, at), !uses.contains(&128));
            heap.app(at, at)?;
            for cell in [
                Cell::PiOf(at),
                Cell::Proj {
                    name: NameId(0),
                    idx: 0,
                    value: at,
                },
                Cell::Local {
                    level: Reach::UNIQUE.word(),
                    ty: at,
                },
                Cell::Const {
                    name: NameId(0),
                    levels: 0,
                },
                Cell::Sort(LevelId(0)),
                Cell::Nat(0),
                Cell::Str(0),
                Cell::Bytes(0),
            ] {
                heap.make(cell)?;
            }
        }
        let slots = u32::try_from(heap.slots.len()).map_err(|_| Fail::Nodes)?;
        for id in (0..slots + 8).chain([ID_LIMIT, u32::MAX]) {
            let at = Val(id);
            if !closed.contains(&at) {
                assert_eq!(heap.opened(at).err(), Some(Fail::Invalid.into()));
                assert!(!heap.covers(term, &scope, at));
            }
        }
    }
    Ok(())
}

#[test]
fn locals_have_one_level_however_they_are_made() -> Result<(), Code> {
    for share in [false, true] {
        for order in 0..8_u32 {
            let source = Source::new(NODES);
            let mut heap = Heap::new(&source, NODES, true, share);
            for level in [0, 1, 5, 29, 127, 128, ID_LIMIT - 2] {
                let ty = heap.make(Cell::Sort(LevelId(level)))?;
                let level = heap.position(level);
                let alone = Reach::at(level).ok_or(Fail::Nodes)?;
                let mut made = Vec::new();
                for step in 0..3 {
                    made.push(if order.wrapping_shr(step) & 1 == 0 {
                        heap.local(level, ty)?
                    } else {
                        heap.make(Cell::Local { level, ty })?
                    });
                }
                for &at in &made {
                    assert_eq!(heap.cell(at), Cell::Local { level, ty });
                    assert_eq!((heap.level(at), heap.mark(at)), (alone, alone));
                    assert_eq!(heap.head(at), at);
                    let applied = heap.app(ty, at)?;
                    assert_eq!(heap.level(applied), alone);
                    for cell in [
                        Cell::PiOf(at),
                        Cell::Proj {
                            name: NameId(0),
                            idx: 0,
                            value: at,
                        },
                    ] {
                        let outer = heap.make(cell)?;
                        assert_eq!(heap.level(outer), alone);
                    }
                }
                made.dedup();
                assert_eq!(made.len(), if share { 1 } else { 3 });
            }
            for level in [ID_LIMIT - 1, ID_LIMIT, u32::MAX] {
                let ty = heap.make(Cell::Sort(LevelId(0)))?;
                let failed = Err(Fail::Nodes.into());
                assert_eq!(heap.make(Cell::Local { level, ty }), failed);
                assert_eq!(heap.local(level, ty), failed);
            }
        }
    }
    Ok(())
}

#[test]
fn cells_are_level_zero_or_refused_when_they_name_no_value() -> Result<(), Code> {
    let mut source = Source::new(NODES);
    for id in 0..64_u32 {
        let mut heap = Heap::new(&source, NODES, true, true);
        let name = NameId(id);
        let missing = [
            Cell::Const {
                name,
                levels: id + 1,
            },
            Cell::Nat(id),
            Cell::Str(id),
            Cell::Bytes(id),
        ];
        for cell in missing {
            assert_eq!(heap.make(cell), Err(Fail::Invalid.into()));
        }
        let text = "a".repeat(usize::try_from(id).unwrap_or(0));
        let nat = Nat::from(u64::from(id));
        source.intern_levels(&[LevelId(id)]).ok_or(Fail::Nodes)?;
        source.intern_nat(nat).ok_or(Fail::Nodes)?;
        source.intern_text(&text).ok_or(Fail::Nodes)?;
        let mut heap = Heap::new(&source, NODES, true, true);
        for cell in [
            Cell::Const { name, levels: id },
            Cell::Sort(LevelId(id)),
            Cell::Nat(id),
            Cell::Str(id),
            Cell::Bytes(id),
        ] {
            let at = heap.make(cell)?;
            assert_eq!((heap.cell(at), heap.level(at)), (cell, Reach::EMPTY));
            assert_eq!(heap.make(cell), Ok(at));
        }
        let size = heap.size();
        let term = TermId(id);
        for cell in [
            Cell::Void,
            Cell::App { start: 0, count: 1 },
            Cell::AppStep {
                prev: Val::NONE,
                arg: Val::NONE,
                count: 2,
            },
            Cell::Lam { term, env: id },
            Cell::Pi { term, env: id },
            Cell::Thunk { term, env: id },
        ] {
            assert_eq!(heap.make(cell), Err(Fail::Invalid.into()));
        }
        assert_eq!(heap.size(), size);
    }
    Ok(())
}

fn joined_level(heap: &Heap<'_>, view: &[Val], uses: &[u32]) -> Reach {
    uses.iter()
        .filter_map(|&idx| {
            view.get(usize::try_from(idx).unwrap_or(usize::MAX))
                .copied()
        })
        .filter(|&v| v != Val::NONE)
        .map(|v| heap.level(v))
        .fold(Reach::EMPTY, Reach::max)
}

#[path = "extra_test.rs"]
mod extra_test;
