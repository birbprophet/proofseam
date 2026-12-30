use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::model::script::{Made, Random};
use super::super::recall::Key;
use super::super::source::Source;
use super::super::table::{hash1, index, pair};
use super::super::term::{Node, TermId};
use super::heap_reserve_probe::{Target, set_fail_next};
use super::{Cell, FAR, Heap, LANE, NEAR, Scope, Shape, UNKNOWN, UNOPENED, Val, step};
use crate::level::{LevelArena, LevelId, NameId};

const NODES: u32 = 1 << 16;
const INLINE: usize = 14;
const WIDEST: usize = 40;

struct Modelled {
    scope: Scope,
    values: Vec<Val>,
    stay: usize,
}

fn applied(
    heap: &mut Heap<'_>,
    levels: &LevelArena,
    callee: Node,
    uses: &[u32],
) -> Result<TermId, Code> {
    let mut term = heap.terms.make(levels, callee)?;
    for &idx in uses {
        let variable = heap.terms.make(levels, Node::BVar(idx))?;
        term = heap.terms.app(term, variable)?;
    }
    Ok(term)
}

fn picked(random: &mut Random, most: usize) -> Vec<u32> {
    let width = [1, 2, 4, INLINE, INLINE + 1, 20]
        .get(random.below(6))
        .copied()
        .unwrap_or(1);
    let from = random.below(most);
    let mut uses: Vec<u32> = (0..=random.below(width))
        .map(|at| {
            if random.below(3) == 0 {
                random.below(most)
            } else {
                from.saturating_add(at).min(most.saturating_sub(1))
            }
        })
        .filter_map(|idx| u32::try_from(idx).ok())
        .collect();
    uses.sort_unstable();
    uses.dedup();
    uses
}

fn captured(uses: &[u32]) -> Vec<u32> {
    let range = uses.last().map_or(0, |most| most.saturating_add(1));
    let near = uses.iter().copied().filter(|&idx| idx < NEAR);
    near.chain(NEAR..range).collect()
}

fn value_at(values: &[Val], idx: u32) -> Val {
    values.get(index(idx)).copied().unwrap_or(Val::NONE)
}

fn check_term(
    heap: &mut Heap<'_>,
    model: &Modelled,
    (term, root): (TermId, u32),
    uses: &[u32],
    whole: bool,
) -> Result<bool, Code> {
    let captures = captured(uses);
    let wanted: Vec<u32> = core::iter::once(root)
        .chain(captures.iter().map(|&idx| value_at(&model.values, idx).0))
        .collect();
    let mut key = Key::EMPTY;
    heap.key(term, &model.scope, &mut key)?;
    let thunk = heap.close(Shape::Thunk, term, &model.scope)?;
    let Cell::Thunk { env, .. } = heap.cell(thunk) else {
        return Err(Fail::Invalid.into());
    };
    let start = index(env);
    let held = heap.pool.get(start..start.saturating_add(wanted.len()));
    assert_eq!(held, Some(wanted.as_slice()), "{uses:?}");
    let short = captures.len() <= INLINE && uses.iter().all(|&idx| idx < NEAR);
    if key.used == 0 {
        assert!(!short || !whole, "{uses:?}");
        assert_eq!(key.cell, thunk);
        return Ok(false);
    }
    assert!(short, "{uses:?}");
    let words: Vec<u32> = core::iter::once(term.0.wrapping_add(1))
        .chain(wanted.iter().copied())
        .collect();
    assert_eq!(key.used, words.len());
    assert_eq!(key.words.get(..words.len()), Some(words.as_slice()));
    assert!(key.words.iter().skip(words.len()).all(|&word| word == 0));
    let state = wanted
        .iter()
        .skip(1)
        .fold(pair(term.0, root), |state, &value| step(state, value));
    assert_eq!(key.hash, hash1(state));
    Ok(true)
}

fn grown(
    heap: &mut Heap<'_>,
    levels: &LevelArena,
    random: &mut Random,
    model: &mut Modelled,
    level: u32,
) -> Result<(), Code> {
    let value = if random.below(6) == 0 {
        Val::NONE
    } else {
        heap.local(level, Val::NONE)?
    };
    let reopen = random.below(model.stay) == 0;
    match if reopen { 6 } else { random.below(6) } {
        0..=2 => model.scope = heap.bind(&model.scope, value)?,
        3 | 4 => model.scope = heap.deepen(&model.scope, value)?,
        5 => heap.extend(&mut model.scope, value)?,
        _ => {
            let most = model.values.len().clamp(1, WIDEST);
            let uses = picked(random, most);
            let callee = Node::Const {
                name: NameId(0),
                levels: 0,
            };
            let term = applied(heap, levels, callee, &uses)?;
            let closure = heap.close(Shape::Lam, term, &model.scope)?;
            let kept = captured(&uses);
            model.values = (0..kept.last().map_or(0, |most| most.saturating_add(1)))
                .map(|idx| {
                    if kept.contains(&idx) {
                        value_at(&model.values, idx)
                    } else {
                        Val::NONE
                    }
                })
                .collect();
            let mut frame = heap.frame(closure)?;
            heap.grow(&mut frame, value)?;
            model.scope = *frame.scope();
        }
    }
    model.values.insert(0, value);
    Ok(())
}

fn walk(seed: u64, cut: bool) -> Result<(usize, usize), Code> {
    let mut random = Random::new(seed);
    let mut levels = LevelArena::new();
    let level = levels.param(NameId(7)).ok_or(Fail::Invalid)?;
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let root = heap.root(3, 0)?;
    if cut {
        heap.vars.clear();
    }
    let mut model = Modelled {
        scope: heap.scope(root)?,
        values: Vec::new(),
        stay: if seed & 1 == 0 { 4 } else { 60 },
    };
    let (mut inline, mut wide) = (0_usize, 0_usize);
    for depth in 0..64_u32 {
        if random.below(9) == 0 {
            let start = heap.vars_len();
            let mut aside = Modelled {
                scope: model.scope,
                values: model.values.clone(),
                stay: model.stay,
            };
            grown(&mut heap, &levels, &mut random, &mut aside, depth)?;
            check_uses(&mut heap, &levels, &mut random, &aside, level, !cut)?;
            heap.truncate_vars(start);
            assert_eq!(heap.vars_len(), start);
        } else {
            grown(&mut heap, &levels, &mut random, &mut model, depth)?;
        }
        for _ in 0..3 {
            if check_uses(&mut heap, &levels, &mut random, &model, level, !cut)? {
                inline = inline.saturating_add(1);
            } else {
                wide = wide.saturating_add(1);
            }
        }
    }
    Ok((inline, wide))
}

fn check_uses(
    heap: &mut Heap<'_>,
    levels: &LevelArena,
    random: &mut Random,
    model: &Modelled,
    level: LevelId,
    whole: bool,
) -> Result<bool, Code> {
    let most = model.values.len().saturating_add(2).min(WIDEST);
    let uses = picked(random, most);
    let (callee, root) = if random.below(2) == 0 {
        (Node::Sort(level), model.scope.root())
    } else {
        (Node::Nat(0), 0)
    };
    let callee = if root == 0 {
        Node::Const {
            name: NameId(1),
            levels: 0,
        }
    } else {
        callee
    };
    let term = applied(heap, levels, callee, &uses)?;
    check_term(heap, model, (term, root), &uses, whole)
}

#[test]
fn keys_and_closures_match_a_reference_read_one_variable_at_a_time() -> Made<()> {
    let (mut inline, mut wide) = (0_usize, 0_usize);
    for seed in 0..400 {
        let (short, long) = walk(seed, false).map_err(|err| format!("{seed}: {err:?}"))?;
        inline = inline.saturating_add(short);
        wide = wide.saturating_add(long);
    }
    assert!(inline > 20_000 && wide > 4_000, "{inline} {wide}");
    Ok(())
}

#[test]
fn a_cut_lane_never_drops_a_captured_value() -> Made<()> {
    for seed in 0..400 {
        walk(seed, true).map_err(|err| format!("{seed}: {err:?}"))?;
    }
    Ok(())
}

#[test]
fn a_heap_without_its_lane_refuses_every_scope_until_cleared() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let levels = LevelArena::new();
    let invalid = Some(Code::from(Fail::Invalid));
    for _ in 0..3 {
        set_fail_next(Some(Target::Lane));
        heap.clear();
        set_fail_next(None);
        let start = heap.vars_len();
        heap.truncate_vars(start);
        assert_eq!((heap.vars.len(), heap.vars_len()), (0, start));
        let callee = Node::Const {
            name: NameId(0),
            levels: 0,
        };
        let term = applied(&mut heap, &levels, callee, &[0])?;
        let empty = Scope::empty();
        assert_eq!(heap.scope(0).err(), invalid);
        assert_eq!(heap.root_frame(0).err(), invalid);
        assert_eq!(heap.root(1, 0).err(), Some(Fail::Nodes.into()));
        assert_eq!(heap.bind(&empty, Val::NONE).err(), invalid);
        assert_eq!(heap.deepen(&empty, Val::NONE).err(), invalid);
        assert_eq!(heap.close(Shape::Lam, term, &empty).err(), invalid);
        assert_eq!(
            heap.key(term, &empty, &mut Key::EMPTY.clone()).err(),
            invalid
        );
        assert_eq!(heap.vars.len(), 0);
        heap.clear();
        assert_eq!((heap.vars.len(), heap.vars_len()), (LANE, 0));
        let scope = heap.bind(&heap.scope(0)?, Val::NONE)?;
        assert_eq!((scope.top, heap.vars_len()), (LANE + 1, 1));
    }
    Ok(())
}

#[test]
fn every_entry_accepts_exactly_the_scopes_live_is_defined_to() -> Result<(), Code> {
    let source = Source::new(NODES);
    let levels = LevelArena::new();
    for size in 0..4_u32 {
        let mut heap = Heap::new(&source, NODES, true, true);
        let mut scope = heap.scope(0)?;
        for at in 0..size {
            heap.root(at, 0)?;
            let value = heap.local(at, Val::NONE)?;
            scope = heap.deepen(&scope, value)?;
        }
        let callee = Node::Const {
            name: NameId(0),
            levels: 0,
        };
        let term = applied(&mut heap, &levels, callee, &[0])?;
        let info = *heap.terms.get(term);
        let near = |len: usize| -> Vec<u32> {
            let len = u32::try_from(len).unwrap_or(0);
            let edge = [0, 1, len.wrapping_sub(1), len, len.saturating_add(1)];
            let far = [FAR, UNKNOWN - 1, UNKNOWN];
            edge.into_iter().chain(far).collect()
        };
        let mut accepted = 0;
        for root in near(heap.roots.len()) {
            for context in near(heap.contexts.len()) {
                for epoch in [heap.epoch, heap.epoch.wrapping_add(1), UNOPENED] {
                    let tried = Scope {
                        root,
                        context,
                        epoch,
                        ..scope
                    };
                    let rooted = index(root) < heap.roots.len();
                    let linked = context == UNKNOWN || index(context) < heap.contexts.len();
                    let known = heap.current(&tried) && rooted && linked;
                    assert_eq!(heap.live(&tried).is_ok(), known, "{tried:?}");
                    let key = &mut Key::EMPTY.clone();
                    let found = [
                        heap.close(Shape::Lam, term, &tried).err(),
                        heap.close_of(Shape::Lam, term, &info, &tried).err(),
                        heap.key_near(term, &info, &tried, key).err(),
                        heap.key_of(term, &info, &tried, key).err(),
                    ];
                    let wanted = (!known).then(|| Code::from(Fail::Invalid));
                    assert_eq!(found, [wanted; 4], "{tried:?}");
                    accepted += i32::from(known);
                }
            }
        }
        assert!(accepted > 0);
    }
    Ok(())
}

#[test]
fn root_notes_are_exact_and_end_with_the_epoch() -> Made<()> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let fail = |err: Code| -> String { format!("{err:?}") };
    let mut lists = Vec::new();
    for at in 0..24_u32 {
        let list = heap.terms.level_list(&[LevelId(at)]).map_err(fail)?;
        lists.push(list);
    }
    let mut hits = 0_usize;
    for seed in 0..60 {
        let mut random = Random::new(seed);
        heap.clear();
        let mut noted = Vec::new();
        for _ in 0..200 {
            let params = u32::try_from(random.below(24)).unwrap_or(0);
            let list = random.pick(&lists)?;
            let root = u32::try_from(random.below(1 << 20)).unwrap_or(0);
            let name = NameId(u32::try_from(random.below(24)).unwrap_or(0));
            for cell in [
                Cell::Const { name, levels: list },
                Cell::Sort(LevelId(params)),
            ] {
                let made = heap.make(cell).map_err(fail)?;
                assert_eq!(heap.cell(made), cell);
            }
            if let Some(known) = heap.known_root(params, list) {
                let wanted = noted
                    .iter()
                    .rev()
                    .find(|at: &&(u32, u32, u32)| (at.0, at.1) == (params, list));
                assert_eq!(wanted.map(|at| at.2), Some(known));
                hits = hits.saturating_add(1);
            }
            heap.note_root(params, list, root);
            assert_eq!(heap.known_root(params, list), Some(root));
            noted.push((params, list, root));
        }
        heap.clear();
        for (params, list, _) in noted {
            assert_eq!(heap.known_root(params, list), None);
        }
    }
    assert!(hits > 500, "{hits}");
    Ok(())
}

#[test]
fn replay_invariant_application_arguments_exclude_the_missing_sentinel() -> Result<(), Code> {
    let source = Source::new(NODES);
    for cached in [false, true] {
        for width in 1..=super::FLAT_APP_LIMIT.saturating_add(1) {
            let mut heap = Heap::new(&source, NODES, cached, cached);
            let function = heap.make(Cell::Sort(LevelId(0)))?;
            let arg = heap.local(1, function)?;
            let valid = alloc::vec![arg; width];
            let app = heap.apply(function, &valid)?;
            let mut stored = Vec::new();
            heap.extend_args(app, &mut stored)?;
            assert_eq!(stored, valid);
            for index in 0..width {
                let mut args = valid.clone();
                *args.get_mut(index).ok_or(Fail::Invalid)? = Val::NONE;
                assert_eq!(
                    heap.apply(function, &args),
                    Err(Fail::Invalid.into()),
                    "width {width}, position {index}"
                );
                if width <= super::SHORT_APP {
                    let mut short = [arg; super::SHORT_APP];
                    *short.get_mut(index).ok_or(Fail::Invalid)? = Val::NONE;
                    assert_eq!(
                        heap.apply_short(function, &short, width),
                        Err(Fail::Invalid.into())
                    );
                }
            }
            assert!(!heap.args.contains(&Val::NONE));
        }
    }
    Ok(())
}
