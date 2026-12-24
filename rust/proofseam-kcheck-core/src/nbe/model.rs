use alloc::vec::Vec;

use super::fail::{Fail, Res};
use super::source::{Binding, Records};
use super::term::{Node, TermId, Terms};
use super::value::{Cell, Heap, Shape, Val};
use crate::expr::{ExportId, ExportNode};
use crate::level::LevelArena;

const NODES: u32 = 1 << 16;

struct Random(u64);

impl Random {
    fn below(&mut self, limit: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        u32::try_from(self.0.checked_rem(u64::from(limit)).unwrap_or(0)).unwrap_or(0)
    }
}

fn pick<T: Copy>(random: &mut Random, options: &[T]) -> Res<T> {
    let count = u32::try_from(options.len()).unwrap_or(1);
    let at = place(random.below(count));
    options.get(at).copied().ok_or_else(|| Fail::Invalid.into())
}

const fn count(slot: &mut usize) {
    *slot = slot.saturating_add(1);
}

fn environment(heap: &Heap, closure: Val) -> Res<u32> {
    match heap.cell(closure) {
        Cell::Lam { env, .. } => Ok(env),
        _ => Err(Fail::Invalid.into()),
    }
}

fn place(at: u32) -> usize {
    usize::try_from(at).unwrap_or(usize::MAX)
}

fn reading(heap: &mut Heap, levels: &LevelArena, used: &[u32]) -> Option<TermId> {
    let mut whole: Option<ExportId> = None;
    for &idx in used {
        let var = heap.terms.push_export(levels, ExportNode::BVar(idx))?;
        whole = Some(match whole {
            Some(before) => heap.terms.push_app(before, var)?,
            None => var,
        });
    }
    let at = heap.terms.resolve_export(whole?)?;
    Some(TermId(at.0))
}

#[test]
fn closures_return_their_own_captures_and_nothing_else() -> Res<()> {
    let mut random = Random(0x5851_f42d_4c95_7f2d);
    let levels = LevelArena::new();
    let (mut far, mut absent) = (0_usize, 0_usize);
    for _ in 0..400_u32 {
        let mut heap = Heap::new(NODES, true, true);
        let sort = heap.make(Cell::Sort(levels.zero()))?;
        let mut scope = heap.scope(0)?;
        let mut bound = Vec::new();
        for level in 0..170 {
            let value = heap.local(level, sort)?;
            scope = heap.deepen(&scope, value)?;
            bound.push(value);
        }
        bound.reverse();
        let mut closures = Vec::new();
        for _ in 0..6_u32 {
            let most = pick(&mut random, &[4, 31, 32, 34, 60, 128, 150])?;
            let size = random.below(6).saturating_add(1);
            let used: Vec<u32> = (0..size).map(|_| random.below(most)).collect();
            let term = reading(&mut heap, &levels, &used).ok_or(Fail::Nodes)?;
            closures.push((used, term, heap.close(Shape::Lam, term, &scope)?));
        }
        for (used, term, at) in closures {
            let env = environment(&heap, at)?;
            let opened = heap.opened(term, env);
            let range = used.iter().max().map_or(0, |&most| most.saturating_add(1));
            for idx in 0..range.saturating_add(12) {
                let found = heap.peek(&opened, idx);
                let own = bound.get(place(idx));
                if used.contains(&idx) {
                    assert_eq!(Some(&found), own, "{idx} of {used:?}");
                    if idx >= 31 {
                        count(&mut far);
                    }
                } else if idx >= range {
                    assert_eq!(found, Val::NONE, "{idx} of {used:?}");
                    count(&mut absent);
                } else {
                    assert!(
                        found == Val::NONE || Some(&found) == own,
                        "{idx} of {used:?}"
                    );
                }
            }
        }
    }
    assert!(far > 500 && absent > 500, "{far} {absent}");
    Ok(())
}

#[test]
fn reopened_closures_never_regain_a_dropped_variable() -> Res<()> {
    let mut random = Random(0xd6e8_feb8_6659_fd93);
    let levels = LevelArena::new();
    let (mut kept, mut refused) = (0_usize, 0_usize);
    for _ in 0..2_000_u32 {
        let mut heap = Heap::new(NODES, true, true);
        let sort = heap.make(Cell::Sort(levels.zero()))?;
        let mut scope = heap.scope(0)?;
        let mut bound = Vec::new();
        for level in 0..170 {
            let value = heap.local(level, sort)?;
            scope = heap.deepen(&scope, value)?;
            bound.push(value);
        }
        bound.reverse();
        let near = pick(&mut random, &[26_u32, 31, 60, 126, 130, 150])?;
        let first = near.saturating_add(random.below(8));
        let term = reading(&mut heap, &levels, &[first]).ok_or(Fail::Nodes)?;
        let closed = heap.close(Shape::Lam, term, &scope)?;
        let env = environment(&heap, closed)?;
        let mut reopened = heap.opened(term, env);
        let extra = random.below(3);
        for _ in 0..extra {
            reopened = heap.bind(&reopened, sort)?;
        }
        let second = near.saturating_add(random.below(12));
        let term =
            reading(&mut heap, &levels, &[second.saturating_add(extra)]).ok_or(Fail::Nodes)?;
        let again = heap.close(Shape::Lam, term, &reopened);
        let found = again.map_or(Val::NONE, |again| match heap.cell(again) {
            Cell::Lam { term, env } => {
                heap.peek(&heap.opened(term, env), second.saturating_add(extra))
            }
            _ => Val::NONE,
        });
        if first == second {
            assert_eq!(Some(&found), bound.get(place(second)), "{first} {extra}");
            count(&mut kept);
        } else {
            assert!(
                found == Val::NONE || (second < first && Some(&found) == bound.get(place(second))),
                "{first} then {second} under {extra}: {found:?}"
            );
            if second > first {
                count(&mut refused);
            }
        }
    }
    assert!(kept > 100 && refused > 500, "{kept} {refused}");
    Ok(())
}

#[test]
fn covers_agrees_with_closing_the_term_again() -> Res<()> {
    let mut random = Random(0xa076_1d64_78bd_642f);
    let levels = LevelArena::new();
    let (mut same, mut other) = (0_usize, 0_usize);
    for _ in 0..200_u32 {
        let mut heap = Heap::new(NODES, true, true);
        let sort = heap.make(Cell::Sort(levels.zero()))?;
        let mut scopes = Vec::new();
        for shifted in [false, true] {
            let mut scope = heap.scope(0)?;
            for level in 0..70_u32 {
                let shift = u32::from(shifted && level.is_multiple_of(3));
                let value = heap.local(level.saturating_add(shift), sort)?;
                scope = heap.deepen(&scope, value)?;
            }
            scopes.push(scope);
        }
        let mut terms = Vec::new();
        for _ in 0..6_u32 {
            let most = pick(&mut random, &[3, 31, 40, 70])?;
            let used: Vec<u32> = (0..=random.below(4)).map(|_| random.below(most)).collect();
            terms.push(reading(&mut heap, &levels, &used).ok_or(Fail::Nodes)?);
        }
        heap.terms.note_copies()?;
        for &left in &terms {
            for &right in &terms {
                for _ in 0..3_u32 {
                    let scope = pick(&mut random, &scopes)?;
                    let frame = pick(&mut random, &scopes)?;
                    let closed = heap.close(Shape::Pi, right, &frame)?;
                    let own = heap.close(Shape::Pi, left, &scope)?;
                    let covered = heap.covers(left, &scope, closed);
                    assert_eq!(covered, own == closed);
                    count(if covered { &mut same } else { &mut other });
                }
            }
        }
    }
    assert!(same > 1_000 && other > 1_000, "{same} {other}");
    Ok(())
}

#[test]
fn locals_have_the_same_level_however_they_are_made() -> Res<()> {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let levels = LevelArena::new();
    for _ in 0..200_u32 {
        let mut heap = Heap::new(NODES, true, true);
        let mut types = Vec::from([heap.make(Cell::Sort(levels.zero()))?]);
        for _ in 0..40_u32 {
            let ty = pick(&mut random, &types)?;
            let level = heap.level(ty).saturating_add(random.below(4));
            let cell = Cell::Local { level, ty };
            let (first, second) = if random.below(2) == 0 {
                (heap.make(cell)?, heap.local(level, ty)?)
            } else {
                (heap.local(level, ty)?, heap.make(cell)?)
            };
            assert_eq!(first, second);
            assert_eq!(heap.level(first), level.saturating_add(1));
            types.push(first);
        }
    }
    Ok(())
}

#[test]
fn exports_and_aliases_never_pass_the_capacity() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let levels = LevelArena::new();
    let mut full = 0_usize;
    for _ in 0..400_u32 {
        let capacity = random.below(24).saturating_add(1);
        let mut terms = Terms::source(capacity, NODES);
        for _ in 0..40_u32 {
            let before = terms.exported_len();
            let made = if before != 0 && random.below(2) == 0 {
                let id = random.below(u32::try_from(before).unwrap_or(u32::MAX));
                terms.alias(id).is_some()
            } else {
                let idx = random.below(9);
                terms.push_export(&levels, ExportNode::BVar(idx)).is_some()
            };
            let room = before < usize::try_from(capacity).unwrap_or(0);
            assert_eq!(made, room, "{before} of {capacity}");
            assert_eq!(
                terms.exported_len(),
                before.saturating_add(usize::from(made))
            );
            if !room {
                count(&mut full);
            }
        }
        assert!(
            terms
                .exported(0)
                .is_some_and(|at| matches!(terms.node(at), Node::BVar(_)))
        );
    }
    assert!(full > 1_000, "{full}");
}

#[test]
fn deepening_after_binding_keeps_every_variable_and_level() -> Res<()> {
    let mut random = Random(0xe703_7ed1_a0b4_28db);
    let levels = LevelArena::new();
    let mut mixed = 0_usize;
    for _ in 0..400_u32 {
        let mut heap = Heap::new(NODES, true, true);
        let sort = heap.make(Cell::Sort(levels.zero()))?;
        let mut scope = heap.scope(0)?;
        let mut bound = Vec::new();
        let size = pick(&mut random, &[3_u32, 40, 140])?;
        for level in 0..size {
            let value = heap.local(level, sort)?;
            scope = if random.below(4) == 0 {
                count(&mut mixed);
                heap.bind(&scope, value)?
            } else {
                heap.deepen(&scope, value)?
            };
            bound.push(value);
        }
        bound.reverse();
        let idx = random.below(size);
        let term = reading(&mut heap, &levels, &[idx]).ok_or(Fail::Nodes)?;
        let closed = heap.close(Shape::Lam, term, &scope)?;
        let opened = heap.opened(term, environment(&heap, closed)?);
        assert_eq!(Some(&heap.peek(&opened, idx)), bound.get(place(idx)));
        let own = bound.get(place(idx)).map_or(0, |&value| heap.level(value));
        assert!(
            (own..=size).contains(&heap.level(closed)),
            "{idx} of {size}"
        );
    }
    assert!(mixed > 1_000, "{mixed}");
    Ok(())
}

#[test]
fn handles_without_a_term_are_never_closed() -> Res<()> {
    let mut random = Random(0x8ebc_6af0_9c88_c6e3);
    let levels = LevelArena::new();
    for _ in 0..400_u32 {
        let mut heap = Heap::new(NODES, true, true);
        let kept = random.below(5);
        for idx in 0..kept {
            reading(&mut heap, &levels, &[idx]).ok_or(Fail::Nodes)?;
        }
        let sort = heap.make(Cell::Sort(levels.zero()))?;
        let mut scope = heap.scope(0)?;
        for _ in 0..8_u32 {
            scope = heap.deepen(&scope, sort)?;
        }
        let at = TermId(random.below(12) | pick(&mut random, &[0, 1 << 31])?);
        let exists = at.is_base() && at.0 < kept;
        for shape in [Shape::Lam, Shape::Pi, Shape::Thunk] {
            assert_eq!(heap.close(shape, at, &scope).is_ok(), exists, "{at:?}");
        }
    }
    Ok(())
}

struct Planned {
    steps: Vec<(Option<bool>, u32, u32)>,
    next: usize,
}

impl Records for Planned {
    fn application(&mut self, _: usize) -> Option<(u32, u32)> {
        let &(None, first, second) = self.steps.get(self.next)? else {
            return None;
        };
        self.next = self.next.saturating_add(1);
        Some((first, second))
    }

    fn binding(&mut self, _: usize) -> Option<Binding> {
        let &(Some(is_forall), ty, body) = self.steps.get(self.next)? else {
            return None;
        };
        self.next = self.next.saturating_add(1);
        Some(Binding {
            is_forall,
            ty,
            body,
        })
    }
}

fn planned(steps: &[(Option<bool>, u32, u32)], split: usize, follow: bool) -> Option<Terms> {
    let levels = LevelArena::new();
    let mut terms = Terms::source(NODES, NODES);
    terms.follow_copies(follow);
    for idx in 0..34 {
        terms.push_export(&levels, ExportNode::BVar(idx))?;
    }
    for part in steps.chunks(split) {
        let mut records = Planned {
            steps: part.to_vec(),
            next: 0,
        };
        assert_eq!(terms.append_run(usize::MAX, &mut records), Some(part.len()));
        terms.push_export(&levels, ExportNode::BVar(1))?;
        if follow {
            terms.note_copies().ok()?;
        }
    }
    terms.note_copies().ok()?;
    Some(terms)
}

#[test]
fn copies_found_while_reading_are_the_ones_found_afterwards() -> Res<()> {
    let mut random = Random(0x589f_eb2c_ee7c_ed4f);
    let mut copied = 0_usize;
    for _ in 0..300_u32 {
        let mut steps = Vec::new();
        for at in 0..400_u32 {
            let split = u32::from(at >= 200);
            let known = at.saturating_add(34).saturating_add(split);
            let near = pick(&mut random, &[6, 34, known])?;
            let kind = pick(&mut random, &[None, None, None, Some(true), Some(false)])?;
            steps.push((kind, random.below(near), random.below(near)));
        }
        let during = planned(&steps, 200, true).ok_or(Fail::Nodes)?;
        let after = planned(&steps, 200, false).ok_or(Fail::Nodes)?;
        assert_eq!(during.base_len(), after.base_len());
        for at in 0..436_u32 {
            let at = TermId(at);
            assert_eq!(during.first_copy(at), after.first_copy(at), "{at:?}");
            assert_eq!(during.get(at).shared(), after.get(at).shared(), "{at:?}");
            assert_eq!(during.node(at), after.node(at), "{at:?}");
            if during.first_copy(at) != at {
                count(&mut copied);
            }
        }
    }
    assert!(copied > 10_000, "{copied}");
    Ok(())
}

#[test]
fn scopes_from_before_a_clear_or_without_a_root_change_nothing() -> Res<()> {
    let mut random = Random(0x1d8e_4e27_c47d_124f);
    let levels = LevelArena::new();
    let mut stale = 0_usize;
    for _ in 0..400_u32 {
        let mut heap = Heap::new(NODES, true, true);
        for root in 1..=random.below(6) {
            assert!(heap.scope(root).is_err(), "{root}");
        }
        assert!(heap.scope(u32::MAX).is_err());
        let mut scopes = Vec::new();
        let mut sort = heap.make(Cell::Sort(levels.zero()))?;
        for _ in 0..30_u32 {
            if random.below(6) == 0 {
                heap.clear();
                sort = heap.make(Cell::Sort(levels.zero()))?;
                for (live, _) in &mut scopes {
                    *live = false;
                }
            }
            scopes.push((true, heap.scope(0)?));
            let (live, scope) = pick(&mut random, &scopes)?;
            let before = (heap.vars_len(), heap.size());
            let made = match random.below(4) {
                0 => heap.bind(&scope, sort),
                1 => heap.deepen(&scope, sort),
                2 => {
                    let mut scope = scope;
                    heap.extend(&mut scope, sort).map(|()| scope)
                }
                _ => {
                    let term = TermId(0);
                    heap.close(Shape::Lam, term, &scope).map(|_| scope)
                }
            };
            if live {
                if let Ok(scope) = made {
                    scopes.push((true, scope));
                }
            } else {
                count(&mut stale);
                assert!(made.is_err());
                assert_eq!((heap.vars_len(), heap.size()), before);
            }
        }
    }
    assert!(stale > 1_000, "{stale}");
    Ok(())
}
