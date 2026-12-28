use alloc::vec::Vec;

use super::super::{INVALID, Meta, SCRATCH, SEEN, SHARED, ScratchBase, Spare, Terms, View};
use super::{
    Aside, Base, FAR, FIRST, FLAGS, Facts, LATE, LET, LOCAL, LOCAL_AT, Measured, Node, PROJ,
    PackedTerm, SECOND, SIZE_BITS, SIZE_MAX, Sets, Term, TermId, WIDE, index, node, pack,
};
use crate::expr::ExportNode;
use crate::level::{LevelArena, LevelId, NameId};
use crate::nbe::source::{Binding, Records, Source};

type Made = Result<(), &'static str>;

struct Random(u64);

impl Random {
    fn next(&mut self, bound: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        let found = self.0.checked_rem(u64::from(bound)).unwrap_or(0);
        u32::try_from(found).unwrap_or(0)
    }
}

fn facts(term: &Term) -> (Node, u32, u32) {
    (term.node, term.mask, term.shape)
}

fn measured(node: Node, mask: u32, shape: u32, range: u32) -> Measured {
    Measured {
        term: Term { node, mask, shape },
        range,
        level: 0,
    }
}

fn unlink(row: (PackedTerm, Option<Aside>)) -> Option<Node> {
    let (mut word, aside) = row;
    word.right |= FLAGS | LOCAL;
    word.mask = u32::MAX;
    let marks = word.facts();
    assert!(marks.shared() && marks.rooted() && marks.uses_far());
    assert_eq!((word.local(), marks.mask), (LATE, u32::MAX));
    let base = Base {
        asides: aside.into_iter().collect(),
        ..Base::default()
    };
    base.node_of(word)
}

#[test]
fn links_round_trip_at_every_distance_and_id_boundary() {
    const PACKED: u32 = 1 << 27;
    let distances = [1, 2, 255, 256, 257, 258, 65_535, 65_536, 65_537];
    let absolute = [
        0,
        1,
        PACKED - 1,
        PACKED,
        PACKED + 1,
        FIRST - 1,
        FIRST,
        FIRST + 1,
        SCRATCH - 3,
    ];
    let owners = [1, 2, 256, 257, 258, 65_536, 65_537, SCRATCH - 2]
        .into_iter()
        .chain(
            [PACKED, FIRST + 1]
                .into_iter()
                .flat_map(|end| [end - 1, end, end + 1, end + 255, end + 256, end + 257]),
        );
    let (mut inline, mut wide) = (0, 0);
    for at in owners {
        let children: Vec<u32> = distances
            .iter()
            .filter_map(|&gap| at.checked_sub(gap))
            .chain(absolute.into_iter().filter(|&id| id < at))
            .collect();
        for &left in &children {
            for &right in &children {
                let (one, two) = (TermId(left), TermId(right));
                for node in [Node::App(one, two), Node::Lam(one, two), Node::Pi(one, two)] {
                    let row = pack(at, node);
                    assert_eq!(row.and_then(unlink), Some(node), "{at}");
                    let fits = left <= FIRST && right < PACKED;
                    let beside = row.is_some_and(|(_, aside)| aside.is_some());
                    assert_eq!(beside, !fits, "{at} {left} {right}");
                    (inline, wide) = (inline + u32::from(fits), wide + u32::from(!fits));
                }
            }
        }
        for bad in [at, at + 1, SCRATCH, u32::MAX] {
            for good in [0, at - 1] {
                for node in [
                    Node::App(TermId(bad), TermId(good)),
                    Node::Lam(TermId(good), TermId(bad)),
                    Node::Pi(TermId(good), TermId(bad)),
                    Node::Let(TermId(bad), TermId(good), TermId(good)),
                    Node::Let(TermId(good), TermId(bad), TermId(good)),
                    Node::Let(TermId(good), TermId(good), TermId(bad)),
                    Node::Proj {
                        name: NameId(0),
                        idx: 0,
                        value: TermId(bad),
                    },
                ] {
                    assert_eq!(pack(at, node), None);
                }
            }
        }
    }
    assert!(inline > 1_000 && wide > 1_000, "{inline} {wide}");
}

#[test]
fn leaves_round_trip_at_every_payload_boundary() {
    let edges = [
        0,
        1,
        SECOND - 1,
        SECOND,
        SECOND + 1,
        FIRST - 1,
        FIRST,
        FIRST + 1,
        SCRATCH - 1,
        SCRATCH,
        SCRATCH | FIRST,
        u32::MAX,
    ];
    for first in edges {
        for node in [
            Node::BVar(first),
            Node::Sort(LevelId(first)),
            Node::Nat(first),
            Node::Str(first),
            Node::Bytes(first),
        ] {
            let row = pack(0, node);
            let beside = row.is_some_and(|(_, aside)| aside.is_some());
            assert_eq!(beside, first > FIRST);
            assert_eq!(row.and_then(unlink), Some(node));
        }
        for second in edges {
            for node in [
                Node::FVar {
                    id: first,
                    level: second,
                },
                Node::Const {
                    name: NameId(first),
                    levels: second,
                },
            ] {
                let row = pack(0, node);
                let beside = row.is_some_and(|(_, aside)| aside.is_some());
                assert_eq!(beside, first > FIRST || second > SECOND);
                assert_eq!(row.and_then(unlink), Some(node));
            }
        }
    }
}

fn random_node(random: &mut Random, at: u32) -> Node {
    let any = |random: &mut Random| match random.next(6) {
        0 => u32::MAX,
        1 => SCRATCH,
        2 => 0,
        _ => random.next(u32::MAX),
    };
    let gaps = [1, 2, 255, 256, 257, 300];
    let child = |random: &mut Random| {
        let gap = gaps.get(index(random.next(6))).copied().unwrap_or(1);
        let near = at.checked_sub(gap);
        TermId(match near {
            Some(near) if random.next(3) != 0 => near,
            _ => random.next(at),
        })
    };
    let leaves = 7;
    let kind = random.next(if at == 0 { leaves } else { 24 });
    match kind {
        0 => Node::BVar(any(random)),
        1 => Node::FVar {
            id: any(random),
            level: any(random),
        },
        2 => Node::Sort(LevelId(any(random))),
        3 => Node::Const {
            name: NameId(any(random)),
            levels: any(random),
        },
        4 => Node::Nat(any(random)),
        5 => Node::Str(any(random)),
        6 => Node::Bytes(any(random)),
        7 | 8 => Node::Let(child(random), child(random), child(random)),
        9 | 10 => Node::Proj {
            name: NameId(any(random)),
            idx: any(random),
            value: child(random),
        },
        11..=14 => Node::Lam(child(random), child(random)),
        15..=18 => Node::Pi(child(random), child(random)),
        _ => Node::App(child(random), child(random)),
    }
}

fn agree(base: &Base, model: &ScratchBase, at: u32) {
    let (found, wanted) = (base.measured(at), model.measured(at));
    assert_eq!(
        found.map(|made| (facts(&made.term), made.range)),
        wanted.map(|made| (facts(&made.term), made.range)),
        "{at}"
    );
    assert_eq!(base.node(at), wanted.map(|made| made.term.node));
}

#[test]
fn packed_rows_match_plain_rows_for_every_variant_and_flag_change() -> Made {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut base = Base::default();
    let mut model = ScratchBase::default();
    let mut variants = [0_u32; 12];
    for at in 0..70_000_u32 {
        let node = random_node(&mut random, at);
        let variant = match node {
            Node::BVar(_) => 0,
            Node::FVar { .. } => 1,
            Node::Sort(_) => 2,
            Node::Const { .. } => 3,
            Node::App(..) => 4,
            Node::Lam(..) => 5,
            Node::Pi(..) => 6,
            Node::Let(..) => 7,
            Node::Nat(_) => 8,
            Node::Str(_) => 9,
            Node::Bytes(_) => 10,
            Node::Proj { .. } => 11,
        };
        if let Some(count) = variants.get_mut(variant) {
            *count += 1;
        }
        let bits = random.next(u32::MAX) >> random.next(32);
        let mask = if random.next(4) == 0 {
            bits | FAR
        } else {
            bits
        };
        let few = random.next(4) * (at >> 6 & 3);
        let params = if at & 1024 == 0 {
            few
        } else {
            random.next((1 << 22) - 1) >> random.next(22)
        };
        let flags = [0, 0, SEEN, SEEN | SHARED, SHARED];
        let flags = flags.get(index(random.next(5))).copied().unwrap_or(0);
        let shape = flags | params << SIZE_BITS | random.next(SIZE_MAX + 1);
        let range = if mask & FAR == 0 {
            mask.bit_width()
        } else {
            32 + random.next(1 << 20)
        };
        let made = measured(node, mask, shape, range);
        base.push(&made).ok_or("push")?;
        model.push(&made).ok_or("model push")?;
        for _ in 0..random.next(3) {
            let id = random.next(at + 1);
            base.refer(id).ok_or("refer")?;
            let row = model.terms.get_mut(index(id)).ok_or("row")?;
            row.shape |= SEEN | (row.shape & SEEN) << 1;
            agree(&base, &model, id);
        }
        agree(&base, &model, at);
    }
    assert!(variants.iter().all(|&count| count > 1_000), "{variants:?}");
    for at in 0..70_002 {
        agree(&base, &model, at);
    }
    for range in [
        0..0,
        0..1,
        5..700,
        65_530..65_545,
        0..70_000,
        69_999..70_000,
    ] {
        let start = u32::try_from(range.start).map_err(|_| "start")?;
        let wanted: Vec<_> = (start..)
            .zip(model.terms.get(range.clone()).unwrap_or_default())
            .map(|(at, term)| (at, (term.node, term.mask)))
            .collect();
        let found: Vec<_> = base
            .rows(range)
            .filter_map(|(at, (parts, mask))| Some((at, (node(parts)?, mask))))
            .collect();
        assert_eq!(found, wanted);
    }
    assert_eq!(base.rows(0..70_001).count(), 0);
    assert!(base.refer(70_000).is_none());
    assert_eq!((base.len(), model.len()), (70_000, 70_000));
    assert!(base.sets.late.len() > 1_000 && base.sets.rows.len() > 1_000);
    Ok(())
}

#[test]
fn parameter_sets_are_scoped_to_blocks_and_spill_past_the_palette() -> Made {
    for distinct in [1, 2, LATE - 1, LATE, LATE + 1, 32, 33] {
        let mut sets = Sets::default();
        let mut locals = Vec::new();
        let params = |at: u32| at % 32 % distinct * 7 + at % 3;
        for at in 0..65_600 {
            sets.reserve(1).ok_or("reserve")?;
            sets.open(at).ok_or("open")?;
            let local = sets.enter(at, params(at)).ok_or("enter")?;
            assert!(local <= LATE);
            assert_eq!(local == 0, params(at) == 0);
            locals.push(local);
        }
        assert_eq!(sets.starts.len(), 65_600 >> 5);
        for (at, &local) in (0..).zip(&locals) {
            assert_eq!(sets.get(at, local), Some(params(at)), "{distinct} {at}");
        }
        let late = locals.iter().filter(|&&local| local == LATE).count();
        assert_eq!(sets.late.len(), late);
        assert_eq!(sets.get(65_600, 1), None);
        assert_eq!(sets.get(65_600, LATE), None);
        assert_eq!(sets.get(65_600, 0), Some(0));
    }
    Ok(())
}

#[test]
fn rows_keep_their_facts_across_block_and_position_edges() -> Made {
    let mut base = Base::default();
    let last = 65_538_u32;
    let row = |at: u32| {
        let shape = at << SIZE_BITS | at & SIZE_MAX;
        measured(Node::BVar(at), at & 7, shape, 3)
    };
    for at in 0..=last {
        base.push(&row(at)).ok_or("push")?;
    }
    let edges = [0, 1, 5, 6, 7, 31, 32, 33, 63, 64, 65_534, 65_535];
    for at in edges.into_iter().chain([65_536, 65_537, last]) {
        let term = base.get(at).ok_or("row")?;
        assert_eq!(facts(&term), facts(&row(at).term));
        let word = *base.words.get(index(at)).ok_or("word")?;
        let marks = |facts: Facts| {
            let uses = (facts.uses_bound(), facts.uses_far(), facts.closed());
            (facts.mask, facts.rooted(), facts.shared(), uses)
        };
        assert_eq!(marks(word.facts()), marks(Facts::from(&term)));
        assert_eq!(word.facts().rooted(), term.params() != 0);
    }
    let shared = base.words.iter().filter(|word| word.local() == LATE);
    assert_eq!(shared.count(), base.sets.late.len());
    assert_ne!(base.sets.late, []);
    Ok(())
}

#[test]
fn references_mark_seen_then_shared_even_within_one_application() -> Made {
    let mut meta = Meta::new(1 << 10, 1 << 10);
    let mut base = Base::default();
    for idx in 0..3 {
        let made = measured(Node::BVar(idx), 1 << idx, 1, idx + 1);
        base.push(&made).ok_or("push")?;
    }
    let flags = |base: &Base, at| base.get(at).map(|term| term.shape & (SEEN | SHARED));
    assert_eq!(flags(&base, 0), Some(0));
    base.apply(&mut meta, 0, 1).ok_or("apply")?;
    assert_eq!((flags(&base, 0), flags(&base, 1)), (Some(SEEN), Some(SEEN)));
    base.apply(&mut meta, 0, 2).ok_or("apply")?;
    let shared = Some(SEEN | SHARED);
    assert_eq!((flags(&base, 0), flags(&base, 2)), (shared, Some(SEEN)));
    base.apply(&mut meta, 3, 3).ok_or("apply")?;
    assert_eq!((flags(&base, 3), flags(&base, 5)), (shared, Some(0)));
    base.refer(3).ok_or("refer")?;
    assert_eq!(flags(&base, 3), shared);
    let forced = measured(Node::BVar(9), 1 << 9, SHARED | 1, 10);
    base.push(&forced).ok_or("push")?;
    base.refer(6).ok_or("refer")?;
    assert_eq!(flags(&base, 6), shared);
    assert_eq!(
        base.get(5).map(|term| facts(&term)),
        Some((Node::App(TermId(3), TermId(3)), 0b11, 7))
    );
    assert_eq!(base.asides.len(), 0);
    Ok(())
}

#[test]
fn malformed_words_fail_closed() -> Made {
    let mut base = Base::default();
    let made = measured(Node::Nat(3), 0, 1, 0);
    base.push(&made).ok_or("push")?;
    let sound = *base.words.first().ok_or("word")?;
    let source = Source::new(8);
    let invalid = facts(&INVALID);
    let closed = |view: View| {
        assert_eq!(facts(&view), invalid);
        assert!(view.uses_far() && !view.closed());
    };
    let unassigned = [LET, PROJ, 12, 13, 14].map(|kind| PackedTerm::new(kind, 0, 0));
    let missing = (0..16).map(|kind| PackedTerm::new(WIDE, kind, 0));
    for word in unassigned.into_iter().chain(missing) {
        assert_eq!(base.node_of(word), None);
        base.words = Vec::from([word]);
        assert!(base.get(0).is_none() && base.measured(0).is_none());
        assert_eq!((base.node(0), base.rows(0..1).count()), (None, 0));
        assert!(base.row(0).is_none());
        let mut terms = Terms::new(&source, 8, true, Spare::default());
        assert_eq!(facts(&terms.get(TermId(0))), invalid);
        assert!(terms.facts(TermId(0)).uses_far());
        assert_eq!(terms.range(TermId(0), terms.get(TermId(0))), u32::MAX);
        terms.base = &base.words;
        closed(terms.get(TermId(0)));
        assert!(terms.known(TermId(0)).is_none());
        assert!(terms.known_facts(TermId(0)).is_none());
        assert_eq!(terms.range(TermId(0), terms.get(TermId(0))), u32::MAX);
        assert_eq!(terms.node(TermId(0)), INVALID.node);
        assert!(!terms.params_declared(TermId(0), &[]));
    }
    base.asides.push([0; 3]);
    for kind in 12..16 {
        assert_eq!(base.node_of(PackedTerm::new(WIDE, kind, 0)), None);
        assert_eq!(base.node_of(PackedTerm::new(WIDE, kind, 1)), None);
    }
    for local in 1..=LATE {
        let right = sound.right | local << LOCAL_AT;
        base.words = Vec::from([PackedTerm { right, ..sound }]);
        assert!(base.get(0).is_none() && base.measured(0).is_none());
        let mut terms = Terms::new(&source, 8, true, Spare::default());
        terms.base = &base.words;
        let lost = terms.get(TermId(0));
        assert!(terms.facts(TermId(0)).rooted() && lost.params() != 0);
        assert!(!terms.meta.params_declared(&lost, &[]));
        assert!(!terms.params_declared(TermId(0), &[]));
    }
    base.words = Vec::from([sound]);
    base.sizes.clear();
    assert!(base.get(0).is_none() && base.measured(0).is_none());
    Ok(())
}

#[test]
fn failed_reservations_and_operands_publish_nothing() -> Made {
    let mut meta = Meta::new(1 << 10, 1 << 10);
    let mut base = Base::default();
    assert!(base.reserve(usize::MAX).is_none());
    let made = measured(Node::BVar(40), FAR, 1, 41);
    base.push(&made).ok_or("push")?;
    let shape = |base: &Base| {
        (
            (base.words.clone(), base.sizes.clone(), base.asides.clone()),
            (base.sets.rows.clone(), base.sets.late.clone()),
            (base.ranges.far.clone(), base.ranges.marks.clone()),
        )
    };
    let before = shape(&base);
    assert!(base.reserve(usize::MAX).is_none());
    assert_eq!(shape(&base), before);
    assert!(base.apply(&mut meta, 1, 0).is_none());
    assert!(base.bind(&mut meta, true, SCRATCH, 0).is_none());
    let own = measured(Node::App(TermId(0), TermId(1)), 0, 1, 0);
    assert!(base.push(&own).is_none());
    assert_eq!(shape(&base), before);
    base.push(&made).ok_or("push")?;
    assert_eq!((base.len(), base.sets.starts.len()), (2, 1));
    Ok(())
}

struct Script(Option<(u32, u32, u32)>);

impl Records for Script {
    fn application(&mut self, _: usize) -> Option<(u32, u32)> {
        let (_, f, x) = self.0.take_if(|(kind, ..)| *kind == 0)?;
        Some((f, x))
    }

    fn binding(&mut self, _: usize) -> Option<Binding> {
        let (kind, ty, body) = self.0.take()?;
        Some(Binding {
            is_forall: kind == 1,
            ty,
            body,
        })
    }
}

#[test]
fn runs_and_single_records_build_the_same_rows() -> Made {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    for round in 0..24 {
        let mut levels = LevelArena::new();
        let params: Vec<LevelId> = (0..6)
            .filter_map(|name| levels.param(NameId(name)))
            .collect();
        let (mut runs, mut single) = (Source::new(4_000), Source::new(4_000));
        for at in 0..1_500_u32 {
            let kind = if at < 8 { 9 } else { random.next(12) };
            if kind < 9 {
                let near = |random: &mut Random| at - 1 - random.next(at.min(6));
                let far = |random: &mut Random| random.next(at);
                let (left, right) = match random.next(4) {
                    0 => (far(&mut random), far(&mut random)),
                    1 => (near(&mut random), far(&mut random)),
                    2 => (far(&mut random), near(&mut random)),
                    _ => (at - 1, at - 1),
                };
                let kind = kind % 3;
                let mut script = Script(Some((kind, left, right)));
                assert_eq!(runs.append_run(1, &mut script), Some(1));
                let ids = (
                    single.export_id(index(left)).ok_or("left")?,
                    single.export_id(index(right)).ok_or("right")?,
                );
                let made = match kind {
                    0 => single.push_app(ids.0, ids.1),
                    1 => single.push_forall(ids.0, ids.1),
                    _ => single.push_lam(ids.0, ids.1),
                };
                made.ok_or("single")?;
            } else {
                let level = params.get(index(random.next(6))).copied().ok_or("level")?;
                let idx = random.next(if round % 2 == 0 { 20 } else { 60 });
                let node = if kind == 11 {
                    ExportNode::Sort(level)
                } else {
                    ExportNode::BVar(idx)
                };
                for source in [&mut runs, &mut single] {
                    source.push_export(&levels, node).ok_or("leaf")?;
                }
            }
        }
        for at in 0..1_500 {
            let read = |source: &Source| {
                let made = source.base().measured(at)?;
                Some((facts(&made.term), made.range))
            };
            assert!(read(&runs).is_some());
            assert_eq!(read(&runs), read(&single), "{round} {at}");
        }
    }
    Ok(())
}
