use alloc::vec::Vec;

use super::super::{INVALID, Meta, SCRATCH, SEEN, SHARED, ScratchBase, Spare, Terms, View};
use super::{
    APP, Base, ESCAPE, FAR, ID_END, INFO_AT, Info, InfoBuilder, LAM, LEFT, LOCAL, Layout, Measured,
    Node, PI, PROBES, PackedTerm, SIZE_BITS, SIZE_MAX, SLOTS, Term, TermId, escape, index, layout,
    link,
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
        u32::try_from(self.0 % u64::from(bound.max(1))).unwrap_or(0)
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

fn unlink(at: u32, laid: Layout) -> Option<(u32, u32, u32)> {
    match laid {
        Layout::Inline(body) => {
            let word = PackedTerm::seal(body, SIZE_MAX, LOCAL, SEEN | SHARED);
            assert_eq!((word.size(), word.info()), (SIZE_MAX, LOCAL));
            assert_eq!(word.flags(), SEEN | SHARED);
            match word.linked(at)? {
                Node::App(f, x) => Some((APP, f.0, x.0)),
                Node::Lam(ty, body) => Some((LAM, ty.0, body.0)),
                Node::Pi(ty, body) => Some((PI, ty.0, body.0)),
                _ => None,
            }
        }
        Layout::Pair(kind, [left, right]) => Some((kind, left, right)),
        Layout::Triple(..) => None,
    }
}

#[test]
fn links_round_trip_at_every_distance_and_id_boundary() {
    let distances = [1, 2, 255, 256, 257, 258, 65_535, 65_536, 65_537];
    let absolute = [0, 1, ID_END - 1, ID_END, ID_END + 1, SCRATCH - 3];
    let owners = [
        1,
        2,
        256,
        257,
        258,
        65_536,
        65_537,
        ID_END - 1,
        ID_END,
        ID_END + 1,
        ID_END + 255,
        ID_END + 256,
        ID_END + 257,
        SCRATCH - 2,
    ];
    let (mut inline, mut wide) = (0, 0);
    for at in owners {
        let children: Vec<u32> = distances
            .iter()
            .filter_map(|&gap| at.checked_sub(gap))
            .chain(absolute.into_iter().filter(|&id| id < at))
            .collect();
        for &left in &children {
            for &right in &children {
                for kind in [APP, LAM, PI] {
                    let laid = link(at, kind, left, right);
                    let near = |id: u32| at - id <= 256;
                    let fits = near(right) && left < ID_END || near(left) && right < ID_END;
                    let found = laid.and_then(|laid| unlink(at, laid));
                    assert_eq!(found, Some((kind, left, right)), "{at}");
                    let packed = matches!(laid, Some(Layout::Inline(_)));
                    assert_eq!(packed, fits, "{at} {left} {right}");
                    (inline, wide) = (inline + u32::from(fits), wide + u32::from(!fits));
                }
            }
        }
        for bad in [at, at + 1, SCRATCH, u32::MAX] {
            for good in [0, at - 1] {
                assert_eq!(link(at, APP, bad, good), None);
                assert_eq!(link(at, PI, good, bad), None);
                for node in [
                    Node::Let(TermId(bad), TermId(good), TermId(good)),
                    Node::Let(TermId(good), TermId(bad), TermId(good)),
                    Node::Let(TermId(good), TermId(good), TermId(bad)),
                    Node::Proj {
                        name: NameId(0),
                        idx: 0,
                        value: TermId(bad),
                    },
                ] {
                    assert_eq!(layout(at, node), None);
                }
            }
        }
    }
    assert!(inline > 1_000 && wide > 1_000, "{inline} {wide}");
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
    let (mut base, mut model) = (Base::default(), ScratchBase::default());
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
        let params = random.next((1 << 22) - 1) >> random.next(22);
        let flags = [0, 0, SEEN, SEEN | SHARED, SHARED];
        let flags = flags.get(index(random.next(5))).copied().unwrap_or(0);
        let shape = flags | params << SIZE_BITS | random.next(SIZE_MAX + 1);
        let range = if mask & FAR == 0 {
            u32::BITS - mask.leading_zeros()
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
            .map(|(at, term)| (at, facts(term)))
            .collect();
        let found: Vec<_> = base
            .rows(range)
            .map(|(at, term)| (at, facts(&term)))
            .collect();
        assert_eq!(found, wanted);
    }
    assert_eq!(base.rows(0..70_001).count(), 0);
    assert!(base.refer(70_000).is_none());
    assert_eq!((base.len(), model.len()), (70_000, 70_000));
    Ok(())
}

#[test]
fn infos_are_scoped_to_blocks_at_their_edges() -> Made {
    let mut base = Base::default();
    let last = 65_538_u32;
    for at in 0..=last {
        let mask = at & 7;
        let made = measured(Node::BVar(at), mask, at << SIZE_BITS, 3);
        base.push(&made).ok_or("push")?;
    }
    assert_eq!(base.starts, [0, 65_536]);
    assert_eq!(base.infos.len(), 65_539);
    for at in [0, 1, 65_534, 65_535, 65_536, 65_537, last] {
        let term = base.get(at).ok_or("row")?;
        assert_eq!(facts(&term), (Node::BVar(at), at & 7, at << SIZE_BITS));
    }
    let word = |at: usize| base.words.get(at).map(|word| word.info());
    assert_eq!(word(65_535), Some(LOCAL));
    assert_eq!(word(65_536), Some(0));
    assert_eq!(word(65_537), Some(1));

    let mut same = Base::default();
    for at in 0..=last {
        let made = measured(Node::BVar(at), 1, 7 << SIZE_BITS | 1, 1);
        same.push(&made).ok_or("push")?;
    }
    assert_eq!((same.infos.len(), same.starts.len()), (2, 2));
    Ok(())
}

#[test]
fn a_saturated_probe_appends_exact_duplicates() -> Made {
    let home = |mask: u32| {
        let mixed = mask.wrapping_mul(0x9e37_79b1);
        index(mixed ^ mixed >> 16) & (SLOTS - 1)
    };
    let full: Vec<Info> = (0..FAR)
        .filter(|&mask| home(mask) == 77)
        .take(PROBES + 3)
        .map(|mask| Info { mask, params: 0 })
        .collect();
    assert_eq!(full.len(), PROBES + 3);
    let mut infos = Vec::from([Info { mask: 9, params: 9 }]);
    let mut build = InfoBuilder::default();
    build.reserve().ok_or("reserve")?;
    let mut enter = |infos: &mut Vec<Info>, start, block, info| {
        let at = build.intern(infos, start, block, info)?;
        (infos.get(index(start + at)) == Some(&info)).then_some(at)
    };
    for round in 0..3_u32 {
        for (at, &info) in (0..).zip(&full) {
            let found = enter(&mut infos, 1, 0, info).ok_or("intern")?;
            let kept = usize::try_from(at).is_ok_and(|at: usize| at < PROBES);
            let wanted = if kept || round == 0 {
                at
            } else {
                at + 3 * round
            };
            assert_eq!(found, wanted, "{round}");
        }
    }
    assert_eq!(infos.len(), 1 + PROBES + 9);
    let start = u32::try_from(infos.len()).map_err(|_| "start")?;
    for (at, &info) in (0..).zip(&full) {
        assert_eq!(enter(&mut infos, start, 1, info), Some(at));
    }
    let mut packed = Base::default();
    for (at, info) in (0..).zip(full.iter().cycle().take(64)) {
        let made = measured(Node::BVar(at), info.mask, 1, 0);
        packed.push(&made).ok_or("push")?;
        assert_eq!(packed.get(at).map(|term| term.mask), Some(info.mask));
    }
    assert!(packed.infos.len() > full.len());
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
    assert_eq!((base.pairs.len(), base.triples.len()), (0, 0));
    Ok(())
}

#[test]
fn malformed_words_fail_closed() -> Made {
    let mut base = Base::default();
    let made = measured(Node::Nat(3), 0, 1, 0);
    base.push(&made).ok_or("push")?;
    let sound = *base.words.first().ok_or("word")?;
    let bad = (12..16)
        .map(|subtag| PackedTerm::seal(escape(subtag, 0), 1, 0, 0))
        .chain([1, 3, 4, 5, 6, 7, 11].map(|subtag| PackedTerm::seal(escape(subtag, 0), 1, 0, 0)));
    let source = Source::new(8);
    let mut terms = Terms::new(&source, 8, true, Spare::default());
    let closed = |view: View| {
        assert_eq!(facts(&view), facts(&INVALID));
        assert!(view.uses_far() && !view.closed());
    };
    for word in bad {
        assert_eq!(word.0 >> 36 & 3, u64::from(ESCAPE));
        assert_eq!(base.node_of(0, word), None);
        base.words = Vec::from([word]);
        assert!(base.get(0).is_none() && base.measured(0).is_none());
        assert_eq!((base.node(0), base.rows(0..1).count()), (None, 0));
        terms.base = &[];
        closed(terms.get(TermId(0)));
    }
    for word in [sound, PackedTerm(LEFT)] {
        let lost = PackedTerm(word.0 | 1 << INFO_AT);
        base.words = Vec::from([lost]);
        assert!(base.get(0).is_none() && base.rows(0..1).next().is_none());
    }
    let words = [PackedTerm::seal(escape(12, 0), 1, 0, 0)];
    terms.base = &words;
    closed(terms.get(TermId(0)));
    assert!(terms.known(TermId(0)).is_none());
    assert_eq!(terms.node(TermId(0)), INVALID.node);
    assert_eq!(terms.range(TermId(0), terms.get(TermId(0))), u32::MAX);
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
            (base.words.clone(), base.pairs.clone(), base.triples.clone()),
            (base.infos.clone(), base.starts.clone()),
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
    assert_eq!((base.len(), base.starts.len()), (2, 1));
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
