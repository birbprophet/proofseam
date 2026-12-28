use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ops::Range;

use super::super::table::{Kept, Paged, hash2, index, pair, ranks, split};
use super::super::term::{Node, Term, TermId};
use super::{COPIED, Copies, DEPTH, FAR, LAMBDA, PI, PROJECTIONS, VARIABLE};
use crate::level::{LevelId, NameId};

const UNKNOWN: (u64, u64) = (u64::MAX, u64::MAX);

#[derive(Default)]
struct ReferenceCopies {
    enabled: bool,
    start: usize,
    near: Vec<u64>,
    outlines: Vec<(u64, u64)>,
    far: Paged,
    slots: Vec<u64>,
    known: BTreeMap<(u64, u64), u32>,
    kept: Kept,
}

impl ReferenceCopies {
    fn fit(&mut self, terms: usize) {
        self.enabled = false;
        self.start = 0;
        self.near.clear();
        self.outlines.clear();
        self.far.fit(terms);
    }

    fn close(&self, term: TermId) -> Option<u64> {
        let at = index(term.0).wrapping_sub(self.start);
        self.near.get(at).copied()
    }

    fn copied(&self, term: TermId) -> bool {
        self.close(term)
            .is_some_and(|entry| entry & u64::from(COPIED) != 0)
    }

    fn first(&mut self, terms: &[Term], term: TermId) -> TermId {
        if let Some(entry) = self.close(term) {
            let first = split(entry).1 & !COPIED;
            return if first == VARIABLE {
                term
            } else {
                TermId(first)
            };
        }
        TermId(self.distant(terms, term, DEPTH))
    }

    fn distant(&mut self, terms: &[Term], term: TermId, depth: u32) -> u32 {
        let known = self.far.get(index(term.0));
        if let Some(known) = known.and_then(|known| known.checked_sub(1)) {
            return known;
        }
        let Some(info) = terms.get(index(term.0)) else {
            return term.0;
        };
        if !self.enabled || depth == 0 || info.closed() || info.mask & FAR != 0 {
            return term.0;
        }
        let first = self.find(terms, term.0, info, depth.wrapping_sub(1));
        let first = first.unwrap_or(term.0);
        self.far.set(index(term.0), first.wrapping_add(1));
        first
    }

    fn child(&mut self, terms: &[Term], at: TermId, depth: u32) -> Option<(u32, u32)> {
        if let Some(entry) = self.close(at) {
            let (mask, first) = split(entry);
            return Some((first & !COPIED, mask));
        }
        let term = terms.get(index(at.0))?;
        let first = if matches!(term.node, Node::BVar(_)) {
            VARIABLE
        } else {
            self.distant(terms, at, depth)
        };
        Some((first, term.mask))
    }

    fn outline(&mut self, terms: &[Term], term: &Term, depth: u32) -> Option<(u64, u64)> {
        let (a, b, binds, tag) = match term.node {
            Node::App(f, x) => (f, x, 0, 0),
            Node::Lam(ty, body) => (ty, body, 1, LAMBDA),
            Node::Pi(ty, body) => (ty, body, 1, PI),
            Node::Proj { name, idx, value } if idx < PROJECTIONS => {
                let (first, _) = self.child(terms, value, depth)?;
                return Some((pair(first, name.0), LAMBDA | PI | u64::from(idx)));
            }
            _ => return None,
        };
        let (first, left) = self.child(terms, a, depth)?;
        let (second, right) = self.child(terms, b, depth)?;
        let marks = ranks(term.mask, left, right.wrapping_shr(binds));
        Some((pair(first, second), marks | tag))
    }

    fn note(&mut self, terms: &[Term], range: Range<usize>, kept: Kept) {
        self.enabled = true;
        self.kept = kept;
        self.known.clear();
        self.near.clear();
        self.outlines.clear();
        self.far.clear();
        self.slots.clear();
        self.start = range.start;
        let size = range.len().saturating_mul(2).next_power_of_two();
        self.slots.resize(size, 0);
        let own = terms.get(range).unwrap_or_default();
        self.near.reserve(own.len());
        self.outlines.reserve(own.len());
        let Ok(start) = u32::try_from(self.start) else {
            return;
        };
        for (id, term) in (start..).zip(own) {
            let entry = match term.node {
                Node::BVar(_) => VARIABLE,
                _ if term.closed() || term.mask & FAR != 0 => id,
                _ => match self.find(terms, id, term, DEPTH) {
                    None => id,
                    Some(first) => {
                        let at = index(first).wrapping_sub(self.start);
                        if let Some(entry) = self.near.get_mut(at) {
                            *entry |= u64::from(COPIED);
                        }
                        first | COPIED
                    }
                },
            };
            self.near.push(pair(term.mask, entry));
            self.outlines.resize(self.near.len(), UNKNOWN);
        }
    }

    fn outline_of(&mut self, terms: &[Term], id: u32) -> Option<(u64, u64)> {
        let at = index(id).wrapping_sub(self.start);
        match self.outlines.get(at) {
            Some(&outline) if outline != UNKNOWN => Some(outline),
            _ => self.outline(terms, terms.get(index(id))?, 0),
        }
    }

    fn find(&mut self, terms: &[Term], id: u32, term: &Term, depth: u32) -> Option<u32> {
        let outline = self.outline(terms, term, depth)?;
        if self.kept == Kept::Every {
            let first = *self.known.entry(outline).or_insert(id);
            return Some(first).filter(|&first| first != id);
        }
        let hash = hash2(outline.0, outline.1);
        let slot = index(hash) & self.slots.len().wrapping_sub(1);
        let (tag, known) = split(*self.slots.get(slot)?);
        if tag == hash
            && known != 0
            && known != id
            && self.outline_of(terms, known) == Some(outline)
        {
            return Some(known);
        }
        *self.slots.get_mut(slot)? = pair(hash, id);
        if index(id).wrapping_sub(self.start) == self.outlines.len() {
            self.outlines.push(outline);
        }
        None
    }
}

fn next_rand(state: &mut u64, bound: usize) -> u32 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    let modulus = u64::try_from(bound.max(1)).unwrap_or(1);
    u32::try_from(state.checked_rem(modulus).unwrap_or(0)).unwrap_or(0)
}

fn mask_of(terms: &[Term], id: u32, binds: u32) -> u32 {
    let mask = terms.get(index(id)).map_or(0, |term| term.mask);
    if binds == 0 {
        mask
    } else {
        mask.wrapping_shr(1) | (mask & FAR)
    }
}

fn build_random_terms(state: &mut u64) -> Vec<Term> {
    let mut terms = Vec::with_capacity(800);
    for _ in 0..800 {
        let cur = terms.len();
        let kind = if cur == 0 { 0 } else { next_rand(state, 10) };
        let (a, b) = (next_rand(state, cur.max(1)), next_rand(state, cur.max(1)));
        let term = match kind {
            0 | 1 => {
                let bv = match next_rand(state, 4) {
                    0 => next_rand(state, 4),
                    1 => next_rand(state, 12),
                    2 => next_rand(state, 40),
                    _ => next_rand(state, 100),
                };
                let mask = if bv > 30 { FAR } else { 1_u32.wrapping_shl(bv) };
                Term::for_test(Node::BVar(bv), mask)
            }
            2 => Term::for_test(Node::Sort(LevelId(0)), 0),
            3..=5 => {
                let mask = mask_of(&terms, a, 0) | mask_of(&terms, b, 0);
                Term::for_test(Node::App(TermId(a), TermId(b)), mask)
            }
            6 => {
                let mask = mask_of(&terms, a, 0) | mask_of(&terms, b, 1);
                Term::for_test(Node::Lam(TermId(a), TermId(b)), mask)
            }
            7 => {
                let mask = mask_of(&terms, a, 0) | mask_of(&terms, b, 1);
                Term::for_test(Node::Pi(TermId(a), TermId(b)), mask)
            }
            8 => {
                let idx = if next_rand(state, 4) == 0 {
                    PROJECTIONS
                } else {
                    next_rand(state, 4)
                };
                let mask = mask_of(&terms, a, 0);
                Term::for_test(
                    Node::Proj {
                        name: NameId(next_rand(state, 5).saturating_add(1)),
                        idx,
                        value: TermId(a),
                    },
                    mask,
                )
            }
            _ => {
                let c = next_rand(state, cur.max(1));
                let mask = mask_of(&terms, a, 0) | mask_of(&terms, b, 0) | mask_of(&terms, c, 1);
                Term::for_test(Node::Let(TermId(a), TermId(b), TermId(c)), mask)
            }
        };
        terms.push(term);
    }
    terms
}

fn first_of(copies: &mut Copies, terms: &[Term], tid: TermId) -> TermId {
    terms
        .get(index(tid.0))
        .map_or(tid, |info| copies.first_known(terms, tid, info))
}

type Renaming = BTreeMap<u32, u32>;

fn merged(first: &Renaming, second: &Renaming, binds: u32) -> Option<Renaming> {
    let mut all = first.clone();
    for (&left, &right) in second {
        match (left.checked_sub(binds), right.checked_sub(binds)) {
            (None, None) if left == right => {}
            (Some(left), Some(right)) => {
                if *all.entry(left).or_insert(right) != right {
                    return None;
                }
            }
            _ => return None,
        }
    }
    all.values().is_sorted_by(|a, b| a < b).then_some(all)
}

fn renaming(
    terms: &[Term],
    left: TermId,
    right: TermId,
    known: &mut BTreeMap<(u32, u32), Option<Renaming>>,
) -> Option<Renaming> {
    if let Some(found) = known.get(&(left.0, right.0)) {
        return found.clone();
    }
    let node = |at: TermId| terms.get(index(at.0)).map(|term| term.node);
    let mut both = |a, b, c, d, binds| {
        let first = renaming(terms, a, b, known)?;
        merged(&first, &renaming(terms, c, d, known)?, binds)
    };
    let found = match (node(left)?, node(right)?) {
        (Node::BVar(a), Node::BVar(b)) => Some(Renaming::from([(a, b)])),
        (Node::App(a, c), Node::App(b, d)) => both(a, b, c, d, 0),
        (Node::Lam(a, c), Node::Lam(b, d)) | (Node::Pi(a, c), Node::Pi(b, d)) => {
            both(a, b, c, d, 1)
        }
        (
            Node::Proj { name, idx, value },
            Node::Proj {
                name: other,
                idx: at,
                value: inner,
            },
        ) if (name, idx) == (other, at) => renaming(terms, value, inner, known),
        _ if left == right => {
            let mask = terms.get(index(left.0))?.mask;
            let free = (0..31).filter(|&at| mask.wrapping_shr(at) & 1 != 0);
            Some(free.map(|at| (at, at)).collect())
        }
        _ => None,
    };
    known.insert((left.0, right.0), found.clone());
    found
}

const RANGES: [Range<usize>; 9] = [
    0..0,
    0..200,
    200..400,
    400..600,
    600..800,
    100..500,
    300..750,
    0..800,
    700..800,
];

#[test]
fn copies_matches_reference_across_batches_and_distant_dags() {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let terms = build_random_terms(&mut state);
    let mut fast = Copies::default();
    let mut ref_copies = ReferenceCopies::default();
    fast.fit(terms.len());
    ref_copies.fit(terms.len());
    let mut matched = [0_usize; 2];
    let mut distant_hits = [0_usize; 2];
    for (mode, kept) in [Kept::Latest, Kept::Every].into_iter().enumerate() {
        for range in RANGES {
            fast.note(&terms, range.clone(), kept);
            ref_copies.note(&terms, range.clone(), kept);
            for id in 0..u32::try_from(terms.len()).unwrap_or(0) {
                let tid = TermId(id);
                assert_eq!(
                    fast.copied(tid),
                    ref_copies.copied(tid),
                    "copied {id} {range:?} {kept:?}"
                );
                let got = first_of(&mut fast, &terms, tid);
                let expected = ref_copies.first(&terms, tid);
                assert_eq!(got, expected, "first {id} {range:?} {kept:?}");
                if got != tid {
                    let far = usize::from(!range.contains(&index(id)));
                    for (tally, more) in [(&mut matched, 1), (&mut distant_hits, far)] {
                        if let Some(count) = tally.get_mut(mode) {
                            *count = count.saturating_add(more);
                        }
                    }
                }
            }
            for _ in 0..300 {
                let id = next_rand(&mut state, terms.len());
                let tid = TermId(id);
                let got = first_of(&mut fast, &terms, tid);
                let expected = ref_copies.first(&terms, tid);
                assert_eq!(got, expected, "repeat {id} {range:?} {kept:?}");
            }
        }
    }
    let [latest, every] = matched;
    assert!(latest > 0 && every > latest, "{latest} {every}");
    assert!(distant_hits.iter().all(|&hits| hits > 0));
}

#[test]
fn every_copy_is_an_order_preserving_renaming_of_its_first() {
    let mut copies = Copies::default();
    let mut found = 0_usize;
    for seed in 1..=12_u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let terms = build_random_terms(&mut state);
        let mut known = BTreeMap::new();
        copies.fit(terms.len());
        for range in RANGES {
            for kept in [Kept::Latest, Kept::Every] {
                copies.note(&terms, range.clone(), kept);
                for id in (0..u32::try_from(terms.len()).unwrap_or(0)).map(TermId) {
                    let first = first_of(&mut copies, &terms, id);
                    if first != id {
                        assert!(
                            renaming(&terms, id, first, &mut known).is_some(),
                            "seed {seed} {range:?} {kept:?}: {id:?} is not {first:?}"
                        );
                        found = found.saturating_add(1);
                    }
                }
            }
        }
    }
    assert!(found > 1_000, "{found}");
}

fn build_small_terms(state: &mut u64, len: u32) -> Vec<Term> {
    let mut terms = Vec::new();
    for at in 0..len {
        let (a, b) = (
            next_rand(state, index(at.max(1))),
            next_rand(state, index(at.max(1))),
        );
        let kind = if at == 0 { 0 } else { next_rand(state, 8) };
        let (node, mask) = match kind {
            0 => (Node::BVar(at & 1), 1_u32.wrapping_shl(at & 1)),
            1 => (
                Node::Lam(TermId(a), TermId(b)),
                mask_of(&terms, a, 0) | mask_of(&terms, b, 1),
            ),
            _ => (
                Node::App(TermId(a), TermId(b)),
                mask_of(&terms, a, 0) | mask_of(&terms, b, 0),
            ),
        };
        terms.push(Term::for_test(node, mask));
    }
    terms
}

#[test]
fn small_scopes_match_the_reference_and_report_only_order_preserving_copies() {
    let mut state = 7_u64;
    let mut found = 0_u32;
    for round in 0..40_000 {
        let terms = build_small_terms(&mut state, 9);
        for start in 0..6 {
            for kept in [Kept::Latest, Kept::Every] {
                let mut copies = Copies::default();
                copies.fit(terms.len());
                copies.note(&terms, start..terms.len(), kept);
                let mut reference = ReferenceCopies::default();
                reference.fit(terms.len());
                reference.note(&terms, start..terms.len(), kept);
                let mut known = BTreeMap::new();
                for at in (0..9).map(TermId) {
                    let first = first_of(&mut copies, &terms, at);
                    assert_eq!(
                        (first, copies.copied(at)),
                        (reference.first(&terms, at), reference.copied(at)),
                        "round {round} start {start} {kept:?}: {at:?}"
                    );
                    let copy = first != at;
                    assert!(
                        !copy || renaming(&terms, at, first, &mut known).is_some(),
                        "round {round} start {start} {kept:?}: {at:?} is not a copy of {first:?}"
                    );
                    found = found.saturating_add(u32::from(copy));
                }
            }
        }
    }
    assert!(found > 40_000, "{found}");
}

#[test]
fn scratch_first_copy_never_populates_far_map_across_clear() -> Result<(), &'static str> {
    use super::super::source::{Binding, Records, Source};
    use super::super::term::{SCRATCH, Spare, Terms};
    use crate::expr::ExportNode;
    use crate::level::LevelArena;

    struct LamZero(Option<Binding>);

    impl Records for LamZero {
        fn application(&mut self, _: usize) -> Option<(u32, u32)> {
            None
        }

        fn binding(&mut self, _: usize) -> Option<Binding> {
            self.0.take()
        }
    }

    let levels = LevelArena::new();
    let mut source = Source::new(u32::MAX);
    assert!(source.push_export(&levels, ExportNode::BVar(0)).is_some());
    let mut lam_rec = LamZero(Some(Binding {
        is_forall: false,
        ty: 0,
        body: 0,
    }));
    assert_eq!(source.append_run(1, &mut lam_rec), Some(1));
    assert!(
        source
            .push_export(&levels, ExportNode::Sort(LevelId(0)))
            .is_some()
    );

    let mut terms = Terms::new(&source, 1 << 10, true, Spare::default());
    terms.note_copies(2..3, Kept::Every);

    let base_lam = TermId(1);
    let base_lam_info = *source.base().get(1).ok_or("missing base lambda")?;
    assert_eq!(terms.first_copy(base_lam, &base_lam_info), base_lam);

    let scratch_lam = terms
        .make(&levels, Node::Lam(TermId(0), TermId(0)))
        .map_err(|_| "failed to allocate scratch lambda")?;
    assert_eq!(scratch_lam, TermId(SCRATCH));
    let scratch_lam_info = *terms.known(scratch_lam).ok_or("missing scratch lambda")?;
    assert_eq!(
        terms.first_copy(scratch_lam, &scratch_lam_info),
        scratch_lam
    );

    let mut direct = Copies::default();
    direct.note(source.base().all(), 2..3, Kept::Every);
    assert_eq!(
        direct.first_known(source.base().all(), base_lam, &base_lam_info),
        base_lam
    );
    assert_eq!(
        direct.first_known(source.base().all(), scratch_lam, &scratch_lam_info),
        scratch_lam
    );
    assert_eq!(direct.far.get(scratch_lam.0), None);

    terms.clear_scratch();
    let reused_bvar = terms
        .make(&levels, Node::BVar(0))
        .map_err(|_| "failed to allocate reused scratch bvar")?;
    assert_eq!(reused_bvar, TermId(SCRATCH));
    let reused_info = *terms.known(reused_bvar).ok_or("missing reused bvar")?;
    assert_eq!(terms.first_copy(reused_bvar, &reused_info), reused_bvar);
    assert_eq!(
        direct.first_known(source.base().all(), reused_bvar, &reused_info),
        reused_bvar
    );
    assert_eq!(direct.far.get(reused_bvar.0), None);
    Ok(())
}

#[test]
fn adversarial_hash_collisions_stay_bounded_and_sound() {
    use super::super::table::OutlineTable;

    const SIZE: usize = 256;
    const MASK: usize = SIZE - 1;
    const MAX_PROBE: usize = 32;
    const TARGET: usize = 17;

    let mut table = OutlineTable::default();
    assert_eq!(table.probe(1, 0, 0), None);
    assert_eq!(table.retained_bytes(), 0);

    let mut colliding = Vec::with_capacity(MAX_PROBE.saturating_mul(3));
    let mut candidate = 1_u64;
    while colliding.len() < MAX_PROBE.saturating_mul(3) {
        let head = candidate;
        let tail = candidate.rotate_left(19) ^ 0xa5a5_5a5a_f0f0_0f0f;
        if index(hash2(head, tail)) & MASK == TARGET {
            colliding.push((head, tail));
        }
        candidate = candidate.wrapping_add(1);
    }

    table.reset(128, Kept::Every);
    for (idx, &(head, tail)) in colliding.iter().enumerate() {
        let id = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
        assert_eq!(table.probe(id, head, tail), None);
        if idx < MAX_PROBE {
            assert_eq!(table.probe(u32::MAX, head, tail), Some(id));
        } else {
            assert_eq!(table.probe(u32::MAX, head, tail), None);
        }
    }

    for (idx, &(head, tail)) in colliding.iter().take(MAX_PROBE).enumerate() {
        let id = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
        assert_eq!(table.probe(id, head, tail), None);
        assert_eq!(table.probe(u32::MAX, head, tail), Some(id));
    }

    let mut grown_id = 10_000_u32;
    let mut filler = 1_u64.wrapping_shl(40);
    while grown_id < 10_200 {
        let head = filler;
        let tail = filler.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        if index(hash2(head, tail)) & MASK != TARGET {
            assert_eq!(table.probe(grown_id, head, tail), None);
            grown_id = grown_id.saturating_add(1);
        }
        filler = filler.wrapping_add(1);
    }

    for (idx, &(head, tail)) in colliding.iter().take(MAX_PROBE).enumerate() {
        let id = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
        let found = table.probe(u32::MAX, head, tail);
        assert!(found.is_none() || found == Some(id), "{id} -> {found:?}");
    }
}

#[test]
fn outline_table_retained_bytes_match_budget_after_clear() {
    use super::super::source::Source;
    use super::super::table::OutlineTable;
    use super::super::term::{Spare, Terms};
    use crate::expr::ExportNode;
    use crate::level::LevelArena;

    #[cfg(target_pointer_width = "64")]
    assert_eq!(core::mem::size_of::<OutlineTable>(), 88);

    let mut table = OutlineTable::default();
    table.clear();
    assert_eq!(table.retained_bytes(), 0);

    let mut proj_terms = Vec::with_capacity(1_025);
    proj_terms.push(Term::for_test(Node::BVar(0), 1));
    for idx in 0..1_024_u32 {
        proj_terms.push(Term::for_test(
            Node::Proj {
                name: NameId(1),
                idx,
                value: TermId(0),
            },
            1,
        ));
    }
    let mut copies = Copies::default();
    copies.note(&proj_terms, 0..proj_terms.len(), Kept::Every);
    copies.fit(proj_terms.len());
    assert!(
        copies.slots.retained_bytes() <= 41_472,
        "1025 proj workload retained {} B",
        copies.slots.retained_bytes()
    );

    table.reset(1_025, Kept::Every);
    for id in 1..=1_025_u32 {
        let _ = table.probe(id, u64::from(id), u64::from(id).wrapping_mul(3));
    }
    table.clear();
    assert!(
        table.retained_bytes() <= 41_472,
        "1025 direct workload retained {} B",
        table.retained_bytes()
    );

    for large in [65_536_usize, 1_048_576_usize] {
        let mut oversized = OutlineTable::default();
        oversized.reset(large, Kept::Every);
        oversized.clear();
        assert_eq!(oversized.retained_bytes(), 0, "len {large}");
    }

    let levels = LevelArena::new();
    let mut source = Source::new(u32::MAX);
    assert!(source.push_export(&levels, ExportNode::BVar(0)).is_some());
    let terms = Terms::new(&source, 1 << 10, false, Spare::default());
    let spare = terms.retire();
    assert_eq!(spare.copies().slots.retained_bytes(), 0);
    assert_eq!(spare.copies().near.capacity(), 0);
}

#[test]
fn outline_table_latches_growth_failure_until_clear_or_reset() {
    use super::super::table::OutlineTable;

    fn key(id: u32) -> (u64, u64) {
        (
            u64::from(id).wrapping_mul(0x9e37_79b9_7f4a_7c15),
            u64::from(id).wrapping_mul(0xd6e8_feb8_6659_fd93) ^ 0x55aa_aa55_0f0f_f0f0,
        )
    }

    fn fill_until_fail(table: &mut OutlineTable, fail_used: bool) -> (usize, usize) {
        table.reset(64, Kept::Every);
        assert_eq!(table.capacity(), 128);
        assert!(!table.grow_failed());
        for id in 1..=96_u32 {
            let (head, tail) = key(id);
            assert_eq!(table.probe(id, head, tail), None);
        }
        assert_eq!((table.capacity(), table.entry_count()), (128, 96));
        let (mut used_calls, mut slots_calls) = (0_usize, 0_usize);
        let (head, tail) = key(97);
        let found = table.try_probe_with(97, head, tail, |this| {
            this.try_grow_with(
                |words| {
                    used_calls = used_calls.saturating_add(1);
                    (!fail_used).then(|| alloc::vec![0_u64; words])
                },
                |_| {
                    slots_calls = slots_calls.saturating_add(1);
                    None
                },
            );
        });
        assert_eq!(found, None);
        assert!(table.grow_failed());
        assert_eq!((table.capacity(), table.entry_count()), (128, 97));
        (used_calls, slots_calls)
    }

    let mut table = OutlineTable::default();
    let (mut used_calls, mut slots_calls) = fill_until_fail(&mut table, false);
    assert_eq!((used_calls, slots_calls), (1, 1));

    let mut retry_grow_calls = 0_usize;
    for id in 98..=400_u32 {
        let (head, tail) = key(id);
        let found = table.try_probe_with(id, head, tail, |_| {
            retry_grow_calls = retry_grow_calls.saturating_add(1);
        });
        assert_eq!(found, None);
        assert_eq!(table.probe(u32::MAX, head, tail), None);
    }
    assert_eq!(retry_grow_calls, 0);
    assert_eq!((table.capacity(), table.entry_count()), (128, 97));
    table.try_grow_with(
        |_| {
            used_calls = used_calls.saturating_add(1);
            None
        },
        |_| {
            slots_calls = slots_calls.saturating_add(1);
            None
        },
    );
    assert_eq!((used_calls, slots_calls), (1, 1));
    for id in 1..=97_u32 {
        let (head, tail) = key(id);
        assert_eq!(table.probe(id, head, tail), None);
        assert_eq!(table.probe(u32::MAX, head, tail), Some(id));
    }

    table.clear();
    assert!(!table.grow_failed());
    assert_eq!(table.entry_count(), 0);
    for id in 1..=97_u32 {
        let (head, tail) = key(id);
        assert_eq!(table.probe(id, head, tail), None);
    }
    assert_eq!(table.capacity(), 256);

    assert_eq!(fill_until_fail(&mut table, true), (1, 0));
    table.reset(64, Kept::Every);
    assert!(!table.grow_failed());
    assert_eq!(table.entry_count(), 0);
    for id in 1..=97_u32 {
        let (head, tail) = key(id);
        assert_eq!(table.probe(id, head, tail), None);
    }
    assert_eq!(table.capacity(), 256);
    assert!(!table.grow_failed());
}
