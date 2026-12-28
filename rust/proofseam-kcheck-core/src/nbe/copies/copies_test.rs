use alloc::vec::Vec;
use core::ops::Range;

use super::super::table::{Paged, hash2, index, pair, ranks, split};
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

    fn note(&mut self, terms: &[Term], range: Range<usize>) {
        self.enabled = true;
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
        let hash = hash2(outline.0, outline.1);
        let home = index(hash) & self.slots.len().wrapping_sub(1);
        let mut target = home;
        for slot in [home, home ^ 1] {
            let raw = *self.slots.get(slot)?;
            if raw == 0 {
                target = slot;
                break;
            }
            let (tag, known) = split(raw);
            if tag == hash
                && known != 0
                && known != id
                && self.outline_of(terms, known) == Some(outline)
            {
                return Some(known);
            }
        }
        *self.slots.get_mut(target)? = pair(hash, id);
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

#[test]
fn copies_matches_reference_across_batches_distant_dags_and_wraparound() {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let terms = build_random_terms(&mut state);
    let mut fast = Copies::default();
    let mut ref_copies = ReferenceCopies::default();
    fast.fit(terms.len());
    ref_copies.fit(terms.len());
    fast.slots.stamp = u32::MAX.wrapping_sub(2);

    let ranges = [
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
    let mut matched = 0_usize;
    let mut distant_hits = 0_usize;
    for range in ranges {
        fast.note(&terms, range.clone());
        ref_copies.note(&terms, range.clone());
        for id in 0..u32::try_from(terms.len()).unwrap_or(0) {
            let tid = TermId(id);
            assert_eq!(
                fast.copied(tid),
                ref_copies.copied(tid),
                "copied {id} {range:?}"
            );
            let got = first_of(&mut fast, &terms, tid);
            let expected = ref_copies.first(&terms, tid);
            assert_eq!(got, expected, "first {id} {range:?}");
            if got != tid {
                matched = matched.saturating_add(1);
                if !range.contains(&index(id)) {
                    distant_hits = distant_hits.saturating_add(1);
                }
            }
        }
        for _ in 0..300 {
            let id = next_rand(&mut state, terms.len());
            let tid = TermId(id);
            let got = first_of(&mut fast, &terms, tid);
            let expected = ref_copies.first(&terms, tid);
            assert_eq!(got, expected, "repeat {id} {range:?}");
        }
    }
    assert!(matched > 0);
    assert!(distant_hits > 0);
    assert!(fast.slots.stamp >= 1 && fast.slots.stamp < 16);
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
    terms.note_copies(2..3);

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
    direct.note(source.base().all(), 2..3);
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
