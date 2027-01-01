use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::super::table::{Kept, hash2, index};
use super::super::super::term::{Node, Term, TermId};
use super::super::Copies;
use super::{ReferenceCopies, first_of, mask_of, next_rand, renaming};
use crate::level::{LevelId, NameId};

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
    use super::super::super::source::{Binding, Records, Source};
    use super::super::super::term::{SCRATCH, Spare, Terms};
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
    use super::super::super::table::OutlineTable;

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
    use super::super::super::source::Source;
    use super::super::super::table::OutlineTable;
    use super::super::super::term::{Spare, Terms};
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
    use super::super::super::table::OutlineTable;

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
