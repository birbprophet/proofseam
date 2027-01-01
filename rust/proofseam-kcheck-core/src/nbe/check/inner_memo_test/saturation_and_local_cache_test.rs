use alloc::vec::Vec;

use super::super::{Capture, Fail, Far, FitProbe, Host, Res, Scope, TermId, memoized};
use super::{capture_term, direct, probe};
use crate::limits::Limits;
use crate::nbe::library::Library;
use crate::nbe::state::{Core, Switches};
use crate::nbe::tables::Tables;

#[test]
fn lookup_only_bounds_extreme_capture_ranges_and_aligns_overflow_filter() -> Res<()> {
    let extreme_range = u32::try_from(super::super::MAX_BUFFER)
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
    let _ = super::super::ensure_slots(&mut far.deep.slots).ok_or(Fail::Nodes)?;

    for (scope, is_compact) in [(&chain_scope, true), (&literal_scope, false)] {
        let cap = Capture::new(heap, extreme_term, scope);
        let chain = cap.chain(heap);
        assert_eq!(chain.is_some(), is_compact);
        let len = cap.len().ok_or(Fail::Invalid)?;
        let key_len = cap.key_len(chain).ok_or(Fail::Invalid)?;
        assert!(len > super::super::MAX_BUFFER);
        let query = super::super::Lookup {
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
        far.deep.live = super::super::MAX_BUFFER;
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
    let query = super::super::Lookup {
        term: &cap,
        term_chain: chain,
        goal: None,
        goal_chain: None,
        len,
        key_len,
        compact: key_len < len,
    };
    let hash = super::super::digest(query.full_words(heap));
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
    assert!(far.deep.words.capacity() <= super::super::MAX_WORDS);

    memoized(&mut core, true, |core, missed| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        far.deep.live = super::super::MAX_BUFFER;
        match far.probe(
            heap,
            extra_compact,
            &chain_scope,
            Some((extra_literal, &literal_scope)),
        ) {
            FitProbe::Miss(key @ super::super::FitKey::Extra { .. }) => missed.push(key),
            _ => return Err(Fail::Invalid.into()),
        }
        Ok(())
    })?;
    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.charged, 40_001);
    assert_eq!(far.deep.words.len(), 65_005);
    assert!(far.deep.words.capacity() <= super::super::MAX_WORDS);
    assert!(
        far.deep
            .slots()
            .iter()
            .any(|entry| entry.end & super::super::TAG != 0)
    );

    for &term in &sat_terms {
        assert!(!probe(&mut core, term, &literal_scope, None, true)?);
        let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        assert!(far.deep.words.len() <= super::super::MAX_WORDS);
        assert!(far.deep.words.capacity() <= super::super::MAX_WORDS);
    }

    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.charged, super::super::MAX_WORDS);
    assert_eq!(far.deep.words.len(), super::super::MAX_WORDS);
    assert!(far.deep.words.capacity() <= super::super::MAX_WORDS);
    assert!(
        far.deep
            .slots()
            .iter()
            .all(|entry| entry.end & super::super::TAG == 0)
    );

    assert!(probe(&mut core, seed_lit, &literal_scope, None, true)?);
    for &term in &sat_terms {
        assert!(probe(&mut core, term, &literal_scope, None, true)?);
    }

    memoized(&mut core, true, |core, _| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        far.deep.live = super::super::MAX_BUFFER;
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
            FitProbe::Miss(key @ super::super::FitKey::Far { .. }) => missed.push(key),
            _ => return Err(Fail::Invalid.into()),
        }
        let saved_live = far.deep.live;
        far.deep.live = super::super::MAX_BUFFER;
        match far.probe(heap, outer_extra, &chain_scope, None) {
            FitProbe::Miss(key @ super::super::FitKey::Extra { .. }) => missed.push(key),
            _ => return Err(Fail::Invalid.into()),
        }
        far.deep.live = saved_live;

        memoized(core, true, |core, inner_missed| {
            let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
            far.deep.live = super::super::MAX_BUFFER;
            match far.probe(
                heap,
                extra_compact,
                &chain_scope,
                Some((extra_literal, &literal_scope)),
            ) {
                FitProbe::Miss(key @ super::super::FitKey::Extra { .. }) => inner_missed.push(key),
                _ => return Err(Fail::Invalid.into()),
            }
            Ok(())
        })?;
        for term in [lit_a, lit_b, lit_c, lit_d] {
            assert!(!probe(core, term, &literal_scope, None, true)?);
        }
        let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        assert!(far.deep.words.len() <= super::super::MAX_WORDS);
        assert!(far.deep.words.capacity() <= super::super::MAX_WORDS);
        assert!(
            far.deep
                .slots()
                .iter()
                .all(|entry| entry.end & super::super::TAG == 0)
        );
        Ok(())
    })?;

    let (_, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
    assert_eq!(far.deep.charged, super::super::MAX_WORDS);
    assert!(far.deep.words.len() <= super::super::MAX_WORDS);
    assert!(far.deep.words.capacity() <= super::super::MAX_WORDS);

    for term in [seed_lit, lit_a, lit_b, lit_c, lit_d] {
        assert!(probe(&mut core, term, &literal_scope, None, true)?);
    }
    for term in [kept_compact, outer_far, outer_extra] {
        assert!(probe(&mut core, term, &chain_scope, None, true)?);
    }
    memoized(&mut core, true, |core, _| {
        let (heap, _, far) = core.memo(true).ok_or(Fail::Invalid)?;
        far.deep.live = super::super::MAX_BUFFER;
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
fn local_cache_packs_bounds_grows_and_falls_back_on_oom() -> Res<()> {
    assert_eq!(super::super::LocalCache::pack(TermId(0)), Some(1));
    assert_eq!(
        super::super::LocalCache::pack(TermId(super::super::TAG.wrapping_sub(2))),
        Some(super::super::TAG.wrapping_sub(1))
    );
    assert_eq!(
        super::super::LocalCache::pack(TermId(super::super::TAG.wrapping_sub(1))),
        None
    );
    assert_eq!(super::super::LocalCache::pack(TermId(u32::MAX)), None);

    assert!(super::super::LocalCache::try_new_with(|_, _| None).is_none());
    assert!(super::super::LocalCache::try_new_with(|_, _| Some(())).is_none());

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

    far.local_insert(TermId(super::super::TAG.wrapping_sub(1)), false);
    assert!(far.local.is_none());
    assert_eq!(
        far.local_get(TermId(super::super::TAG.wrapping_sub(1))),
        None
    );

    far.local_insert(TermId(2), false);
    assert!(far.local.is_some());
    assert_eq!(far.local_get(TermId(0)), Some(false));
    assert_eq!(far.local_get(TermId(1)), Some(true));
    assert_eq!(far.local_get(TermId(2)), Some(false));
    let expected_init = super::super::INITIAL_LOCAL_SLOTS
        .saturating_mul(size_of::<u32>())
        .saturating_add(size_of::<super::super::LocalCache>());
    assert_eq!(far.size(), expected_init);

    far.local_insert(TermId(super::super::TAG.wrapping_sub(1)), false);
    assert_eq!(
        far.local_get(TermId(super::super::TAG.wrapping_sub(1))),
        None
    );

    let [cache] = far.local.as_deref_mut().ok_or(Fail::Invalid)?;
    for id in 3..32_u32 {
        assert!(cache.insert_packed_with(id.saturating_add(1), |words, n| {
            words.try_reserve_exact(n).ok()
        }));
    }
    assert_eq!(cache.slots.len(), super::super::INITIAL_LOCAL_SLOTS);
    assert!(!cache.insert_packed_with(0x21_u32 | super::super::TAG, |_, _| None));
    assert_eq!(cache.slots.len(), super::super::INITIAL_LOCAL_SLOTS);
    assert_eq!(cache.get_packed(1), Some(false));
    assert_eq!(cache.get_packed(2), Some(true));
    assert_eq!(cache.get_packed(3), Some(false));
    assert_eq!(cache.get_packed(33), None);

    for id in 32..17_000_u32 {
        let entry = id.saturating_add(1);
        if entry >= super::super::TAG {
            return Err(Fail::Invalid.into());
        }
        let packed = if id & 1 == 0 {
            entry
        } else {
            entry | super::super::TAG
        };
        let _ = cache.insert_packed(packed);
    }
    assert_eq!(cache.slots.len(), super::super::MAX_LOCAL_SLOTS);
    assert!(cache.len <= super::super::MAX_LOCAL_SLOTS);
    assert!(cache.slots.len().saturating_mul(size_of::<u32>()) <= 65_536);
    let max_size = super::super::MAX_LOCAL_SLOTS
        .saturating_mul(size_of::<u32>())
        .saturating_add(size_of::<super::super::LocalCache>());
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
