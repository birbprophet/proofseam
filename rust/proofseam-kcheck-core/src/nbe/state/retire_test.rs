use alloc::vec::Vec;

use super::super::library::Library;
use super::super::tables::Tables;
use super::super::term::TermId;
use super::{Core, MOST_SPARED, Switches};
use crate::limits::Limits;

#[test]
fn retire_accounts_for_quote_maps_and_reset_releases_oversized_buffers() {
    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    let target = MOST_SPARED.saturating_add(1);

    let mut quote_over = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::ALL,
        true,
        None,
    );
    let mut id = 0_u32;
    while quote_over.quote_map.size() < MOST_SPARED {
        quote_over
            .quote_map
            .note(TermId(id), 1, TermId(id.saturating_add(1)));
        id = id.saturating_add(1);
        if usize::try_from(id).unwrap_or(0) > target {
            break;
        }
    }
    assert_eq!(quote_over.quote_map.size(), MOST_SPARED);
    quote_over.import_cache.note(TermId(1), 1, TermId(2));
    assert!(quote_over.import_cache.size() > 0 && quote_over.import_cache.size() < MOST_SPARED);
    assert!(quote_over.retire().is_none());

    let mut reset_core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::ALL,
        true,
        None,
    );
    let mut rid = 0_u32;
    while reset_core.quote_map.size() < MOST_SPARED {
        reset_core
            .quote_map
            .note(TermId(rid), 1, TermId(rid.saturating_add(1)));
        rid = rid.saturating_add(1);
        if usize::try_from(rid).unwrap_or(0) > target {
            break;
        }
    }
    reset_core.import_cache.note(TermId(1), 1, TermId(2));
    reset_core.reset();
    assert_eq!(reset_core.quote_map.size(), 0);
    assert_eq!(reset_core.import_cache.held(), 0);
    assert!(reset_core.retire().is_some());

    let mut none_core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::NONE,
        true,
        None,
    );
    let mut nid = 0_u32;
    while none_core.import_cache.size() < MOST_SPARED {
        none_core
            .import_cache
            .note(TermId(nid), 1, TermId(nid.saturating_add(1)));
        nid = nid.saturating_add(1);
        if usize::try_from(nid).unwrap_or(0) > target {
            break;
        }
    }
    assert_eq!(none_core.import_cache.size(), MOST_SPARED);
    none_core.quote_map.note(TermId(1), 1, TermId(2));
    assert!(none_core.retire().is_none());
}

#[test]
fn retire_accounts_for_recall_retained_bytes_including_soft_tiny() {
    use super::super::recall::{Key, WIDE};
    use super::super::table::Val;

    let tables = Tables::new(Limits::DEFAULT, Limits::DEFAULT.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::ALL,
        true,
        None,
    );
    assert_eq!(core.caches.recall.tables_size(), 0);
    assert_eq!(core.caches.tables_size(), 0);

    let key = Key {
        words: [1; WIDE],
        hash: 7,
        used: 2,
        cell: Val::NONE,
    };
    core.caches.recall.store_soft(&key, Val(1), false);
    let recall_bytes = core.caches.recall.tables_size();
    assert!(recall_bytes >= 1024 * 32);
    assert_eq!(core.caches.tables_size(), recall_bytes);

    core.reset();
    assert_eq!(core.caches.recall.tables_size(), recall_bytes);
    assert_eq!(core.caches.tables_size(), recall_bytes);

    let target = MOST_SPARED.saturating_add(1);
    let mut id = 0_u32;
    while core.quote_map.size().saturating_add(recall_bytes) <= MOST_SPARED {
        core.quote_map
            .note(TermId(id), 1, TermId(id.saturating_add(1)));
        id = id.saturating_add(1);
        if usize::try_from(id).unwrap_or(0) > target {
            break;
        }
    }
    assert!(core.quote_map.size() <= MOST_SPARED);
    assert!(core.caches.tables_size() <= MOST_SPARED);
    assert!(
        core.quote_map.size().saturating_add(recall_bytes) > MOST_SPARED,
        "quote={} recall={recall_bytes}",
        core.quote_map.size()
    );
    assert!(core.retire().is_none());

    let none_core = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::NONE,
        true,
        None,
    );
    assert_eq!(none_core.caches.recall.tables_size(), 0);
}
