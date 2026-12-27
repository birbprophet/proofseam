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
    while quote_over.quote_map.size() <= MOST_SPARED {
        quote_over
            .quote_map
            .note(TermId(id), 1, TermId(id.saturating_add(1)));
        id = id.saturating_add(1);
        if usize::try_from(id).unwrap_or(0) > target {
            break;
        }
    }
    assert!(quote_over.quote_map.size() > MOST_SPARED);
    assert!(quote_over.retire().is_none());

    let mut sum_over = Core::new(
        &tables,
        &library,
        Limits::DEFAULT,
        Switches::ALL,
        true,
        None,
    );
    let mut sid = 0_u32;
    while sum_over.quote_map.size() < MOST_SPARED {
        sum_over
            .quote_map
            .note(TermId(sid), 1, TermId(sid.saturating_add(1)));
        sid = sid.saturating_add(1);
        if usize::try_from(sid).unwrap_or(0) > target {
            break;
        }
    }
    assert_eq!(sum_over.quote_map.size(), MOST_SPARED);
    sum_over.import_cache.note(TermId(1), 1, TermId(2));
    assert!(sum_over.import_cache.size() > 0 && sum_over.import_cache.size() < MOST_SPARED);
    assert!(sum_over.retire().is_none());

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
    while none_core.import_cache.size() <= MOST_SPARED {
        none_core
            .import_cache
            .note(TermId(nid), 1, TermId(nid.saturating_add(1)));
        nid = nid.saturating_add(1);
        if usize::try_from(nid).unwrap_or(0) > target {
            break;
        }
    }
    assert!(none_core.retire().is_none());
}
