use alloc::vec::Vec;

use super::super::table::{Val, hash_pair, index};
use super::super::term::TermId;
use super::{Found, NOTHING};

const PLACES: usize = 1 << 8;

#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Place {
    evictions: u64,
    term: u32,
    context: u32,
    found: Found,
}

const _: () = assert!(core::mem::size_of::<Place>() == 24);

const VACANT: Place = Place {
    evictions: 0,
    term: 0,
    context: u32::MAX,
    found: NOTHING,
};

#[derive(Clone, Debug)]
pub(in crate::nbe) struct Placed {
    places: Vec<Place>,
    floor: u64,
    on: bool,
    carried: bool,
}

impl Placed {
    pub(in crate::nbe) const fn new() -> Self {
        Self {
            places: Vec::new(),
            floor: 0,
            on: false,
            carried: false,
        }
    }

    pub(in crate::nbe) const fn begin(&mut self, on: bool) {
        (self.on, self.carried) = (on, false);
    }

    pub(in crate::nbe) const fn carried(&self) -> bool {
        self.carried
    }

    pub(in crate::nbe) const fn forget(&mut self, evictions: u64) {
        self.floor = evictions;
    }

    #[inline]
    fn slot(term: TermId, context: u32) -> usize {
        index(hash_pair(term.0, context)) & PLACES.wrapping_sub(1)
    }

    #[inline]
    pub(in crate::nbe) fn find(
        &mut self,
        term: TermId,
        context: u32,
        evictions: u64,
        want: bool,
    ) -> Option<Found> {
        let place = self.places.get(Self::slot(term, context))?;
        let known = place.found.value != Val::NONE;
        if place.term != term.0
            || place.context != context
            || place.evictions < self.floor
            || want && !known
        {
            return None;
        }
        self.carried |= !known || place.evictions != evictions;
        Some(place.found)
    }

    #[inline]
    pub(in crate::nbe) fn note(
        &mut self,
        term: TermId,
        context: u32,
        evictions: u64,
        found: Found,
    ) {
        if !self.on {
            return;
        }
        if self.places.is_empty() {
            self.places.resize(PLACES, VACANT);
        }
        if let Some(place) = self.places.get_mut(Self::slot(term, context)) {
            *place = Place {
                evictions,
                term: term.0,
                context,
                found,
            };
        }
    }
}

#[cfg(test)]
mod placed_test;
