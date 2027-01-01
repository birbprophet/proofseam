mod record;

use proofseam_kcheck_core::nbe::{Binding, Records};

use super::super::{CheckError, Store, StreamState, skip_binder_info};
use crate::json::{Cursor, Decimal};

const ID_BLOCK: usize = 100_000_000;
const BINDER_FLAG: u32 = 1 << 31;
const RECENT_LEN: usize = 16;
const RECENT_MASK: usize = 15;
const _: () = assert!(1_000_000_000 < BINDER_FLAG);

#[derive(Clone, Copy)]
struct RecentEntry {
    raw: u64,
    high: u8,
    value: u32,
}

struct RecentRefs {
    entries: [Option<RecentEntry>; RECENT_LEN],
}

impl RecentRefs {
    const fn new() -> Self {
        Self {
            entries: [None; RECENT_LEN],
        }
    }

    #[inline]
    fn slot(raw: u64) -> usize {
        let [low, next, ..] = raw.to_le_bytes();
        usize::from(low ^ next) & RECENT_MASK
    }

    #[inline]
    fn get(&self, raw: u64, high: u8) -> Option<u32> {
        let entry = self.entries.get(Self::slot(raw))?.as_ref()?;
        (entry.raw == raw && entry.high == high).then_some(entry.value)
    }

    #[inline]
    fn put(&mut self, raw: u64, high: u8, value: u32) {
        if let Some(entry) = self.entries.get_mut(Self::slot(raw)) {
            *entry = Some(RecentEntry { raw, high, value });
        }
    }
}

struct Direct<'a, const WIDTH: usize> {
    rest: &'a [u8],
    names: usize,
    max_name: usize,
    previous: u64,
    high: u8,
    recent: RecentRefs,
}

fn packed<const WIDTH: usize>(mut value: usize) -> u64 {
    let mut digits = match WIDTH {
        2..=5 => [0_u8; 8],
        6 => *b"\":000000",
        7 => *b":0000000",
        _ => *b"00000000",
    };
    for digit in digits.iter_mut().rev().take(WIDTH) {
        *digit = b'0'.wrapping_add(u8::try_from(value.checked_rem(10).unwrap_or(0)).unwrap_or(0));
        value = value.checked_div(10).unwrap_or(0);
    }
    u64::from_be_bytes(digits)
}

#[inline]
fn increment(previous: u64) -> u64 {
    if previous & 255 != u64::from(b'9') {
        return previous.wrapping_add(1);
    }
    let places = (previous ^ 0x3939_3939_3939_3939).trailing_zeros() & !7;
    let mask = (1_u64.wrapping_shl(places)).wrapping_sub(1);
    previous
        .wrapping_sub(mask & 0x0909_0909_0909_0909)
        .wrapping_add(1_u64.wrapping_shl(places))
}

#[inline]
fn word(bytes: &[u8], end: usize) -> Option<u64> {
    Some(u64::from_be_bytes(
        *bytes.get(end.wrapping_sub(8)..)?.first_chunk()?,
    ))
}

impl<'a, const WIDTH: usize> Direct<'a, WIDTH> {
    const MASK: u64 = match WIDTH {
        2 => 0x0000_0000_0000_ffff,
        3 => 0x0000_0000_00ff_ffff,
        4 => 0x0000_0000_ffff_ffff,
        5 => 0x0000_00ff_ffff_ffff,
        _ => u64::MAX,
    };

    fn new(rest: &'a [u8], names: usize, first: usize) -> Self {
        Self {
            rest,
            names,
            max_name: 0,
            previous: packed::<WIDTH>(first.wrapping_sub(1)),
            high: b'0'
                .wrapping_add(u8::try_from(first.checked_div(ID_BLOCK).unwrap_or(0)).unwrap_or(0)),
            recent: RecentRefs::new(),
        }
    }

    #[inline]
    fn operand<const N: usize>(
        &mut self,
        bytes: &[u8; N],
        start: usize,
        at: usize,
    ) -> Option<(u32, usize)> {
        let end = start.wrapping_add(WIDTH);
        let raw = word(bytes, end)? & Self::MASK;
        let high = if WIDTH > 8 { *bytes.get(start)? } else { 0 };
        if raw == self.previous && (WIDTH <= 8 || high == self.high) {
            return Some((u32::try_from(at.wrapping_sub(1)).ok()?, end));
        }
        if let Some(cached) = self.recent.get(raw, high) {
            return Some((cached, end));
        }
        let (value, num_end) = Self::number(bytes, start)?;
        if num_end == end {
            self.recent.put(raw, high, value);
        }
        Some((value, num_end))
    }

    #[inline]
    fn number<const N: usize>(bytes: &[u8; N], start: usize) -> Option<(u32, usize)> {
        let digits =
            u64::from_le_bytes(*bytes.get(start..)?.first_chunk()?) ^ 0x3030_3030_3030_3030;
        let marks = (digits.wrapping_add(0x7676_7676_7676_7676) | digits) & 0x8080_8080_8080_8080;
        let bits = marks.trailing_zeros() & !7;
        if bits == 0 || (digits.trailing_zeros() >= 8 && bits != 8) {
            return None;
        }
        let padded = digits.wrapping_shl(bits.wrapping_neg());
        let pairs = padded.wrapping_mul(10 << 8 | 1).wrapping_shr(8) & 0x00ff_00ff_00ff_00ff;
        let quads = pairs.wrapping_mul(100 << 16 | 1).wrapping_shr(16) & 0x0000_ffff_0000_ffff;
        let result = quads.wrapping_mul((10_000 << 32) | 1).wrapping_shr(32);
        let end = start.wrapping_add(usize::try_from(bits >> 3).ok()?);
        let value = u32::try_from(result).ok()?;
        if WIDTH > 8
            && bits == 64
            && let Some(digit @ b'0'..=b'9') = bytes.get(end)
        {
            return Some((
                value.wrapping_mul(10).wrapping_add(u32::from(digit & 15)),
                end.wrapping_add(1),
            ));
        }
        Some((value, end))
    }

    #[inline]
    fn suffix<const N: usize>(
        &self,
        bytes: &[u8; N],
        offset: usize,
        expected: u64,
    ) -> Option<usize> {
        let end = offset.wrapping_add(WIDTH.wrapping_add(7));
        let after = end.wrapping_add(2);
        if u64::from_le_bytes(*bytes.get(offset..)?.first_chunk()?) << 8
            == u64::from_le_bytes(*b"\0},\"ie\":")
            && (WIDTH <= 8 || bytes.get(offset.wrapping_add(7))? == &self.high)
            && (word(bytes, end)? & Self::MASK) == expected
            && bytes.get(end..after)? == b"}\n"
        {
            return Some(after);
        }
        None
    }
}

impl<const WIDTH: usize> Records for Direct<'_, WIDTH> {
    #[inline]
    fn application(&mut self, at: usize) -> Option<(u32, u32)> {
        let bytes = self.rest.first_chunk::<64>()?;
        if !bytes.starts_with(b"{\"app\":{\"arg\":") {
            return None;
        }
        let (arg, middle) = self.operand(bytes, 14, at)?;
        if u64::from_le_bytes(*bytes.get(middle..)?.first_chunk()?) << 16
            != u64::from_le_bytes(*b"\0\0,\"fn\":")
        {
            return None;
        }
        let (function, suffix) = self.operand(bytes, middle.wrapping_add(6), at)?;
        if usize::try_from(arg.max(function)).ok()? >= at {
            return None;
        }
        let next = increment(self.previous);
        let end = self.suffix(bytes, suffix, next)?;
        self.rest = self.rest.get(end..)?;
        self.previous = next;
        Some((function, arg))
    }

    #[inline(never)]
    fn binding(&mut self, at: usize) -> Option<Binding> {
        let bytes = self.rest.first_chunk::<128>()?;
        let next = increment(self.previous);
        let mut scan = Cursor(bytes);
        let is_forall = scan.skip(b"{\"forallE\":{\"binderInfo\":\"").is_some();
        if !is_forall {
            scan.skip(b"{\"ie\":")?;
            if (word(bytes, WIDTH.wrapping_add(6))? & Self::MASK) != next
                || (WIDTH > 8 && bytes.get(6)? != &self.high)
            {
                return None;
            }
            scan.0 = scan.0.get(WIDTH..)?;
            scan.skip(b",\"lam\":{\"binderInfo\":\"")?;
        }
        skip_binder_info(&mut scan)?;
        scan.skip(b"\",\"body\":")?;
        let (body, at_name) = self.operand(bytes, bytes.len().wrapping_sub(scan.0.len()), at)?;
        if !bytes.get(at_name..)?.starts_with(b",\"name\":") {
            return None;
        }
        let (name, at_type) = Self::number(bytes, at_name.wrapping_add(8))?;
        if !bytes.get(at_type..)?.starts_with(b",\"type\":") {
            return None;
        }
        let (ty, end) = self.operand(bytes, at_type.wrapping_add(8), at)?;
        let name_idx = usize::try_from(name).ok()?;
        if name_idx >= self.names || usize::try_from(body.max(ty)).ok()? >= at {
            return None;
        }
        let len = if is_forall {
            self.suffix(bytes, end, next)?
        } else {
            bytes.get(end..)?.strip_prefix(b"}}\n")?;
            end.wrapping_add(3)
        };
        self.rest = self.rest.get(len..)?;
        self.previous = next;
        self.max_name = self.max_name.max(name_idx.saturating_add(1));
        Some(Binding {
            is_forall,
            body,
            ty,
        })
    }
}

#[inline(never)]
fn decode_packed_width<const WIDTH: usize>(
    bytes: &[u8],
    id: &mut usize,
    limit: usize,
    names: &mut usize,
    nodes: &mut Vec<[u32; 2]>,
) -> usize {
    let mut direct = Direct::<WIDTH>::new(bytes, usize::MAX, *id);
    while *id < limit {
        let cur = *id;
        if let Some(pair) = direct.application(cur) {
            nodes.push(<[u32; 2]>::from(pair));
            *id = cur.wrapping_add(1);
            continue;
        }
        if let Some(found) = direct.binding(cur) {
            let forall = if found.is_forall { BINDER_FLAG } else { 0 };
            nodes.push([found.ty | BINDER_FLAG, found.body | forall]);
            *id = cur.wrapping_add(1);
            continue;
        }
        break;
    }
    *names = (*names).max(direct.max_name);
    bytes.len().wrapping_sub(direct.rest.len())
}

pub(in super::super) fn decode_packed_run(
    bytes: &[u8],
    id: &mut usize,
    names: &mut usize,
    nodes: &mut Vec<[u32; 2]>,
) -> usize {
    match *id {
        11..=99 => decode_packed_width::<2>(bytes, id, 100, names, nodes),
        101..=999 => decode_packed_width::<3>(bytes, id, 1_000, names, nodes),
        1_001..=9_999 => decode_packed_width::<4>(bytes, id, 10_000, names, nodes),
        10_001..=99_999 => decode_packed_width::<5>(bytes, id, 100_000, names, nodes),
        100_001..=999_999 => decode_packed_width::<6>(bytes, id, 1_000_000, names, nodes),
        1_000_001..=9_999_999 => decode_packed_width::<7>(bytes, id, 10_000_000, names, nodes),
        10_000_001..=99_999_999 => decode_packed_width::<8>(bytes, id, ID_BLOCK, names, nodes),
        cur @ 100_000_001..=999_999_999 if !cur.is_multiple_of(ID_BLOCK) => {
            decode_packed_width::<9>(bytes, id, cur.next_multiple_of(ID_BLOCK), names, nodes)
        }
        _ => 0,
    }
}

impl<S: Store> StreamState<S> {
    #[inline(never)]
    fn packed_run<'a, const WIDTH: usize>(
        &mut self,
        bytes: &'a [u8],
        line_no: usize,
        limit: usize,
    ) -> Result<(&'a [u8], usize), CheckError> {
        let first = self.store.export_len();
        let mut direct = Direct::<WIDTH>::new(bytes, self.name_ids.len(), first);
        let free = usize::try_from(self.free_ids).unwrap_or(0);
        let count = self.append(&mut direct, free.min(limit.saturating_sub(first)), line_no)?;
        if count > 0 {
            self.next_expr = Decimal::new(self.store.export_len());
        }
        Ok((direct.rest, count))
    }

    pub(super) fn consume_run<'a>(
        &mut self,
        bytes: &'a [u8],
        line_no: usize,
    ) -> Result<(&'a [u8], usize), CheckError> {
        if self.format_version.is_none() {
            return Ok((bytes, 0));
        }
        match self.store.export_len() {
            11..=99 => self.packed_run::<2>(bytes, line_no, 100),
            101..=999 => self.packed_run::<3>(bytes, line_no, 1_000),
            1_001..=9_999 => self.packed_run::<4>(bytes, line_no, 10_000),
            10_001..=99_999 => self.packed_run::<5>(bytes, line_no, 100_000),
            100_001..=999_999 => self.packed_run::<6>(bytes, line_no, 1_000_000),
            1_000_001..=9_999_999 => self.packed_run::<7>(bytes, line_no, 10_000_000),
            10_000_001..=99_999_999 => self.packed_run::<8>(bytes, line_no, ID_BLOCK),
            id @ 100_000_001..=999_999_999 if !id.is_multiple_of(ID_BLOCK) => {
                self.packed_run::<9>(bytes, line_no, id.next_multiple_of(ID_BLOCK))
            }
            _ => self.read_run(bytes, line_no),
        }
    }
}

#[cfg(test)]
mod model;
