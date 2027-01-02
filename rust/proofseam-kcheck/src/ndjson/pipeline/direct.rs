mod record;

use proofseam_kcheck_core::expr::ExportNode;
use proofseam_kcheck_core::nbe::{Binding, Records};

use super::super::{CheckError, Store, StreamState};
use crate::json::{Decimal, after, spelled, word_in};

const ID_BLOCK: usize = 100_000_000;
const BINDER_FLAG: u32 = 1 << 31;
const APP_WINDOW: usize = 72;
const BINDER_WINDOW: usize = 128;
const ZEROS: u64 = 0x3030_3030_3030_3030;
const NINE: u64 = 0x39 << 56;
const _: () = assert!(1_000_000_000 < BINDER_FLAG);

struct Direct<'a, const WIDTH: usize> {
    rest: &'a [u8],
    names: usize,
    max_name: usize,
    previous: u64,
    high: u8,
}

struct Bound {
    found: Binding,
    name: usize,
    len: usize,
}

#[inline]
fn packed<const WIDTH: usize>(value: usize) -> u64 {
    let last = u64::try_from(value.checked_rem(ID_BLOCK).unwrap_or(0)).unwrap_or(0);
    let digits = spelled(last);
    let lead = match WIDTH {
        2..=5 => 0,
        6 => u64::from_be_bytes(*b"\":\0\0\0\0\0\0"),
        7 => u64::from_be_bytes(*b":\0\0\0\0\0\0\0"),
        _ => return digits.swap_bytes(),
    };
    let bits = u32::try_from(WIDTH).unwrap_or(0).wrapping_shl(3);
    (lead | digits & 1_u64.wrapping_shl(bits).wrapping_sub(1)).swap_bytes()
}

#[inline]
const fn increment(previous: u64) -> u64 {
    if previous >= NINE {
        return carried(previous);
    }
    previous.wrapping_add(1 << 56)
}

#[inline(never)]
const fn carried(previous: u64) -> u64 {
    let previous = previous.swap_bytes();
    let places = (previous ^ 0x3939_3939_3939_3939).trailing_zeros() & !7;
    let mask = (1_u64.wrapping_shl(places)).wrapping_sub(1);
    previous
        .wrapping_sub(mask & 0x0909_0909_0909_0909)
        .wrapping_add(1_u64.wrapping_shl(places))
        .swap_bytes()
}

#[inline]
fn half<const N: usize>(window: &[u8; N], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*window.get(at..)?.first_chunk()?))
}

#[inline]
const fn low(value: usize) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

#[inline]
fn after_app<const N: usize>(window: &[u8; N]) -> Option<usize> {
    let opens = word_in(window, 0)? == u64::from_le_bytes(*b"{\"app\":{");
    if !opens {
        return None;
    }
    (word_in(window, 6)? == u64::from_le_bytes(*b":{\"arg\":")).then_some(14)
}

#[inline]
fn after_fn<const N: usize>(window: &[u8; N], at: usize) -> Option<usize> {
    let opens = half(window, at)? == u32::from_le_bytes(*b",\"fn");
    if !opens {
        return None;
    }
    after(window, at.wrapping_add(4), b"\":")
}

#[inline]
fn after_info(window: &[u8; BINDER_WINDOW], at: usize) -> Option<usize> {
    after(window, at, b"default\",\"body\":")
        .or_else(|| after(window, at, b"implicit\",\"body\":"))
        .or_else(|| after(window, at, b"instImplicit\",\"body\":"))
        .or_else(|| after(window, at, b"strictImplicit\",\"body\":"))
}

impl<'a, const WIDTH: usize> Direct<'a, WIDTH> {
    const UNUSED: u32 = match WIDTH {
        2 => 48,
        3 => 40,
        4 => 32,
        5 => 24,
        _ => 0,
    };

    fn new(rest: &'a [u8], names: usize, first: usize) -> Self {
        Self {
            rest,
            names,
            max_name: 0,
            previous: packed::<WIDTH>(first.wrapping_sub(1)),
            high: b'0'
                .wrapping_add(u8::try_from(first.checked_div(ID_BLOCK).unwrap_or(0)).unwrap_or(0)),
        }
    }

    #[inline]
    fn spells<const N: usize>(window: &[u8; N], at: usize, digits: u64, high: u8) -> Option<usize> {
        let end = at.wrapping_add(WIDTH);
        let same = (word_in(window, end.wrapping_sub(8))? ^ digits).wrapping_shr(Self::UNUSED) == 0;
        (same && (WIDTH <= 8 || window.get(at)? == &high)).then_some(end)
    }

    #[inline]
    fn number<const N: usize>(window: &[u8; N], at: usize) -> Option<(u32, usize)> {
        let digits = word_in(window, at)? ^ ZEROS;
        let marks = (digits.wrapping_add(0x7676_7676_7676_7676) | digits) & 0x8080_8080_8080_8080;
        let bits = marks.trailing_zeros() & !7;
        let [first, ..] = digits.to_le_bytes();
        if first.wrapping_sub(1) > 8 && (first != 0 || bits != 8) {
            return None;
        }
        let padded = digits.wrapping_shl(bits.wrapping_neg());
        let pairs = padded.wrapping_mul(10 << 8 | 1).wrapping_shr(8) & 0x00ff_00ff_00ff_00ff;
        let quads = pairs.wrapping_mul(100 << 16 | 1).wrapping_shr(16) & 0x0000_ffff_0000_ffff;
        let value = quads.wrapping_mul((10_000 << 32) | 1).wrapping_shr(32);
        let [a, b, c, d, ..] = value.to_le_bytes();
        let value = u32::from_le_bytes([a, b, c, d]);
        let end = at.wrapping_add(usize::try_from(bits.wrapping_shr(3)).ok()?);
        if WIDTH > 8
            && bits == 64
            && let Some(digit @ b'0'..=b'9') = window.get(end)
        {
            return Some((
                value.wrapping_mul(10).wrapping_add(u32::from(digit & 15)),
                end.wrapping_add(1),
            ));
        }
        Some((value, end))
    }

    #[inline]
    fn operand<const N: usize>(
        window: &[u8; N],
        at: usize,
        previous: u64,
        high: u8,
        id: usize,
    ) -> Option<(u32, usize)> {
        if let Some(end) = Self::spells(window, at, previous, high) {
            return Some((low(id.wrapping_sub(1)), end));
        }
        Self::number(window, at)
    }

    #[inline]
    fn suffix<const N: usize>(window: &[u8; N], at: usize, digits: u64, high: u8) -> Option<usize> {
        if half(window, at)? != u32::from_le_bytes(*b"},\"i") {
            return None;
        }
        if half(window, at.wrapping_add(3))? != u32::from_le_bytes(*b"ie\":") {
            return None;
        }
        let end = Self::spells(window, at.wrapping_add(7), digits, high)?;
        after(window, end, b"}\n")
    }

    #[inline(never)]
    fn monomorphic(&mut self) -> Option<usize> {
        let window = self.rest.first_chunk::<APP_WINDOW>()?;
        let next = increment(self.previous);
        let numbered = window.get(2) == Some(&b'i');
        let at = if numbered {
            let at = after(window, 0, b"{\"ie\":")?;
            let at = Self::spells(window, at, next, self.high)?;
            after(window, at, b",\"const\":{\"name\":")?
        } else {
            after(window, 0, b"{\"const\":{\"name\":")?
        };
        let (name, at) = Self::number(window, at)?;
        let at = after(window, at, b",\"us\":[]")?;
        let end = if numbered {
            after(window, at, b"}}\n")?
        } else {
            Self::suffix(window, at, next, self.high)?
        };
        let name = usize::try_from(name).ok()?;
        if name == 0 || name >= self.names {
            return None;
        }
        self.rest = self.rest.get(end..)?;
        self.previous = next;
        Some(name)
    }

    #[inline(never)]
    fn bound(rest: &[u8], previous: u64, high: u8, id: usize) -> Option<Bound> {
        let window = rest.first_chunk::<BINDER_WINDOW>()?;
        let next = increment(previous);
        let forall = after(window, 0, b"{\"forallE\":{\"binderInfo\":\"");
        let at = if let Some(at) = forall {
            at
        } else {
            let at = after(window, 0, b"{\"ie\":")?;
            let at = Self::spells(window, at, next, high)?;
            after(window, at, b",\"lam\":{\"binderInfo\":\"")?
        };
        let at = after_info(window, at)?;
        let (body, at) = Self::operand(window, at, previous, high, id)?;
        let at = after(window, at, b",\"name\":")?;
        let (name, at) = Self::number(window, at)?;
        let at = after(window, at, b",\"type\":")?;
        let (ty, at) = Self::operand(window, at, previous, high, id)?;
        let len = if forall.is_some() {
            Self::suffix(window, at, next, high)?
        } else {
            after(window, at, b"}}\n")?
        };
        (body.max(ty) < low(id)).then_some(Bound {
            found: Binding {
                is_forall: forall.is_some(),
                ty,
                body,
            },
            name: usize::try_from(name).ok()?,
            len,
        })
    }
}

impl<const WIDTH: usize> Records for Direct<'_, WIDTH> {
    #[inline]
    fn application(&mut self, id: usize) -> Option<(u32, u32)> {
        let window = self.rest.first_chunk::<APP_WINDOW>()?;
        let (previous, high) = (self.previous, self.high);
        let at = after_app(window)?;
        let (arg, at) = Self::operand(window, at, previous, high, id)?;
        let at = after_fn(window, at)?;
        let (function, at) = Self::operand(window, at, previous, high, id)?;
        let next = increment(previous);
        let end = Self::suffix(window, at, next, high)?;
        if usize::try_from(function).ok()? >= id || usize::try_from(arg).ok()? >= id {
            return None;
        }
        self.rest = self.rest.get(end..)?;
        self.previous = next;
        Some((function, arg))
    }

    #[inline]
    fn binding(&mut self, id: usize) -> Option<Binding> {
        let bound = Self::bound(self.rest, self.previous, self.high, id)?;
        if bound.name >= self.names {
            return None;
        }
        self.rest = self.rest.get(bound.len..)?;
        self.previous = increment(self.previous);
        self.max_name = self.max_name.max(bound.name.saturating_add(1));
        Some(bound.found)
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
    let mut next = *id;
    while next < limit {
        if let Some(pair) = direct.application(next) {
            nodes.push(<[u32; 2]>::from(pair));
        } else if let Some(found) = direct.binding(next) {
            let forall = if found.is_forall { BINDER_FLAG } else { 0 };
            nodes.push([found.ty | BINDER_FLAG, found.body | forall]);
        } else {
            break;
        }
        next = next.wrapping_add(1);
    }
    *id = next;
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
        let most = free.min(limit.saturating_sub(first));
        let mut count = 0_usize;
        loop {
            let remaining = most.saturating_sub(count);
            let line = line_no.saturating_add(count);
            let read = self.append(&mut direct, remaining, line)?;
            count = count.saturating_add(read);
            if read == remaining
                || !matches!(direct.rest.get(2), Some(b'c' | b'i'))
                || self.store.room() == 0
            {
                break;
            }
            let Some(name) = direct.monomorphic() else {
                break;
            };
            let line = line_no.saturating_add(count);
            self.admit_id(line)?;
            let inserted = self.name_ids.get(name).copied().and_then(|name| {
                let levels = self.store.intern_levels(&[])?;
                self.store.push_export(ExportNode::Const(name, levels))
            });
            if inserted.is_none() {
                return Err(CheckError::parse(line, super::super::EXPR_LIMIT));
            }
            count = count.saturating_add(1);
        }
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
