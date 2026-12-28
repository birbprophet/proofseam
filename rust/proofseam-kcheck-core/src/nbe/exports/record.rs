use super::super::term::{Node, Term, TermId};
use crate::level::{LevelId, NameId};

const LAM: u8 = 1;
const PI: u8 = 2;
const WIDE: u8 = 3;
const WIDTH: u8 = 7;
const WORD: u8 = 5;
const ROOM: usize = 1040;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Origin {
    pub own: u32,
    pub first: u32,
}

#[inline]
fn width(value: u64) -> u8 {
    let bits = u64::BITS.wrapping_sub(value.leading_zeros());
    u8::try_from(bits.wrapping_add(7).wrapping_shr(3)).unwrap_or(WIDTH)
}

impl Origin {
    #[inline]
    fn pack(self, child: TermId) -> u64 {
        if child.0 >= self.first {
            let back = self.own.wrapping_sub(child.0).wrapping_sub(1);
            return u64::from(back).wrapping_shl(1);
        }
        let below = self.first.wrapping_sub(child.0).wrapping_sub(1);
        u64::from(below).wrapping_shl(1) | 1
    }

    #[inline]
    fn unpack(self, value: u64) -> Option<TermId> {
        let back = u32::try_from(value.wrapping_shr(1)).ok()?;
        let from = if value & 1 == 0 { self.own } else { self.first };
        let child = from.checked_sub(back)?.checked_sub(1)?;
        (value & 1 != 0 || child >= self.first).then_some(TermId(child))
    }
}

#[derive(Clone, Debug)]
pub struct Sheet {
    bytes: [u8; ROOM],
    used: usize,
}

impl Sheet {
    pub const fn new() -> Self {
        Self {
            bytes: [0; ROOM],
            used: 0,
        }
    }

    pub const fn len(&self) -> usize {
        self.used
    }

    pub const fn clear(&mut self) {
        self.used = 0;
    }

    pub fn written(&self) -> Option<&[u8]> {
        self.bytes.get(..self.used)
    }

    #[inline]
    fn put(&mut self, value: u64, width: u8) {
        let rest = self.bytes.get_mut(self.used..);
        if let Some(whole) = rest.and_then(<[u8]>::first_chunk_mut::<8>) {
            *whole = value.to_le_bytes();
        }
        self.used = self.used.wrapping_add(usize::from(width));
    }
}

#[inline]
fn take(bytes: &[u8], from: usize, width: u8) -> Option<u64> {
    let rest = bytes.get(from..)?;
    if let Some(whole) = rest.first_chunk::<8>() {
        let kept = u64::MAX
            .checked_shr(64_u32.wrapping_sub(u32::from(width).wrapping_mul(8)))
            .unwrap_or(0);
        return Some(u64::from_le_bytes(*whole) & kept);
    }
    let found = rest.get(..usize::from(width))?;
    let mut all = [0_u8; 8];
    all.get_mut(..found.len())?.copy_from_slice(found);
    Some(u64::from_le_bytes(all))
}

#[inline]
fn two(sheet: &mut Sheet, kind: u8, first: u64, second: u64) {
    let (left, right) = (width(first), width(second));
    let header = kind | left.wrapping_shl(2) | right.wrapping_shl(5);
    let start = left.wrapping_add(1);
    sheet.put(first.wrapping_shl(8) | u64::from(header), start);
    sheet.put(second, right);
}

#[cold]
fn wide(sheet: &mut Sheet, tag: u8, words: &[u64]) {
    sheet.put(u64::from(WIDE | tag.wrapping_shl(2)), 1);
    for &word in words {
        sheet.put(word, WORD);
    }
}

const fn words(tag: u8) -> u8 {
    match tag {
        2 | 9 => 2,
        3 | 4 | 8 => 3,
        _ => 1,
    }
}

const fn measure(header: u8) -> u8 {
    let size = if header & WIDE == WIDE {
        words(header.wrapping_shr(2)).wrapping_mul(WORD)
    } else {
        (header.wrapping_shr(2) & WIDTH).wrapping_add(header.wrapping_shr(5))
    };
    size.wrapping_add(1)
}

const LENGTHS: [u8; 256] = {
    let mut lengths = [0; 256];
    let mut rest: &mut [u8] = &mut lengths;
    let mut header = 0_u8;
    while let Some((first, more)) = rest.split_first_mut() {
        *first = measure(header);
        header = header.wrapping_add(1);
        rest = more;
    }
    lengths
};

#[inline]
pub fn length(header: u8) -> usize {
    let size = LENGTHS.get(usize::from(header)).copied();
    usize::from(size.unwrap_or(0))
}

#[inline]
pub fn write(sheet: &mut Sheet, term: &Term, from: Origin) {
    match term.node {
        Node::App(f, x) => two(sheet, 0, from.pack(f), from.pack(x)),
        Node::Lam(ty, body) => two(sheet, LAM, from.pack(ty), from.pack(body)),
        Node::Pi(ty, body) => two(sheet, PI, from.pack(ty), from.pack(body)),
        _ => write_wide(sheet, term, from),
    }
}

#[cold]
#[inline(never)]
fn write_wide(sheet: &mut Sheet, term: &Term, from: Origin) {
    let (one, params) = (u64::from, term.params());
    match term.node {
        Node::BVar(idx) => wide(sheet, 1, &[one(idx)]),
        Node::Sort(level) => wide(sheet, 2, &[one(level.0), one(params)]),
        Node::Const { name, levels } => {
            wide(sheet, 3, &[one(name.0), one(levels), one(params)]);
        }
        Node::Let(ty, value, body) => {
            wide(sheet, 4, &[ty, value, body].map(|child| from.pack(child)));
        }
        Node::Nat(id) => wide(sheet, 5, &[one(id)]),
        Node::Str(id) => wide(sheet, 6, &[one(id)]),
        Node::Bytes(id) => wide(sheet, 7, &[one(id)]),
        Node::Proj { name, idx, value } => {
            wide(sheet, 8, &[one(name.0), one(idx), from.pack(value)]);
        }
        Node::FVar { id, level } => wide(sheet, 9, &[one(id), one(level)]),
        Node::App(..) | Node::Lam(..) | Node::Pi(..) => {}
    }
}

pub fn read(bytes: &[u8], at: usize, from: Origin) -> Option<(Node, u32)> {
    let header = *bytes.get(at)?;
    let start = at.checked_add(1)?;
    let kind = header & WIDE;
    if kind != WIDE {
        let (left, right) = (header.wrapping_shr(2) & WIDTH, header.wrapping_shr(5));
        let middle = start.checked_add(usize::from(left))?;
        let first = from.unpack(take(bytes, start, left)?)?;
        let second = from.unpack(take(bytes, middle, right)?)?;
        let node = match kind {
            0 => Node::App(first, second),
            LAM => Node::Lam(first, second),
            _ => Node::Pi(first, second),
        };
        return Some((node, 0));
    }
    let word = |nth: usize| {
        let skip = nth.checked_mul(usize::from(WORD))?;
        take(bytes, start.checked_add(skip)?, WORD)
    };
    let one = |nth| u32::try_from(word(nth)?).ok();
    let child = |nth| from.unpack(word(nth)?);
    let mut params = 0;
    let node = match header.wrapping_shr(2) {
        1 => Node::BVar(one(0)?),
        2 => {
            params = one(1)?;
            Node::Sort(LevelId(one(0)?))
        }
        3 => {
            params = one(2)?;
            let (name, levels) = (NameId(one(0)?), one(1)?);
            Node::Const { name, levels }
        }
        4 => Node::Let(child(0)?, child(1)?, child(2)?),
        5 => Node::Nat(one(0)?),
        6 => Node::Str(one(0)?),
        7 => Node::Bytes(one(0)?),
        8 => Node::Proj {
            name: NameId(one(0)?),
            idx: one(1)?,
            value: child(2)?,
        },
        9 => Node::FVar {
            id: one(0)?,
            level: one(1)?,
        },
        _ => return None,
    };
    Some((node, params))
}
