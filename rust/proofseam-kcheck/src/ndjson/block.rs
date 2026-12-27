use std::io::{self, BufRead};
use std::ops::Range;

use proofseam_kcheck_core::nbe::{Binding, Records};

use crate::json::{Decimal, application, binder};

const BINDER: u32 = 1 << 31;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Run {
    pub first: usize,
    pub names: usize,
    pub nodes: Range<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Piece {
    pub run: Option<Run>,
    pub bytes: Range<usize>,
}

#[derive(Debug, Default)]
pub struct Block {
    pub seq: usize,
    pub bytes: Vec<u8>,
    pub pieces: Vec<Piece>,
    pub nodes: Vec<[u32; 2]>,
    pub fault: Option<io::Error>,
}

pub struct Decoded<'a> {
    pub nodes: std::slice::Iter<'a, [u32; 2]>,
}

impl Records for Decoded<'_> {
    #[inline]
    fn application(&mut self, _: usize) -> Option<(u32, u32)> {
        let &[[left, right], ..] = self.nodes.as_slice() else {
            return None;
        };
        if left & BINDER != 0 {
            return None;
        }
        self.nodes.next();
        Some((left, right))
    }

    #[inline]
    fn binding(&mut self, _: usize) -> Option<Binding> {
        let &[left, right] = self.nodes.next()?;
        Some(Binding {
            is_forall: right & BINDER != 0,
            ty: left & !BINDER,
            body: right & !BINDER,
        })
    }

    #[inline]
    fn ahead(&self, most: usize) -> &[[u32; 2]] {
        let rest = self.nodes.as_slice();
        rest.get(..most).unwrap_or(rest)
    }
}

fn line_id(line: &[u8]) -> Option<usize> {
    let rest = line
        .strip_prefix(b"{\"ie\":")
        .or_else(|| line.get(line.iter().rposition(|&b| b == b':')?.checked_add(1)?..))?;
    let digits = rest.iter().take_while(|b| b.is_ascii_digit());
    digits.take(10).try_fold(0_usize, |value, b| {
        value
            .checked_mul(10)?
            .checked_add(usize::from(b.wrapping_sub(b'0')))
    })
}

#[inline]
fn next_pair(
    bytes: &[u8],
    at: usize,
    expected: &Decimal,
    id: usize,
    names: usize,
) -> Option<([u32; 2], usize, usize)> {
    let rest = bytes.get(at..)?;
    match rest.get(2)? {
        b'a' => {
            let found = application(rest, expected)?;
            let (left, right) = (found.function, found.arg);
            let limit = u32::try_from(id).map_or(BINDER, |n| n.min(BINDER));
            (left.max(right) < limit).then_some(([left, right], 0, found.len))
        }
        b'f' | b'i' => {
            let found = binder(rest, expected, id)?;
            let limit = u32::try_from(id).map_or(BINDER, |n| n.min(BINDER));
            let name = usize::try_from(found.name).ok()?.checked_add(1)?;
            if found.ty.max(found.body) >= limit || name > names {
                return None;
            }
            let forall = if found.is_forall { BINDER } else { 0 };
            let pair = [found.ty | BINDER, found.body | forall];
            Some((pair, name, found.len))
        }
        _ => None,
    }
}

pub fn decode_run(
    bytes: &[u8],
    first: usize,
    names: usize,
    expected: &mut Decimal,
    out: &mut [[u32; 2]],
) -> (usize, usize) {
    let mut at = 0_usize;
    let mut id = first;
    let mut count = 0_usize;
    let mut next_expected = *expected;
    for slot in out {
        let Some(rest) = bytes.get(at..) else {
            break;
        };
        if rest.get(2) == Some(&b'a') {
            let Some(found) = application(rest, &next_expected) else {
                break;
            };
            let limit = u32::try_from(id).map_or(BINDER, |n| n.min(BINDER));
            if found.function.max(found.arg) >= limit {
                break;
            }
            *slot = [found.function, found.arg];
            count = count.wrapping_add(1);
            at = at.wrapping_add(found.len);
            id = id.wrapping_add(1);
            next_expected.advance(id);
            continue;
        }
        let Some((pair, _, len)) = next_pair(bytes, at, &next_expected, id, names) else {
            break;
        };
        *slot = pair;
        count = count.wrapping_add(1);
        at = at.wrapping_add(len);
        id = id.wrapping_add(1);
        next_expected.advance(id);
    }
    *expected = next_expected;
    (at, count)
}

impl Block {
    pub fn decode(&mut self) {
        self.pieces.clear();
        self.nodes.clear();
        let (mut at, mut id, mut expected) = (0_usize, 0_usize, Decimal::default());
        while at < self.bytes.len() {
            let start = at;
            let first = id;
            let from = self.nodes.len();
            let mut names = 0;
            while let Some((pair, name, len)) =
                next_pair(&self.bytes, at, &expected, id, usize::MAX)
            {
                names = names.max(name);
                self.nodes.push(pair);
                at = at.wrapping_add(len);
                id = id.wrapping_add(1);
                expected.advance(id);
            }
            if at > start {
                self.pieces.push(Piece {
                    run: Some(Run {
                        first,
                        names,
                        nodes: from..self.nodes.len(),
                    }),
                    bytes: start..at,
                });
                continue;
            }
            let rest = self.bytes.get(at..).unwrap_or_default();
            let mut after = rest;
            let len = after.skip_until(b'\n').unwrap_or(0).max(1);
            let line = rest.get(..len).unwrap_or(rest);
            let numbered = [
                &b"{\"app\""[..],
                b"{\"ie\":",
                b"{\"forallE\"",
                b"{\"const\"",
            ]
            .iter()
            .any(|kind| line.starts_with(kind));
            if numbered {
                if let Some(found) = line_id(line)
                    && found != id
                {
                    id = found;
                    expected = Decimal::new(found);
                    continue;
                }
                id = id.wrapping_add(1);
                expected.advance(id);
            }
            at = at.wrapping_add(len);
            match self.pieces.last_mut() {
                Some(Piece { run: None, bytes }) => bytes.end = at,
                _ => self.pieces.push(Piece {
                    run: None,
                    bytes: start..at,
                }),
            }
        }
    }
}
