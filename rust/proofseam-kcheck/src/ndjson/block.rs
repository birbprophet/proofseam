use std::io;
use std::ops::Range;

use proofseam_kcheck_core::nbe::{Binding, Records};

use super::pipeline::{direct::decode_packed_run, starts_run};
use crate::json::{Decimal, binder, decode_apps_with};

const BINDER: u32 = 1 << 31;
const ONES: u64 = 0x0101_0101_0101_0101;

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

fn binding(bytes: &[u8], expected: &Decimal, id: usize) -> Option<([u32; 2], usize, usize)> {
    let found = binder(bytes, expected, id)?;
    let limit = u32::try_from(id).map_or(BINDER, |n| n.min(BINDER));
    let name = usize::try_from(found.name).ok()?.checked_add(1)?;
    if found.ty.max(found.body) >= limit {
        return None;
    }
    let forall = if found.is_forall { BINDER } else { 0 };
    Some(([found.ty | BINDER, found.body | forall], name, found.len))
}

#[inline]
fn line_len(bytes: &[u8]) -> usize {
    let (words, tail) = bytes.as_chunks::<8>();
    let mut at = 0_usize;
    for word in words {
        let found = u64::from_le_bytes(*word) ^ (ONES * 0x0a);
        let marks = found.wrapping_sub(ONES) & !found & (ONES << 7);
        if marks != 0 {
            let before = usize::try_from(marks.trailing_zeros().wrapping_shr(3)).unwrap_or(0);
            return at.wrapping_add(before).wrapping_add(1);
        }
        at = at.wrapping_add(8);
    }
    let found = tail.iter().position(|&b| b == b'\n');
    at.wrapping_add(found.map_or(tail.len(), |before| before.wrapping_add(1)))
}

#[inline]
fn is_numbered(line: &[u8]) -> bool {
    match line.get(2) {
        Some(b'a') => line.starts_with(b"{\"app\""),
        Some(b'i') => line.starts_with(b"{\"ie\":"),
        Some(b'f') => line.starts_with(b"{\"forallE\""),
        Some(b'c') => line.starts_with(b"{\"const\""),
        Some(b'b') => line.starts_with(b"{\"bvar\"") || line.starts_with(b"{\"byteArrayVal\""),
        Some(b's') => line.starts_with(b"{\"sort\"") || line.starts_with(b"{\"strVal\""),
        Some(b'l') => line.starts_with(b"{\"letE\""),
        Some(b'p') => line.starts_with(b"{\"proj\""),
        Some(b'n') => line.starts_with(b"{\"natVal\""),
        Some(b'm') => line.starts_with(b"{\"mdata\""),
        _ => false,
    }
}

#[derive(Default)]
struct Expected {
    id: usize,
    text: Decimal,
}

impl Expected {
    fn at(&mut self, id: usize) -> &mut Decimal {
        if self.id != id || id == 0 {
            *self = Self {
                id,
                text: Decimal::new(id),
            };
        }
        &mut self.text
    }

    fn advance(&mut self, id: usize) {
        self.id = id;
        self.text.advance(id);
    }
}

impl Block {
    pub fn decode(&mut self) {
        self.pieces.clear();
        self.nodes.clear();
        let (mut at, mut id, mut expected) = (0_usize, 0_usize, Expected::default());
        let mut seeded = false;
        while at < self.bytes.len() {
            let start = at;
            let first = id;
            let from = self.nodes.len();
            let mut names = 0;
            while seeded
                && let Some(rest) = self.bytes.get(at..)
                && starts_run(rest)
            {
                let used = decode_packed_run(rest, &mut id, &mut names, &mut self.nodes);
                if used != 0 {
                    at = at.wrapping_add(used);
                    continue;
                }
                let text = expected.at(id);
                if rest.get(2) == Some(&b'a') {
                    let mut limit = u32::try_from(id).map_or(BINDER, |n| n.min(BINDER));
                    let (used, added) =
                        decode_apps_with(rest, text, &mut id, &mut limit, usize::MAX, |pair| {
                            self.nodes.push(pair);
                        });
                    expected.id = id;
                    if added == 0 {
                        break;
                    }
                    at = at.wrapping_add(used);
                    continue;
                }
                let Some((pair, name, len)) = binding(rest, text, id) else {
                    break;
                };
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
            let len = line_len(rest).max(1);
            let line = rest.get(..len).unwrap_or(rest);
            if is_numbered(line) {
                if let Some(found) = line_id(line)
                    && (!seeded || found != id)
                {
                    seeded = true;
                    id = found;
                    continue;
                }
                id = id.wrapping_add(1);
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

#[cfg(test)]
mod tests {
    use super::line_len;
    use crate::json::model::Generator;

    #[test]
    fn line_lengths_match_a_byte_scan() {
        let mut generator = Generator(731);
        let near = [
            0x0a, 0x0b, 0x09, 0x8a, 0xf5, 0, 0xff, b'x', b'{', b'}', 0x0b, 0x8a,
        ];
        for _ in 0..40_000 {
            let bytes: Vec<u8> = (0..generator.below(40))
                .map(|_| {
                    let at = generator.below(near.len());
                    near.get(at).copied().unwrap_or(b'x')
                })
                .collect();
            let wanted = bytes.iter().position(|&b| b == b'\n');
            let wanted = wanted.map_or(bytes.len(), |at| at.saturating_add(1));
            assert_eq!(line_len(&bytes), wanted, "{bytes:?}");
        }
    }
}
