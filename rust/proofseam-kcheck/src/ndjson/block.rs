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
            while let Some((pair, name, len)) = self.next_pair(at, &expected, id) {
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

    #[inline]
    fn next_pair(
        &self,
        at: usize,
        expected: &Decimal,
        id: usize,
    ) -> Option<([u32; 2], usize, usize)> {
        let rest = self.bytes.get(at..)?;
        if let Some(found) = application(rest, expected) {
            let (left, right) = (found.function, found.arg);
            let known = below(left.max(right), id) && left < BINDER;
            return known.then_some(([left, right], 0, found.len));
        }
        let found = binder(rest, expected, id)?;
        if !below(found.ty.max(found.body), id) || found.ty.max(found.body) >= BINDER {
            return None;
        }
        let forall = if found.is_forall { BINDER } else { 0 };
        let pair = [found.ty | BINDER, found.body | forall];
        let name = usize::try_from(found.name).ok()?.checked_add(1)?;
        Some((pair, name, found.len))
    }
}

#[inline]
fn below(child: u32, id: usize) -> bool {
    usize::try_from(child).is_ok_and(|child| child < id)
}
