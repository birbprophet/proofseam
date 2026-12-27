const ONES: u64 = 0x0101_0101_0101_0101;
const HIGH_BITS: u64 = ONES << 7;

#[inline]
fn leading_bytes(marks: u64) -> usize {
    usize::try_from(marks.trailing_zeros().wrapping_shr(3)).unwrap_or(0)
}

fn plain_bytes(word: u64) -> usize {
    let quote = word ^ (ONES * 0x22);
    let escape = word ^ (ONES * 0x5c);
    let marks = (quote.wrapping_sub(ONES) & !quote)
        | (escape.wrapping_sub(ONES) & !escape)
        | (word.wrapping_sub(ONES * 0x20) & !word);
    leading_bytes(marks & HIGH_BITS)
}

#[inline]
fn word_at(bytes: &[u8], pos: usize) -> Option<u64> {
    let rest = bytes.get(pos..)?;
    if let Some(word) = rest.first_chunk() {
        return Some(u64::from_le_bytes(*word));
    }
    let missing = 8_usize.wrapping_sub(rest.len()).wrapping_shl(3);
    u64::from_le_bytes(*bytes.last_chunk()?).checked_shr(u32::try_from(missing).ok()?)
}

pub fn skip_plain(bytes: &[u8], mut pos: usize) -> usize {
    while let Some(word) = word_at(bytes, pos) {
        let plain = plain_bytes(word);
        pos = pos.wrapping_add(plain);
        if plain < 8 {
            break;
        }
    }
    pos
}

#[inline]
pub fn plain_bytes_end(bytes: &[u8]) -> usize {
    skip_plain(bytes, 0)
}

#[inline]
pub const fn digit_ends(digits: u64) -> u64 {
    (digits.wrapping_add(ONES * 0x76) | digits) & HIGH_BITS
}

#[inline]
pub const fn eight_digits(ones: u64) -> u64 {
    let pairs = ones.wrapping_mul(10 << 8 | 1).wrapping_shr(8) & 0x00ff_00ff_00ff_00ff;
    let quads = pairs.wrapping_mul(100 << 16 | 1).wrapping_shr(16) & 0x0000_ffff_0000_ffff;
    quads.wrapping_mul(10_000 << 32 | 1).wrapping_shr(32)
}

#[inline]
pub fn short_uint_at(bytes: &[u8], pos: usize) -> Option<(u64, usize)> {
    let digits = word_at(bytes, pos)? ^ (ONES * 0x30);
    let marks = digit_ends(digits);
    let count = leading_bytes(marks);
    if count == 0 || digits.trailing_zeros() >= 8 && count != 1 {
        return None;
    }
    let mut end = pos.wrapping_add(count);
    let unused = (marks.trailing_zeros() & !7).wrapping_neg();
    let mut value = eight_digits(digits.wrapping_shl(unused));
    if marks == 0 {
        while let Some(b @ b'0'..=b'9') = bytes.get(end) {
            value = value.checked_mul(10)?.checked_add(u64::from(b & 0xf))?;
            end = end.wrapping_add(1);
        }
    }
    Some((value, end))
}

pub struct Cursor<'a>(pub &'a [u8]);

impl<'a> Cursor<'a> {
    pub fn plain_string(&mut self) -> Option<&'a str> {
        self.skip(b"\"")?;
        let end = skip_plain(self.0, 0);
        let (text, rest) = self.0.split_at_checked(end)?;
        self.0 = rest;
        self.skip(b"\"")?;
        std::str::from_utf8(text).ok()
    }

    #[inline]
    pub fn skip<const N: usize>(&mut self, expected: &[u8; N]) -> Option<()> {
        let (found, rest) = self.0.split_first_chunk()?;
        (found == expected).then(|| self.0 = rest)
    }

    #[inline]
    pub fn index_after<const N: usize>(&mut self, prefix: &[u8; N]) -> Option<usize> {
        self.skip(prefix)?;
        let Some(word) = self.0.first_chunk() else {
            return self.short_index();
        };
        let digits = u64::from_le_bytes(*word) ^ (ONES * 0x30);
        let marks = digit_ends(digits);
        if marks == 0 {
            return self.long_index(digits);
        }
        let count = leading_bytes(marks);
        if count == 0 || digits.trailing_zeros() >= 8 && count != 1 {
            return None;
        }
        self.0 = self.0.get(count..)?;
        let unused = (marks.trailing_zeros() & !7).wrapping_neg();
        usize::try_from(eight_digits(digits.wrapping_shl(unused))).ok()
    }

    #[cold]
    #[inline(never)]
    fn short_index(&mut self) -> Option<usize> {
        let count = self.0.iter().position(|b| !b.is_ascii_digit())?;
        let (digits, rest) = self.0.split_at_checked(count)?;
        let (&first, _) = digits.split_first()?;
        if first == b'0' && count != 1 {
            return None;
        }
        self.0 = rest;
        digits.iter().try_fold(0_usize, |value, &b| {
            value.checked_mul(10)?.checked_add(usize::from(b & 0xf))
        })
    }

    #[inline]
    fn long_index(&mut self, digits: u64) -> Option<usize> {
        if digits.trailing_zeros() >= 8 {
            return None;
        }
        let mut value = eight_digits(digits);
        let mut rest = self.0.get(8..)?;
        while let [b @ b'0'..=b'9', tail @ ..] = rest {
            value = value.checked_mul(10)?.checked_add(u64::from(b & 0xf))?;
            rest = tail;
        }
        self.0 = rest;
        usize::try_from(value).ok()
    }
}

const END: usize = 7;
const KEY: usize = 24;
const MIDDLE: usize = 4;
const MAX_DECIMAL: usize = 10;

#[derive(Clone, Copy, Debug, Default)]
pub struct Decimal {
    key: [u8; KEY],
    len: usize,
    first: u64,
    middle: u64,
    kept: u64,
    last: u64,
    left: u8,
}

impl Decimal {
    pub fn new(value: usize) -> Self {
        let Ok(mut current) = u64::try_from(value) else {
            return Self::default();
        };
        if current >= 10_000_000_000 {
            return Self::default();
        }
        let mut digits = [0_u8; MAX_DECIMAL];
        let mut start = MAX_DECIMAL;
        loop {
            let (Some(next), Some(digit)) = (current.checked_div(10), current.checked_rem(10))
            else {
                return Self::default();
            };
            start = start.wrapping_sub(1);
            if let Some(slot) = digits.get_mut(start) {
                *slot = b'0'.wrapping_add(u8::try_from(digit).unwrap_or(0));
            }
            current = next;
            if current == 0 {
                break;
            }
        }
        let Some(written) = digits.get(start..) else {
            return Self::default();
        };
        let len = END.wrapping_add(written.len()).wrapping_add(2);
        let mut key = [0_u8; KEY];
        let Some((prefix, rest)) = key.split_at_mut_checked(END) else {
            return Self::default();
        };
        let Some((middle, rest)) = rest.split_at_mut_checked(written.len()) else {
            return Self::default();
        };
        let Some((suffix, _)) = rest.split_at_mut_checked(2) else {
            return Self::default();
        };
        prefix.copy_from_slice(b"},\"ie\":");
        middle.copy_from_slice(written);
        suffix.copy_from_slice(b"}\n");
        let mut made = Self {
            key,
            len,
            ..Self::default()
        };
        made.settle();
        made
    }

    fn word(&self, at: usize) -> u64 {
        self.key
            .get(at..)
            .and_then(<[u8]>::first_chunk)
            .map_or(0, |chunk| u64::from_le_bytes(*chunk))
    }

    fn settle(&mut self) {
        let last = self.len.wrapping_sub(3);
        let kept = u32::try_from(last.wrapping_sub(MIDDLE)).unwrap_or(8);
        self.kept = 1_u64
            .checked_shl(kept.wrapping_shl(3))
            .unwrap_or(0)
            .wrapping_sub(1);
        self.first = self.word(0);
        self.middle = self.word(MIDDLE) & self.kept;
        self.last = self.word(self.len.wrapping_sub(8));
        let digit = self.key.get(last).copied().unwrap_or(b'9');
        self.left = if last == END {
            0
        } else {
            b'9'.wrapping_sub(digit)
        };
    }

    #[cfg(test)]
    pub const fn snapshot(&self) -> (usize, u64, u64, u64, u64, u8) {
        (
            self.len,
            self.first,
            self.middle,
            self.kept,
            self.last,
            self.left,
        )
    }

    #[inline]
    pub fn advance(&mut self, value: usize) {
        if self.left != 0 {
            self.left = self.left.wrapping_sub(1);
            self.last = self.last.wrapping_add(1 << 40);
        } else {
            self.carry_fast(value);
        }
    }

    #[cold]
    #[inline(never)]
    fn carry_fast(&mut self, value: usize) {
        if self.len >= 16 {
            let tens_at = self.len.wrapping_sub(4);
            let tens = u8::try_from(self.last.wrapping_shr(32) & 0xff).unwrap_or(b'9');
            if tens < b'9' {
                self.left = 9;
                self.last = self
                    .last
                    .wrapping_sub(9_u64 << 40)
                    .wrapping_add(1_u64 << 32);
                if let Some(slot) = self.key.get_mut(tens_at) {
                    *slot = tens.wrapping_add(1);
                }
                return;
            }
            if self.len >= 17 {
                let hundreds_at = self.len.wrapping_sub(5);
                let hundreds = u8::try_from(self.last.wrapping_shr(24) & 0xff).unwrap_or(b'9');
                if hundreds < b'9' {
                    self.left = 9;
                    self.last = self
                        .last
                        .wrapping_sub((9_u64 << 40) | (9_u64 << 32))
                        .wrapping_add(1_u64 << 24);
                    if let Some(pair) = self.key.get_mut(hundreds_at..=tens_at) {
                        pair.copy_from_slice(&[hundreds.wrapping_add(1), b'0']);
                    }
                    return;
                }
            }
        }
        self.carry(value);
    }

    #[inline(never)]
    fn carry(&mut self, value: usize) {
        let digits = self.key.get_mut(END..self.len.wrapping_sub(2));
        if let Some([digits @ .., last]) = digits
            && !digits.is_empty()
        {
            *last = b'0';
            for digit in digits.iter_mut().rev() {
                if *digit != b'9' {
                    *digit = digit.wrapping_add(1);
                    self.settle();
                    return;
                }
                *digit = b'0';
            }
        }
        *self = Self::new(value);
    }

    #[inline]
    pub fn ends<const N: usize>(&self, window: &[u8; N], at: usize) -> Option<usize> {
        let first = word_in(window, at)?;
        let middle = word_in(window, at.wrapping_add(MIDDLE))?;
        let end = at.wrapping_add(self.len);
        let last = word_in(window, end.wrapping_sub(8))?;
        let diff = (first ^ self.first) | ((middle ^ self.middle) & self.kept) | (last ^ self.last);
        (diff == 0).then_some(end)
    }

    #[inline]
    pub fn matches_ie_prefix(&self, bytes: &[u8]) -> Option<usize> {
        let len = self.len;
        if len < END.saturating_add(3) {
            return None;
        }
        let digit_count = len.saturating_sub(END.saturating_add(2));
        let prefix = b"{\"ie\":";
        let total = prefix.len().wrapping_add(digit_count);
        let slice = bytes.get(..total)?;
        let (head, rest) = slice.split_at_checked(prefix.len())?;
        let (&last, init) = rest.split_last()?;
        let [_, _, _, _, _, unit, _, _] = self.last.to_le_bytes();
        let kept_init = self.key.get(END..len.saturating_sub(3))?;
        (head == prefix && init == kept_init && last == unit).then_some(total)
    }
}

const WINDOW: usize = 72;

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Application {
    pub arg: u32,
    pub function: u32,
    pub len: usize,
}

const fn packed(text: [u8; 8]) -> u64 {
    u64::from_le_bytes(text)
}

#[inline]
fn word_in<const N: usize>(window: &[u8; N], at: usize) -> Option<u64> {
    let chunk = window.get(at..)?.first_chunk()?;
    Some(u64::from_le_bytes(*chunk))
}

#[inline]
pub fn number_in<const N: usize>(window: &[u8; N], at: usize) -> Option<(u32, usize)> {
    let digits = word_in(window, at)? ^ (ONES * 0x30);
    let marks = digit_ends(digits);
    let tz = marks.trailing_zeros();
    let width = usize::try_from(tz.wrapping_shr(3)).ok()?;
    if width == 0 || (digits.trailing_zeros() >= 8 && width != 1) {
        return None;
    }
    let shift = 64_u32.wrapping_sub(tz & !7);
    let mut value = low_half(eight_digits(digits.wrapping_shl(shift)));
    let mut len = width;
    if marks == 0 {
        let next = window.get(at.wrapping_add(8))? ^ 0x30;
        if next <= 9 {
            value = value.wrapping_mul(10).wrapping_add(u32::from(next));
            len = 9;
        }
    }
    Some((value, len))
}

#[inline]
const fn low_half(value: u64) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

#[inline]
pub fn app_pair(bytes: &[u8], expected: &Decimal) -> (u64, usize) {
    const FUNCTION: u64 = packed(*b"\0\0,\"fn\":");
    let Some(window) = bytes.first_chunk::<WINDOW>() else {
        return (0, 0);
    };
    let (Some(w0), Some(w6)) = (word_in(window, 0), word_in(window, 6)) else {
        return (0, 0);
    };
    let head = (w0 ^ packed(*b"{\"app\":{")) | (w6 ^ packed(*b":{\"arg\":"));
    if head != 0 {
        return (0, 0);
    }
    let Some((arg, width)) = number_in(window, 14) else {
        return (0, 0);
    };
    let at = width.wrapping_add(14);
    let Some(fn_word) = word_in(window, at) else {
        return (0, 0);
    };
    if fn_word.wrapping_shl(16) != FUNCTION {
        return (0, 0);
    }
    let at = at.wrapping_add(6);
    let Some((function, width)) = number_in(window, at) else {
        return (0, 0);
    };
    let Some(len) = expected.ends(window, at.wrapping_add(width)) else {
        return (0, 0);
    };
    ((u64::from(function) << 32) | u64::from(arg), len)
}

#[inline]
pub fn decode_apps_with(
    bytes: &[u8],
    expected: &mut Decimal,
    id: &mut usize,
    limit: &mut u32,
    max_count: usize,
    mut emit: impl FnMut([u32; 2]),
) -> (usize, usize) {
    const HEAD0: u64 = packed(*b"{\"app\":{");
    const HEAD6: u64 = packed(*b":{\"arg\":");
    const FUNCTION: u64 = packed(*b"\0\0,\"fn\":");
    const BINDER: u32 = 1 << 31;
    let mut rest = bytes;
    let mut count = 0_usize;
    let mut cur_id = *id;
    let mut cur_limit = *limit;
    let mut d_len = expected.len;
    if !(10..=20).contains(&d_len) {
        return (0, 0);
    }
    let mut d_last = expected.last;
    let mut d_left = expected.left;
    while count < max_count {
        let Some(window) = rest.first_chunk::<WINDOW>() else {
            break;
        };
        let (Some(w0), Some(w6)) = (word_in(window, 0), word_in(window, 6)) else {
            break;
        };
        if ((w0 ^ HEAD0) | (w6 ^ HEAD6)) != 0 {
            break;
        }
        let Some((arg, arg_w)) = number_in(window, 14) else {
            break;
        };
        let at = arg_w.wrapping_add(14);
        let Some(fn_word) = word_in(window, at) else {
            break;
        };
        if fn_word.wrapping_shl(16) != FUNCTION {
            break;
        }
        let at = at.wrapping_add(6);
        let Some((function, fn_w)) = number_in(window, at) else {
            break;
        };
        if function.max(arg) >= cur_limit {
            break;
        }
        let ie_at = at.wrapping_add(fn_w);
        let end = ie_at.wrapping_add(d_len);
        let (Some(ef), Some(em), Some(el)) = (
            word_in(window, ie_at),
            word_in(window, ie_at.wrapping_add(MIDDLE)),
            word_in(window, end.wrapping_sub(8)),
        ) else {
            break;
        };
        if ((ef ^ expected.first) | ((em ^ expected.middle) & expected.kept) | (el ^ d_last)) != 0 {
            break;
        }
        emit([function, arg]);
        count = count.wrapping_add(1);
        rest = rest.get(end..).unwrap_or_default();
        cur_id = cur_id.wrapping_add(1);
        cur_limit = cur_limit.saturating_add(1).min(BINDER);
        if d_left != 0 {
            d_left = d_left.wrapping_sub(1);
            d_last = d_last.wrapping_add(1 << 40);
        } else {
            expected.last = d_last;
            expected.left = 0;
            expected.carry_fast(cur_id);
            d_len = expected.len;
            d_last = expected.last;
            d_left = expected.left;
            if !(10..=20).contains(&d_len) {
                break;
            }
        }
    }
    expected.last = d_last;
    expected.left = d_left;
    *id = cur_id;
    *limit = cur_limit;
    (bytes.len().wrapping_sub(rest.len()), count)
}

#[cfg(test)]
#[inline]
pub fn application(bytes: &[u8], expected: &Decimal) -> Option<Application> {
    let (packed_pair, len) = app_pair(bytes, expected);
    if len == 0 {
        return None;
    }
    let [a0, a1, a2, a3, f0, f1, f2, f3] = packed_pair.to_le_bytes();
    Some(Application {
        arg: u32::from_le_bytes([a0, a1, a2, a3]),
        function: u32::from_le_bytes([f0, f1, f2, f3]),
        len,
    })
}

#[cfg(test)]
mod apps_test;

const BINDER_WINDOW: usize = 160;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Binder {
    pub is_forall: bool,
    pub body: u32,
    pub name: u32,
    pub ty: u32,
    pub len: usize,
}

struct Scan<'a> {
    window: &'a [u8; BINDER_WINDOW],
    at: usize,
}

impl Scan<'_> {
    #[inline]
    fn text<const N: usize>(&mut self, expected: &[u8; N]) -> Option<()> {
        let found = self.window.get(self.at..)?.first_chunk::<N>()?;
        if found != expected {
            return None;
        }
        self.at = self.at.wrapping_add(N);
        Some(())
    }

    #[inline]
    fn number(&mut self) -> Option<u32> {
        let (value, width) = number_in(self.window, self.at)?;
        self.at = self.at.wrapping_add(width);
        Some(value)
    }
}

#[inline]
fn skip_binder_info(scan: &mut Scan<'_>) -> Option<()> {
    match scan.window.get(scan.at)? {
        b'd' => scan.text(b"default"),
        b's' => scan.text(b"strictImplicit"),
        b'i' => match scan.window.get(scan.at.wrapping_add(1))? {
            b'm' => scan.text(b"implicit"),
            b'n' => scan.text(b"instImplicit"),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
pub fn binder_at_window(window: &[u8; BINDER_WINDOW], expected: &Decimal) -> Option<Binder> {
    if expected.len == 0 {
        return None;
    }
    let mut scan = Scan { window, at: 0 };
    let (is_forall, id_first) = if window.get(2) == Some(&b'f') {
        scan.text(b"{\"forallE\":{")?;
        (true, false)
    } else {
        scan.at = expected.matches_ie_prefix(window)?;
        let is_forall = if scan.text(b",\"lam\":{").is_some() {
            false
        } else {
            scan.text(b",\"forallE\":{")?;
            true
        };
        (is_forall, true)
    };
    let (body, name, ty) = if scan.text(b"\"binderInfo\":\"").is_some() {
        skip_binder_info(&mut scan)?;
        scan.text(b"\",\"body\":")?;
        let body = scan.number()?;
        scan.text(b",\"name\":")?;
        let name = scan.number()?;
        scan.text(b",\"type\":")?;
        let ty = scan.number()?;
        (body, name, ty)
    } else {
        scan.text(b"\"name\":")?;
        let name = scan.number()?;
        scan.text(b",\"type\":")?;
        let ty = scan.number()?;
        scan.text(b",\"body\":")?;
        let body = scan.number()?;
        scan.text(b",\"binderInfo\":\"")?;
        skip_binder_info(&mut scan)?;
        scan.text(b"\"")?;
        (body, name, ty)
    };
    if id_first {
        scan.text(b"}}\n")?;
    } else {
        scan.at = expected.ends(window, scan.at)?;
    }
    Some(Binder {
        is_forall,
        body,
        name,
        ty,
        len: scan.at,
    })
}

#[inline]
pub fn binder(bytes: &[u8], expected: &Decimal, _value: usize) -> Option<Binder> {
    let window = bytes.first_chunk::<BINDER_WINDOW>()?;
    binder_at_window(window, expected)
}
