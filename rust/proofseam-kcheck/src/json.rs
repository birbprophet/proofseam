use std::borrow::Cow;
use std::fmt;
use std::num::NonZeroU64;

const MAX_JSON_DEPTH: usize = 64;
const ONES: u64 = 0x0101_0101_0101_0101;
const HIGH_BITS: u64 = ONES << 7;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct JsonObject<'a>(Vec<(Cow<'a, str>, JsonValue<'a>)>);

impl<'a> JsonObject<'a> {
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn get(&self, key: &str) -> Option<&JsonValue<'a>> {
        self.0.iter().find_map(|(k, v)| (k == key).then_some(v))
    }

    fn check_duplicates(&mut self) -> Result<(), JsonError> {
        if self.len() > 8 {
            self.0.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            if self
                .0
                .chunk_by(|a, b| a.0 == b.0)
                .any(|group| group.len() > 1)
            {
                return Err(JsonError::new("duplicate key in JSON object"));
            }
        }
        Ok(())
    }
}

const MAX_POOLED_OBJECTS: usize = 64;
const MAX_POOLED_ARRAYS: usize = 64;
const MAX_POOLED_CAP: usize = 1024;

#[derive(Default)]
pub struct JsonBuffers<'a> {
    outer: JsonObject<'a>,
    inner: JsonObject<'a>,
    objects: Vec<JsonObject<'a>>,
    arrays: Vec<Vec<JsonValue<'a>>>,
}

impl<'a> JsonBuffers<'a> {
    fn take_object(&mut self, depth: usize) -> JsonObject<'a> {
        let mut obj = match depth {
            1 if self.outer.0.capacity() > 0 => std::mem::take(&mut self.outer),
            2 if self.inner.0.capacity() > 0 => std::mem::take(&mut self.inner),
            _ => self.objects.pop().unwrap_or_default(),
        };
        obj.0.clear();
        obj
    }

    fn take_array(&mut self) -> Vec<JsonValue<'a>> {
        let mut items = self.arrays.pop().unwrap_or_default();
        items.clear();
        items
    }

    pub fn recycle(&mut self, value: JsonValue<'a>) {
        self.recycle_at(value, 0);
    }

    fn recycle_at(&mut self, value: JsonValue<'a>, depth: usize) {
        if depth > MAX_JSON_DEPTH {
            return;
        }
        let next = depth.saturating_add(1);
        match value {
            JsonValue::Object(mut obj) => {
                while let Some((_, field)) = obj.0.pop() {
                    self.recycle_at(field, next);
                }
                let cap = obj.0.capacity();
                if cap == 0 || cap > MAX_POOLED_CAP {
                    return;
                }
                if depth == 0 && self.outer.0.capacity() == 0 {
                    self.outer = obj;
                } else if depth == 1 && self.inner.0.capacity() == 0 {
                    self.inner = obj;
                } else if self.objects.len() < MAX_POOLED_OBJECTS {
                    self.objects.push(obj);
                }
            }
            JsonValue::Array(mut items) => {
                while let Some(item) = items.pop() {
                    self.recycle_at(item, next);
                }
                let cap = items.capacity();
                if cap > 0 && cap <= MAX_POOLED_CAP && self.arrays.len() < MAX_POOLED_ARRAYS {
                    self.arrays.push(items);
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JsonValue<'a> {
    Null,
    Bool(bool),
    UInt(u64),
    OtherNumber,
    Str(Cow<'a, str>),
    Array(Vec<Self>),
    Object(JsonObject<'a>),
}

impl<'a> JsonValue<'a> {
    pub const fn as_object(&self) -> Option<&JsonObject<'a>> {
        match self {
            Self::Object(map) => Some(map),
            _ => None,
        }
    }

    pub const fn as_array(&self) -> Option<&[Self]> {
        match self {
            Self::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    pub const fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub const fn as_u64(&self) -> Option<u64> {
        match self {
            Self::UInt(n) => Some(*n),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct JsonError {
    pub message: &'static str,
}

impl JsonError {
    const fn new(message: &'static str) -> Self {
        Self { message }
    }
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message)
    }
}

pub fn parse_json<'a>(
    input: &'a str,
    buffers: &mut JsonBuffers<'a>,
) -> Result<JsonValue<'a>, JsonError> {
    let mut parser = Parser {
        input,
        pos: 0,
        buffers,
    };
    let value = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.input.len() {
        parser.buffers.recycle(value);
        return Err(JsonError::new("trailing characters after JSON value"));
    }
    Ok(value)
}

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

fn skip_plain(bytes: &[u8], mut pos: usize) -> usize {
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
const fn digit_ends(digits: u64) -> u64 {
    (digits.wrapping_add(ONES * 0x76) | digits) & HIGH_BITS
}

#[inline]
const fn eight_digits(ones: u64) -> u64 {
    let pairs = ones.wrapping_mul(10 << 8 | 1).wrapping_shr(8) & 0x00ff_00ff_00ff_00ff;
    let quads = pairs.wrapping_mul(100 << 16 | 1).wrapping_shr(16) & 0x0000_ffff_0000_ffff;
    quads.wrapping_mul(10_000 << 32 | 1).wrapping_shr(32)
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

    #[inline]
    pub fn advance(&mut self, value: usize) {
        if self.left == 0 {
            self.carry(value);
        } else {
            self.left = self.left.wrapping_sub(1);
            self.last = self.last.wrapping_add(1 << 40);
        }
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
    fn ends<const N: usize>(&self, window: &[u8; N], at: usize) -> Option<usize> {
        let first = word_in(window, at)?;
        let middle = word_in(window, at.wrapping_add(MIDDLE))?;
        let end = at.wrapping_add(self.len);
        if first != self.first || (middle ^ self.middle) & self.kept != 0 {
            return None;
        }
        (word_in(window, end.wrapping_sub(8))? == self.last).then_some(end)
    }
}

const WINDOW: usize = 72;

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
fn number_in<const N: usize>(window: &[u8; N], at: usize) -> Option<(u32, usize)> {
    let digits = word_in(window, at)? ^ (ONES * 0x30);
    let [first, ..] = digits.to_le_bytes();
    if first.wrapping_sub(1) > 8 {
        return other_number(window, at);
    }
    let Some(marks) = NonZeroU64::new(digit_ends(digits)) else {
        let value = low_half(eight_digits(digits));
        let next = window.get(at.wrapping_add(8))? ^ 0x30;
        return Some(if next > 9 {
            (value, 8)
        } else {
            (value.wrapping_mul(10).wrapping_add(u32::from(next)), 9)
        });
    };
    let end = marks.trailing_zeros();
    let value = eight_digits(digits.wrapping_shl(71_u32.wrapping_sub(end)));
    let width = usize::try_from(end.wrapping_shr(3)).ok()?;
    Some((low_half(value), width))
}

#[inline]
const fn low_half(value: u64) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

#[inline(never)]
fn other_number(window: &[u8], at: usize) -> Option<(u32, usize)> {
    let mut rest = Cursor(window.get(at..)?);
    let value = rest.index_after(b"")?;
    let len = window.len().checked_sub(at)?.checked_sub(rest.0.len())?;
    (len <= 9).then_some((u32::try_from(value).ok()?, len))
}

#[inline]
pub fn application(bytes: &[u8], expected: &Decimal) -> Option<Application> {
    const FUNCTION: u64 = packed(*b"\0\0,\"fn\":");
    let window = bytes.first_chunk::<WINDOW>()?;
    if word_in(window, 0)? != packed(*b"{\"app\":{")
        || word_in(window, 6)? != packed(*b":{\"arg\":")
    {
        return None;
    }
    let (arg, width) = number_in(window, 14)?;
    let at = width.wrapping_add(14);
    if word_in(window, at)?.wrapping_shl(16) != FUNCTION {
        return None;
    }
    let at = at.wrapping_add(6);
    let (function, width) = number_in(window, at)?;
    let len = expected.ends(window, at.wrapping_add(width))?;
    Some(Application { arg, function, len })
}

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
    scan.text(b"default")
        .or_else(|| scan.text(b"implicit"))
        .or_else(|| scan.text(b"instImplicit"))
        .or_else(|| scan.text(b"strictImplicit"))
}

#[inline]
pub fn binder(bytes: &[u8], expected: &Decimal, value: usize) -> Option<Binder> {
    let window = bytes.first_chunk::<BINDER_WINDOW>()?;
    if expected.len == 0 {
        return None;
    }
    let mut scan = Scan { window, at: 0 };
    let (is_forall, id_first) = if window.get(2) == Some(&b'f') {
        scan.text(b"{\"forallE\":{")?;
        (true, false)
    } else {
        scan.text(b"{\"ie\":")?;
        if usize::try_from(scan.number()?).ok()? != value {
            return None;
        }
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

struct Parser<'a, 'b> {
    buffers: &'b mut JsonBuffers<'a>,
    input: &'a str,
    pos: usize,
}

impl<'a> Parser<'a, '_> {
    fn peek(&self) -> Option<u8> {
        self.input.as_bytes().get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos = self.pos.saturating_add(1);
        Some(b)
    }

    fn skip_ws(&mut self) {
        while let Some(b' ' | b'\t' | b'\r' | b'\n') = self.peek() {
            self.pos = self.pos.saturating_add(1);
        }
    }

    fn next_token(&mut self) -> Option<u8> {
        self.skip_ws();
        self.next_byte()
    }

    fn parse_plain_key(&mut self) -> Option<&'a str> {
        let quote = self.pos;
        let start = quote.wrapping_add(1);
        self.pos = start;
        self.pos = skip_plain(self.input.as_bytes(), self.pos);
        let end = self.pos;
        let bytes = self.input.as_bytes();
        if bytes.get(quote) != Some(&b'"') || bytes.get(end..)?.first_chunk() != Some(b"\":") {
            self.pos = quote;
            return None;
        }
        self.pos = end.wrapping_add(2);
        self.input.get(start..end)
    }

    fn parse_key(&mut self) -> Result<Cow<'a, str>, JsonError> {
        self.skip_ws();
        if self.peek() != Some(b'"') {
            return Err(JsonError::new("expected string key in JSON object"));
        }
        let key = self.parse_string()?;
        if self.next_token() != Some(b':') {
            return Err(JsonError::new("expected ':' in JSON object"));
        }
        Ok(key)
    }

    #[inline]
    fn short_uint(bytes: &[u8], pos: usize) -> Option<(u64, usize)> {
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

    fn parse_short_uint(&mut self) -> Option<u64> {
        let (value, end) = Self::short_uint(self.input.as_bytes(), self.pos)?;
        if !matches!(self.input.as_bytes().get(end), Some(b',' | b'}' | b']')) {
            return None;
        }
        self.pos = end;
        Some(value)
    }

    fn expect_bytes(&mut self, expected: &[u8]) -> Result<(), JsonError> {
        for &b in expected {
            if self.next_byte() != Some(b) {
                return Err(JsonError::new("invalid JSON literal"));
            }
        }
        Ok(())
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue<'a>, JsonError> {
        if depth > MAX_JSON_DEPTH {
            return Err(JsonError::new("JSON nesting depth limit exceeded"));
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth.saturating_add(1)),
            Some(b'[') => self.parse_array(depth.saturating_add(1)),
            Some(b'"') => self.parse_string().map(JsonValue::Str),
            Some(b't') => {
                self.expect_bytes(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            Some(b'f') => {
                self.expect_bytes(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            Some(b'n') => {
                self.expect_bytes(b"null")?;
                Ok(JsonValue::Null)
            }
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(_) => Err(JsonError::new("unexpected byte in JSON value")),
            None => Err(JsonError::new("unexpected end of JSON input")),
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue<'a>, JsonError> {
        let _ = self.next_byte();
        self.skip_ws();
        let mut map = self.buffers.take_object(depth);
        match self.parse_object_fields(depth, &mut map) {
            Ok(()) => Ok(JsonValue::Object(map)),
            Err(err) => {
                self.buffers.recycle(JsonValue::Object(map));
                Err(err)
            }
        }
    }

    fn parse_object_fields(
        &mut self,
        depth: usize,
        map: &mut JsonObject<'a>,
    ) -> Result<(), JsonError> {
        if self.peek() == Some(b'}') {
            let _ = self.next_byte();
            return Ok(());
        }
        loop {
            let key = match self.parse_plain_key() {
                Some(key) => Cow::Borrowed(key),
                None => self.parse_key()?,
            };
            let duplicate = map.len() < 8 && map.contains_key(&key);
            let short = (depth <= MAX_JSON_DEPTH)
                .then(|| self.parse_short_uint())
                .flatten();
            if let Some(n) = short {
                map.0.push((key, JsonValue::UInt(n)));
            } else {
                let val = self.parse_value(depth)?;
                map.0.push((key, val));
            }
            if duplicate {
                return Err(JsonError::new("duplicate key in JSON object"));
            }
            match self.next_token() {
                Some(b',') => {}
                Some(b'}') => return map.check_duplicates(),
                _ => return Err(JsonError::new("expected ',' or '}' in JSON object")),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue<'a>, JsonError> {
        let _ = self.next_byte();
        self.skip_ws();
        let mut items = self.buffers.take_array();
        match self.parse_array_items(depth, &mut items) {
            Ok(()) => Ok(JsonValue::Array(items)),
            Err(err) => {
                self.buffers.recycle(JsonValue::Array(items));
                Err(err)
            }
        }
    }

    fn parse_array_items(
        &mut self,
        depth: usize,
        items: &mut Vec<JsonValue<'a>>,
    ) -> Result<(), JsonError> {
        if self.peek() == Some(b']') {
            let _ = self.next_byte();
            return Ok(());
        }
        loop {
            items.push(self.parse_value(depth)?);
            match self.next_token() {
                Some(b',') => {}
                Some(b']') => return Ok(()),
                _ => return Err(JsonError::new("expected ',' or ']' in JSON array")),
            }
        }
    }

    fn parse_string(&mut self) -> Result<Cow<'a, str>, JsonError> {
        if self.next_byte() != Some(b'"') {
            return Err(JsonError::new("expected '\"'"));
        }
        let mut start = self.pos;
        let mut out = String::new();
        loop {
            self.pos = skip_plain(self.input.as_bytes(), self.pos);
            let Some(b) = self.next_byte() else {
                return Err(JsonError::new("unterminated JSON string"));
            };
            match b {
                b'"' | b'\\' => {
                    let chunk = self
                        .input
                        .get(start..self.pos.saturating_sub(1))
                        .ok_or_else(|| JsonError::new("invalid UTF-8 slice"))?;
                    if b == b'"' && out.is_empty() {
                        return Ok(Cow::Borrowed(chunk));
                    }
                    out.push_str(chunk);
                    if b == b'"' {
                        return Ok(Cow::Owned(out));
                    }
                    self.parse_escape(&mut out)?;
                    start = self.pos;
                }
                0..=0x1f => return Err(JsonError::new("unescaped control character in string")),
                _ => {}
            }
        }
    }

    fn parse_escape(&mut self, out: &mut String) -> Result<(), JsonError> {
        let Some(esc) = self.next_byte() else {
            return Err(JsonError::new("unterminated escape sequence"));
        };
        match esc {
            b'"' => out.push('"'),
            b'\\' => out.push('\\'),
            b'/' => out.push('/'),
            b'b' => out.push('\u{0008}'),
            b'f' => out.push('\u{000c}'),
            b'n' => out.push('\n'),
            b'r' => out.push('\r'),
            b't' => out.push('\t'),
            b'u' => {
                let code = self.parse_hex_u16()?;
                if (0xd800..=0xdbff).contains(&code) {
                    if self.next_byte() != Some(b'\\') || self.next_byte() != Some(b'u') {
                        return Err(JsonError::new("missing low surrogate in JSON string"));
                    }
                    let low = self.parse_hex_u16()?;
                    if !(0xdc00..=0xdfff).contains(&low) {
                        return Err(JsonError::new("invalid low surrogate in JSON string"));
                    }
                    let high_bits = u32::from(code.wrapping_sub(0xd800)).wrapping_shl(10);
                    let low_bits = u32::from(low.wrapping_sub(0xdc00));
                    let scalar = 0x1_0000_u32.wrapping_add(high_bits | low_bits);
                    let ch = char::from_u32(scalar)
                        .ok_or_else(|| JsonError::new("invalid unicode scalar"))?;
                    out.push(ch);
                } else if (0xdc00..=0xdfff).contains(&code) {
                    return Err(JsonError::new("unpaired low surrogate in JSON string"));
                } else {
                    let ch = char::from_u32(u32::from(code))
                        .ok_or_else(|| JsonError::new("invalid unicode escape"))?;
                    out.push(ch);
                }
            }
            _ => return Err(JsonError::new("invalid escape character in JSON string")),
        }
        Ok(())
    }

    fn parse_hex_u16(&mut self) -> Result<u16, JsonError> {
        let mut value = 0_u16;
        for _ in 0..4 {
            let b = self
                .next_byte()
                .ok_or_else(|| JsonError::new("truncated unicode escape"))?;
            let nibble = match b {
                b'0'..=b'9' => u16::from(b.wrapping_sub(b'0')),
                b'a'..=b'f' => u16::from(b.wrapping_sub(b'a')).wrapping_add(10),
                b'A'..=b'F' => u16::from(b.wrapping_sub(b'A')).wrapping_add(10),
                _ => return Err(JsonError::new("invalid hex digit in unicode escape")),
            };
            value = value.wrapping_shl(4) | nibble;
        }
        Ok(value)
    }

    fn parse_number(&mut self) -> Result<JsonValue<'a>, JsonError> {
        let start = self.pos;
        let negative = self.peek() == Some(b'-');
        if negative {
            let _ = self.next_byte();
        }
        match self.peek() {
            Some(b'0') => {
                let _ = self.next_byte();
            }
            Some(b'1'..=b'9') => {
                let _ = self.next_byte();
                while let Some(b'0'..=b'9') = self.peek() {
                    let _ = self.next_byte();
                }
            }
            _ => return Err(JsonError::new("invalid JSON number")),
        }
        let mut is_int = !negative;
        if self.peek() == Some(b'.') {
            is_int = false;
            let _ = self.next_byte();
            let mut digits = 0_usize;
            while let Some(b'0'..=b'9') = self.peek() {
                let _ = self.next_byte();
                digits = digits.saturating_add(1);
            }
            if digits == 0 {
                return Err(JsonError::new("invalid fractional part in JSON number"));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_int = false;
            let _ = self.next_byte();
            if matches!(self.peek(), Some(b'+' | b'-')) {
                let _ = self.next_byte();
            }
            let mut digits = 0_usize;
            while let Some(b'0'..=b'9') = self.peek() {
                let _ = self.next_byte();
                digits = digits.saturating_add(1);
            }
            if digits == 0 {
                return Err(JsonError::new("invalid exponent in JSON number"));
            }
        }
        if !is_int {
            return Ok(JsonValue::OtherNumber);
        }
        let text = self
            .input
            .get(start..self.pos)
            .ok_or_else(|| JsonError::new("invalid JSON number slice"))?;
        text.parse::<u64>()
            .map_or(Ok(JsonValue::OtherNumber), |n| Ok(JsonValue::UInt(n)))
    }
}

#[cfg(test)]
pub mod model;
