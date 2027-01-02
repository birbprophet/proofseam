use std::borrow::Cow;
use std::fmt;

mod scan;

pub use scan::{
    Cursor, Decimal, after, application, binder, decode_apps_with, digits_in, number_in,
    plain_bytes_end, spelled, word_in,
};
use scan::{short_uint_at, skip_plain};

const MAX_JSON_DEPTH: usize = 64;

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

    #[cfg(test)]
    pub fn fields(&self) -> &[(Cow<'a, str>, JsonValue<'a>)] {
        &self.0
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

    fn parse_short_uint(&mut self) -> Option<u64> {
        let (value, end) = short_uint_at(self.input.as_bytes(), self.pos)?;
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
