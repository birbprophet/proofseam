use std::collections::BTreeMap;
use std::fmt;

const MAX_JSON_DEPTH: usize = 64;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    UInt(u64),
    OtherNumber,
    Str(String),
    Array(Vec<Self>),
    Object(BTreeMap<String, Self>),
}

impl JsonValue {
    pub const fn as_object(&self) -> Option<&BTreeMap<String, Self>> {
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

    pub const fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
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
    pub message: String,
}

impl JsonError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

pub fn parse_json(input: &str) -> Result<JsonValue, JsonError> {
    let mut parser = Parser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    parser.skip_ws();
    let value = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(JsonError::new("trailing characters after JSON value"));
    }
    Ok(value)
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos = self.pos.saturating_add(1);
        Some(b)
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos = self.pos.saturating_add(1);
            } else {
                break;
            }
        }
    }

    fn expect_bytes(&mut self, expected: &[u8]) -> Result<(), JsonError> {
        for &b in expected {
            if self.next_byte() != Some(b) {
                return Err(JsonError::new("invalid JSON literal"));
            }
        }
        Ok(())
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, JsonError> {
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

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, JsonError> {
        let _ = self.next_byte();
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            let _ = self.next_byte();
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(JsonError::new("expected string key in JSON object"));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.next_byte() != Some(b':') {
                return Err(JsonError::new("expected ':' in JSON object"));
            }
            let val = self.parse_value(depth)?;
            if map.insert(key, val).is_some() {
                return Err(JsonError::new("duplicate key in JSON object"));
            }
            self.skip_ws();
            match self.next_byte() {
                Some(b',') => {}
                Some(b'}') => return Ok(JsonValue::Object(map)),
                _ => return Err(JsonError::new("expected ',' or '}' in JSON object")),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, JsonError> {
        let _ = self.next_byte();
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            let _ = self.next_byte();
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.next_byte() {
                Some(b',') => {}
                Some(b']') => return Ok(JsonValue::Array(items)),
                _ => return Err(JsonError::new("expected ',' or ']' in JSON array")),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, JsonError> {
        if self.next_byte() != Some(b'"') {
            return Err(JsonError::new("expected '\"'"));
        }
        let mut out = String::new();
        while let Some(b) = self.next_byte() {
            match b {
                b'"' => return Ok(out),
                b'\\' => self.parse_escape(&mut out)?,
                0..=0x1f => return Err(JsonError::new("unescaped control character in string")),
                _ if b.is_ascii() => out.push(char::from(b)),
                _ => {
                    let start = self.pos.saturating_sub(1);
                    let rest = self
                        .bytes
                        .get(start..)
                        .ok_or_else(|| JsonError::new("invalid UTF-8 slice"))?;
                    let s = std::str::from_utf8(rest).or_else(|err| {
                        let valid = err.valid_up_to();
                        rest.get(..valid)
                            .and_then(|slice| std::str::from_utf8(slice).ok())
                            .ok_or_else(|| JsonError::new("invalid UTF-8 in string"))
                    })?;
                    let ch = s
                        .chars()
                        .next()
                        .ok_or_else(|| JsonError::new("invalid UTF-8 character"))?;
                    out.push(ch);
                    self.pos = start.saturating_add(ch.len_utf8());
                }
            }
        }
        Err(JsonError::new("unterminated JSON string"))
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

    fn parse_number(&mut self) -> Result<JsonValue, JsonError> {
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
        let slice = self
            .bytes
            .get(start..self.pos)
            .ok_or_else(|| JsonError::new("invalid JSON number slice"))?;
        let text = std::str::from_utf8(slice)
            .map_err(|_| JsonError::new("invalid UTF-8 in JSON number"))?;
        text.parse::<u64>()
            .map_or(Ok(JsonValue::OtherNumber), |n| Ok(JsonValue::UInt(n)))
    }
}
