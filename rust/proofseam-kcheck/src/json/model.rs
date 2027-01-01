mod properties;

use std::borrow::Cow;

use super::{JsonBuffers, JsonError, JsonObject, JsonValue, parse_json};

type Parsed<T> = Result<T, &'static str>;
const fn check(ok: bool, err: &'static str) -> Parsed<()> {
    if ok { Ok(()) } else { Err(err) }
}
const ATOMS: &str = r#"0|7|01|-0|1.5|2e+7|3E-1|1234567|12345678|123456789|9999999999999999999
|18446744073709551615|18446744073709551616|184467440737095516150|true|false|null|""|"default"
|"αβ😀"|"long plain text é"|"\ud83d\uDE00"|"a\"\\\/\b\f\n\r\t"|"\u00e9 tail"|[]|{}|[ ]|{ }
|[0,10,200]|-|"\ud800"|"\udc00""#;
const KEYS: &str =
    r"app|arg|fn|ie|binderInfo|forallE|typeName|é||a|b|c|\u0061|i\u0065|\n|levelParams";
const SPACE: &str = "||||| |\t\r\n ";
const NOISE: &str = "\"|\\|{|}|[|]|,|:|0|9|-|.|e|+| |\t|\r|\n |\0|\u{1f}|\u{7f}|é\
    |\\u|\\ud800|\\udbff|\\udc00|\\x|\\u12|g|t|n|.5|/";

struct Model<'a>(&'a [u8]);

impl<'a> Model<'a> {
    fn next(&mut self) -> Option<u8> {
        let (&first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(first)
    }

    fn eat(&mut self, accepted: &[u8]) -> bool {
        self.0.first().is_some_and(|b| accepted.contains(b)) && self.next().is_some()
    }

    fn token(&mut self) -> Option<u8> {
        while self.eat(b" \t\r\n") {}
        self.0.first().copied()
    }

    fn value(&mut self, depth: usize) -> Parsed<JsonValue<'static>> {
        check(depth <= 64, "JSON nesting depth limit exceeded")?;
        match self.token() {
            None => Err("unexpected end of JSON input"),
            Some(b'{') => self.object(depth),
            Some(b'[') => self.array(depth),
            Some(b'"') => Ok(JsonValue::Str(self.string()?)),
            Some(b't') => self.literal(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.literal(b"false", JsonValue::Bool(false)),
            Some(b'n') => self.literal(b"null", JsonValue::Null),
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(_) => Err("unexpected byte in JSON value"),
        }
    }

    fn literal(&mut self, word: &[u8], value: JsonValue<'static>) -> Parsed<JsonValue<'static>> {
        self.0 = self.0.strip_prefix(word).ok_or("invalid JSON literal")?;
        Ok(value)
    }

    fn object(&mut self, depth: usize) -> Parsed<JsonValue<'static>> {
        self.next();
        let (mut fields, mut dup) = (Vec::new(), false);
        self.token();
        let mut closed = self.eat(b"}");
        while !closed {
            check(
                self.token() == Some(b'"'),
                "expected string key in JSON object",
            )?;
            let key = self.string()?;
            self.token();
            check(self.eat(b":"), "expected ':' in JSON object")?;
            let value = self.value(depth.saturating_add(1))?;
            dup |= fields.iter().any(|(k, _)| *k == key);
            fields.push((key, value));
            check(!dup || fields.len() > 8, "duplicate key in JSON object")?;
            self.token();
            closed = self.eat(b"}");
            check(
                closed || self.eat(b","),
                "expected ',' or '}' in JSON object",
            )?;
        }
        check(!dup, "duplicate key in JSON object")?;
        if fields.len() > 8 {
            fields.sort_by(|a, b| a.0.cmp(&b.0));
        }
        Ok(JsonValue::Object(JsonObject(fields)))
    }

    fn array(&mut self, depth: usize) -> Parsed<JsonValue<'static>> {
        self.next();
        let mut items = Vec::new();
        self.token();
        let mut closed = self.eat(b"]");
        while !closed {
            items.push(self.value(depth.saturating_add(1))?);
            self.token();
            closed = self.eat(b"]");
            check(
                closed || self.eat(b","),
                "expected ',' or ']' in JSON array",
            )?;
        }
        Ok(JsonValue::Array(items))
    }

    fn string(&mut self) -> Parsed<Cow<'static, str>> {
        self.next();
        let mut text = Vec::new();
        loop {
            match self.next().ok_or("unterminated JSON string")? {
                b'"' => break,
                b'\\' => text.extend(self.escape()?.to_string().into_bytes()),
                0..=0x1f => return Err("unescaped control character in string"),
                plain => text.push(plain),
            }
        }
        String::from_utf8(text).map_or(Err("model split a character"), |s| Ok(Cow::Owned(s)))
    }

    fn escape(&mut self) -> Parsed<char> {
        Ok(match self.next().ok_or("unterminated escape sequence")? {
            same @ (b'"' | b'\\' | b'/') => char::from(same),
            b'b' => '\u{8}',
            b'f' => '\u{c}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let high = self.unit()?;
                check(
                    !(0xdc00..0xe000).contains(&high),
                    "unpaired low surrogate in JSON string",
                )?;
                let mut units = vec![high];
                if (0xd800..0xdc00).contains(&high) {
                    check(
                        self.eat(b"\\") && self.eat(b"u"),
                        "missing low surrogate in JSON string",
                    )?;
                    units.push(self.unit()?);
                }
                char::decode_utf16(units)
                    .next()
                    .and_then(Result::ok)
                    .ok_or("invalid low surrogate in JSON string")?
            }
            _ => return Err("invalid escape character in JSON string"),
        })
    }

    fn unit(&mut self) -> Parsed<u16> {
        let mut digits = [0_u8; 4];
        for slot in &mut digits {
            let b = self.next().ok_or("truncated unicode escape")?;
            check(b.is_ascii_hexdigit(), "invalid hex digit in unicode escape")?;
            *slot = b;
        }
        let text = core::str::from_utf8(&digits).map_err(|_| "model hex")?;
        u16::from_str_radix(text, 16).map_err(|_| "model hex")
    }

    fn digits(&mut self) -> &'a [u8] {
        let n = self.0.iter().take_while(|b| b.is_ascii_digit()).count();
        let (run, rest) = self.0.split_at(n);
        self.0 = rest;
        run
    }

    fn number(&mut self) -> Parsed<JsonValue<'static>> {
        let mut natural = !self.eat(b"-");
        let whole: &[u8] = if self.eat(b"0") { b"0" } else { self.digits() };
        check(!whole.is_empty(), "invalid JSON number")?;
        if self.eat(b".") {
            natural = false;
            check(
                !self.digits().is_empty(),
                "invalid fractional part in JSON number",
            )?;
        }
        if self.eat(b"eE") {
            natural = false;
            self.eat(b"+-");
            check(!self.digits().is_empty(), "invalid exponent in JSON number")?;
        }
        let text = core::str::from_utf8(whole).unwrap_or("");
        Ok(match text.parse() {
            Ok(n) if natural => JsonValue::UInt(n),
            _ => JsonValue::OtherNumber,
        })
    }
}

pub fn model(line: &str) -> Parsed<JsonValue<'static>> {
    let mut model = Model(line.as_bytes());
    let value = model.value(0)?;
    check(
        model.token().is_none(),
        "trailing characters after JSON value",
    )?;
    Ok(value)
}

pub struct Generator(pub u64);

impl Generator {
    pub fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        usize::try_from(self.0.wrapping_shr(33))
            .ok()
            .and_then(|n| n.checked_rem(bound))
            .unwrap_or(0)
    }

    pub fn pick(&mut self, items: &'static str) -> &'static str {
        let idx = self.below(items.split('|').count());
        items
            .split('|')
            .nth(idx)
            .unwrap_or_default()
            .trim_end_matches('\n')
    }

    fn id(&mut self) -> String {
        (0..=self.below(22)).map(|_| self.pick("0|1|5|9")).collect()
    }

    fn value(&mut self, depth: usize) -> String {
        let shape = self.below(8);
        if depth == 0 || shape < 3 {
            return self.pick(ATOMS).to_string();
        }
        let count = self.below(if shape == 3 { 12 } else { 4 });
        let array = shape == 4;
        let (open, close) = if array { ("[", "]") } else { ("{", "}") };
        let mut text = String::from(open);
        for at in 0..=count {
            let (a, b) = (self.pick(SPACE), self.pick(SPACE));
            text.push_str(if at == 0 { a } else { "," });
            if !array {
                text.extend([a, "\"", self.pick(KEYS), "\"", b, ":"]);
            }
            text.extend([a, &self.value(depth.saturating_sub(1)), b]);
        }
        text.push_str(close);
        text
    }

    fn line(&mut self) -> String {
        let line = match self.below(8) {
            0 => {
                let n = self.below(4).saturating_add(62);
                let (o, c) = if self.below(2) == 0 {
                    ("{\"a\":", "}")
                } else {
                    ("[", "]")
                };
                format!("{}{}{}", o.repeat(n), self.pick(ATOMS), c.repeat(n))
            }
            1 | 2 => {
                let (a, f, i) = (self.id(), self.id(), self.id());
                format!(r#"{{"app":{{"arg":{a},"fn":{f}}},"ie":{i}}}"#)
            }
            _ => self.value(3),
        };
        self.mutate(line)
    }

    pub fn mutate(&mut self, mut line: String) -> String {
        for _ in 0..self.below(3) {
            let at = line.floor_char_boundary(self.below(line.len().saturating_add(1)));
            match self.below(4) {
                0 => line.truncate(at),
                1 if at < line.len() => {
                    line.remove(at);
                }
                _ => line.insert_str(at, self.pick(NOISE)),
            }
        }
        line
    }
}

fn par<T: Sync, R: Send>(xs: &[T], f: impl Fn(&[T]) -> R + Sync) -> Vec<R> {
    std::thread::scope(|s| {
        let hs: Vec<_> = xs
            .chunks(xs.len().div_ceil(2).max(1))
            .map(|c| s.spawn(|| f(c)))
            .collect();
        hs.into_iter().filter_map(|h| h.join().ok()).collect()
    })
}

fn rand_id(g: &mut Generator, most: usize) -> usize {
    let digits = g.below(most).saturating_add(1);
    (1..digits).fold(g.below(10), |id, _| {
        id.saturating_mul(10).saturating_add(g.below(10))
    })
}

#[test]
fn pooled_nested_objects_and_arrays_never_leak_across_errors_or_reuse() {
    let mut rng = Generator(101);
    let lines: Vec<String> = (0..8_000_usize)
        .map(|round| match round % 6 {
            0 => rng.value(6),
            1 => {
                let v = rng.value(5);
                format!(
                    "{}\"bad",
                    v.get(..v.floor_char_boundary(v.len() >> 1)).unwrap_or("")
                )
            }
            2 => format!(
                r#"{{"a":1,"b":{v},"c":[{v},{{"k":1,"k":2}}],"d":2}}"#,
                v = rng.value(4)
            ),
            3 => format!(
                r#"{{"a":1,"b":2,"c":3,"d":4,"e":5,"f":6,"g":7,"h":8,"i":{},"a":9}}"#,
                rng.value(4)
            ),
            4 => format!("{} trailing", rng.value(5)),
            _ => {
                let d = 62_usize.saturating_add(rng.below(5));
                let (o, c) = if round % 12 == 5 {
                    ("{\"k\":", "}")
                } else {
                    ("[", "]")
                };
                format!("{}0{}", o.repeat(d), c.repeat(d))
            }
        })
        .collect();
    let (mut buffers, mut accepted, mut rejected) = (JsonBuffers::default(), 0_usize, 0_usize);
    for (round, line) in lines.iter().enumerate() {
        let actual = parse_json(line, &mut buffers);
        assert_eq!(
            actual,
            model(line).map_err(JsonError::new),
            "{round}: {line}"
        );
        if let Ok(value) = actual {
            accepted = accepted.saturating_add(1);
            buffers.recycle(value);
        } else {
            rejected = rejected.saturating_add(1);
        }
        assert!(buffers.objects.iter().all(|o| o.0.is_empty()));
        assert!(buffers.arrays.iter().all(Vec::is_empty));
        assert_eq!((buffers.outer.len(), buffers.inner.len()), (0, 0));
    }
    assert!(
        accepted > 1_000 && rejected > 4_000,
        "{accepted} {rejected}"
    );
}
