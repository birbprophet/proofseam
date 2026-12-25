use std::borrow::Cow;
use std::collections::BTreeSet;

use super::{
    Application, Binder, Cursor, Decimal, JsonBuffers, JsonError, JsonObject, JsonValue,
    application, binder, parse_json,
};

type Parsed<T> = Result<T, &'static str>;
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

impl Model<'_> {
    fn next(&mut self) -> Option<u8> {
        let (&first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(first)
    }

    fn eat(&mut self, accepted: &[u8]) -> bool {
        let found = self.0.first().is_some_and(|b| accepted.contains(b));
        if found {
            self.next();
        }
        found
    }

    fn token(&mut self) -> Option<u8> {
        while self.eat(b" \t\r\n") {}
        self.0.first().copied()
    }

    fn value(&mut self, depth: usize) -> Parsed<JsonValue<'static>> {
        if depth > 64 {
            return Err("JSON nesting depth limit exceeded");
        }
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
        let mut fields = Vec::new();
        let mut duplicate = false;
        self.token();
        let mut closed = self.eat(b"}");
        while !closed {
            if self.token() != Some(b'"') {
                return Err("expected string key in JSON object");
            }
            let key = self.string()?;
            self.token();
            if !self.eat(b":") {
                return Err("expected ':' in JSON object");
            }
            let value = self.value(depth.saturating_add(1))?;
            duplicate |= fields.iter().any(|(k, _)| *k == key);
            fields.push((key, value));
            if duplicate && fields.len() <= 8 {
                return Err("duplicate key in JSON object");
            }
            self.token();
            closed = self.eat(b"}");
            if !closed && !self.eat(b",") {
                return Err("expected ',' or '}' in JSON object");
            }
        }
        if duplicate {
            return Err("duplicate key in JSON object");
        }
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
            if !closed && !self.eat(b",") {
                return Err("expected ',' or ']' in JSON array");
            }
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
                if (0xdc00..0xe000).contains(&high) {
                    return Err("unpaired low surrogate in JSON string");
                }
                let mut units = vec![high];
                if (0xd800..0xdc00).contains(&high) {
                    if !(self.eat(b"\\") && self.eat(b"u")) {
                        return Err("missing low surrogate in JSON string");
                    }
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
        let mut digits = String::new();
        for _ in 0..4 {
            let digit = char::from(self.next().ok_or("truncated unicode escape")?);
            if !digit.is_ascii_hexdigit() {
                return Err("invalid hex digit in unicode escape");
            }
            digits.push(digit);
        }
        u16::from_str_radix(&digits, 16).map_err(|_| "model hex")
    }

    fn digits(&mut self) -> String {
        let mut run = String::new();
        while let Some(&digit @ b'0'..=b'9') = self.0.first() {
            run.push(char::from(digit));
            self.next();
        }
        run
    }

    fn number(&mut self) -> Parsed<JsonValue<'static>> {
        let mut natural = !self.eat(b"-");
        let whole = if self.eat(b"0") {
            String::from("0")
        } else {
            self.digits()
        };
        if whole.is_empty() {
            return Err("invalid JSON number");
        }
        if self.eat(b".") {
            natural = false;
            if self.digits().is_empty() {
                return Err("invalid fractional part in JSON number");
            }
        }
        if self.eat(b"eE") {
            natural = false;
            self.eat(b"+-");
            if self.digits().is_empty() {
                return Err("invalid exponent in JSON number");
            }
        }
        Ok(match whole.parse() {
            Ok(n) if natural => JsonValue::UInt(n),
            _ => JsonValue::OtherNumber,
        })
    }
}

pub fn model(line: &str) -> Parsed<JsonValue<'static>> {
    let mut model = Model(line.as_bytes());
    let value = model.value(0)?;
    match model.token() {
        None => Ok(value),
        Some(_) => Err("trailing characters after JSON value"),
    }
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
        let count = items.split('|').count();
        let item = items.split('|').nth(self.below(count));
        item.unwrap_or_default().trim_end_matches('\n')
    }

    fn id(&mut self) -> String {
        let digits = self.below(22);
        (0..=digits).map(|_| self.pick("0|1|5|9")).collect()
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
                let nesting = self.below(4).saturating_add(62);
                let object = self.below(2) == 0;
                let (open, close) = if object { ("{\"a\":", "}") } else { ("[", "]") };
                let core = self.pick(ATOMS);
                format!("{}{core}{}", open.repeat(nesting), close.repeat(nesting))
            }
            1 | 2 => {
                let (arg, function, id) = (self.id(), self.id(), self.id());
                format!(r#"{{"app":{{"arg":{arg},"fn":{function}}},"ie":{id}}}"#)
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

#[test]
fn reader_agrees_with_the_reference_model() {
    let mut generator = Generator(61);
    let mut refused = BTreeSet::new();
    let mut accepted = 0_usize;
    let lines: Vec<_> = (0..200_000).map(|_| generator.line()).collect();
    let mut buffers = JsonBuffers::default();
    for line in &lines {
        let expected = model(line);
        let actual = parse_json(line, &mut buffers);
        assert_eq!(actual, expected.map_err(JsonError::new), "{line:?}");
        match actual {
            Ok(value) => {
                accepted = accepted.saturating_add(1);
                buffers.recycle(value);
            }
            Err(error) => {
                refused.insert(error.message);
            }
        }
    }
    assert_eq!(refused.len(), 22, "{refused:?}");
    assert!(accepted > 40_000, "only {accepted} accepted lines");
}

#[test]
fn expected_ids_match_their_exact_text() {
    let mut generator = Generator(73);
    for power in 0..17_u32 {
        let start = 10_usize.saturating_pow(power).saturating_sub(40);
        let mut expected = Decimal::new(start);
        for value in start..start.saturating_add(80) {
            let near = value.saturating_add(generator.below(3)).saturating_sub(1);
            let texts = [
                value.to_string(),
                near.to_string(),
                format!("0{value}"),
                format!("{value}0"),
                format!("-{value}"),
            ];
            for text in texts {
                let line = format!(
                    "{{\"app\":{{\"arg\":1,\"fn\":2}},\"ie\":{text}}}\n{:72}",
                    ""
                );
                let found = application(line.as_bytes(), &expected);
                let read = value < 10_000_000_000 && text == value.to_string();
                assert_eq!(found.is_some(), read, "{text}");
            }
            expected.advance(value.saturating_add(1));
        }
    }
    let edges = [
        0_usize,
        1,
        9,
        10,
        99,
        100,
        999_999_999,
        1_000_000_000,
        9_999_999_999_u64.try_into().unwrap_or(usize::MAX),
        10_000_000_000_u64.try_into().unwrap_or(usize::MAX),
        usize::try_from(u64::MAX).unwrap_or(usize::MAX),
        usize::MAX,
    ];
    for value in edges {
        let mut expected = Decimal::new(value);
        let line = format!(
            "{{\"app\":{{\"arg\":1,\"fn\":2}},\"ie\":{value}}}\n{:72}",
            ""
        );
        let found = application(line.as_bytes(), &expected);
        let read = u64::try_from(value).is_ok_and(|n| n < 10_000_000_000);
        assert_eq!(found.is_some(), read, "{value}");
        let next = value.saturating_add(1);
        expected.advance(next);
        let next_line = format!(
            "{{\"app\":{{\"arg\":1,\"fn\":2}},\"ie\":{next}}}\n{:72}",
            ""
        );
        let next_found = application(next_line.as_bytes(), &expected);
        let next_read = u64::try_from(next).is_ok_and(|n| n < 10_000_000_000);
        assert_eq!(next_found.is_some(), next_read, "{value}->{next}");
    }
}

#[test]
fn an_index_reads_the_same_however_little_follows_it() {
    let mut generator = Generator(67);
    let (mut read, mut cut, mut refused) = (0_usize, 0_usize, 0_usize);
    for _ in 0..120_000_u32 {
        let count = generator.below(12);
        let digits: String = (0..count)
            .map(|_| generator.pick("0|1|2|3|4|5|6|7|8|9"))
            .collect();
        let rest = [
            generator.pick("|}|,|]|:|a|-|/|:"),
            "}\n .\"0123".get(..generator.below(10)).unwrap_or(""),
        ]
        .concat();
        let line = format!("{digits}{rest}");
        let ended = line.bytes().take_while(u8::is_ascii_digit).count();
        let written = line.get(..ended).unwrap_or("");
        let plain = written == "0" || !written.is_empty() && !written.starts_with('0');
        let expected = written.parse::<usize>().ok().filter(|_| plain);
        let mut at = Cursor(line.as_bytes());
        let found = at.index_after(b"");
        if ended == line.len() {
            assert!(found.is_none() || at.0.is_empty(), "{line}");
            assert!(at.skip(b"}").is_none(), "{line}");
            cut = cut.saturating_add(1);
            continue;
        }
        assert_eq!(found, expected, "{line}");
        if found.is_some() {
            assert_eq!(at.0, line.as_bytes().get(ended..).unwrap_or_default());
            read = read.saturating_add(1);
        } else {
            assert_eq!(at.0, line.as_bytes());
            refused = refused.saturating_add(1);
        }
    }
    let least = read.min(cut).min(refused);
    assert!(least > 1_000, "{read} {cut} {refused}");
}

fn plain_application(line: &str, value: usize) -> Option<Application> {
    let (record, _) = line.split_once('\n')?;
    let parsed = parse_json(record, &mut JsonBuffers::default()).ok()?;
    let outer = parsed.as_object()?;
    let inner = outer.get("app")?.as_object()?;
    let id = |object: &JsonObject<'_>, key: &str| object.get(key).and_then(JsonValue::as_u64);
    let (arg, function) = (id(inner, "arg")?, id(inner, "fn")?);
    let canonical = format!(r#"{{"app":{{"arg":{arg},"fn":{function}}},"ie":{value}}}"#);
    (record == canonical).then_some(Application {
        arg: u32::try_from(arg).ok()?,
        function: u32::try_from(function).ok()?,
        len: record.len().saturating_add(1),
    })
}

#[test]
fn fused_applications_agree_with_the_json_reader() {
    let mut generator = Generator(79);
    let (mut read, mut refused) = (0_usize, 0_usize);
    for _ in 0..200_000_u32 {
        let mut id = |most: usize| {
            let digits = generator.below(most).saturating_add(1);
            (1..digits).fold(generator.below(10), |id, _| {
                id.saturating_mul(10).saturating_add(generator.below(10))
            })
        };
        let (arg, function, value) = (id(11), id(11), id(9));
        let line = format!(r#"{{"app":{{"arg":{arg},"fn":{function}}},"ie":{value}}}"#);
        let line = match generator.below(4) {
            0 => generator.mutate(line),
            1 => line.replace(":0", ":00"),
            _ => line,
        };
        let framed = format!("{line}\n{:72}", "");
        let expected = Decimal::new(value);
        let found = application(framed.as_bytes(), &expected);
        let plain = plain_application(&framed, value);
        let wide = plain.is_some_and(|plain| plain.arg.max(plain.function) >= 1_000_000_000);
        assert!(
            found == plain || wide && found.is_none(),
            "{line}: {found:?}"
        );
        assert_eq!(application(line.as_bytes(), &expected), None, "{line}");
        *if found.is_some() {
            &mut read
        } else {
            &mut refused
        } += 1;
    }
    assert!(read > 40_000 && refused > 40_000, "{read} {refused}");
}

fn plain_binder(line: &str, value: usize) -> Option<Binder> {
    let (record, _) = line.split_once('\n')?;
    let parsed = parse_json(record, &mut JsonBuffers::default()).ok()?;
    let outer = parsed.as_object()?;
    if outer.len() != 2 {
        return None;
    }
    let is_forall = outer.contains_key("forallE");
    let inner = outer
        .get(if is_forall { "forallE" } else { "lam" })?
        .as_object()?;
    if inner.len() != 4 {
        return None;
    }
    let id = |key: &str| inner.get(key).and_then(JsonValue::as_u64);
    let (body, name, ty) = (id("body")?, id("name")?, id("type")?);
    let info = inner.get("binderInfo")?.as_str()?;
    let known = ["default", "implicit", "instImplicit", "strictImplicit"].contains(&info);
    let alpha = format!(r#"{{"binderInfo":"{info}","body":{body},"name":{name},"type":{ty}}}"#);
    let ordered = format!(r#"{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}"#);
    let matched = [alpha, ordered].iter().any(|fields| {
        if is_forall {
            record == format!(r#"{{"forallE":{fields},"ie":{value}}}"#)
                || record == format!(r#"{{"ie":{value},"forallE":{fields}}}"#)
        } else {
            record == format!(r#"{{"ie":{value},"lam":{fields}}}"#)
        }
    });
    (known && matched).then_some(Binder {
        is_forall,
        body: u32::try_from(body).ok()?,
        name: u32::try_from(name).ok()?,
        ty: u32::try_from(ty).ok()?,
        len: record.len().saturating_add(1),
    })
}

#[test]
fn fused_binders_agree_with_the_json_reader() {
    let mut generator = Generator(83);
    let (mut read, mut refused) = (0_usize, 0_usize);
    let mut hits = [0_usize; 6];
    for _ in 0..240_000_u32 {
        let mut id = |most: usize| {
            let digits = generator.below(most).saturating_add(1);
            (1..digits).fold(generator.below(10), |id, _| {
                id.saturating_mul(10).saturating_add(generator.below(10))
            })
        };
        let (body, name, ty, value) = (id(10), id(8), id(10), id(9));
        let info = generator.pick("default|default|implicit|instImplicit|strictImplicit|inst");
        let shape = generator.below(8);
        let fields = match shape % 2 {
            0 => format!(r#"{{"binderInfo":"{info}","body":{body},"name":{name},"type":{ty}}}"#),
            _ => format!(r#"{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}"#),
        };
        let line = match shape {
            0 | 1 => format!(r#"{{"forallE":{fields},"ie":{value}}}"#),
            2 | 3 => format!(r#"{{"ie":{value},"forallE":{fields}}}"#),
            4 | 5 => format!(r#"{{"ie":{value},"lam":{fields}}}"#),
            6 => format!(
                r#"{{"ie":{value},"lam":{{"body":{body},"type":{ty},"name":{name},"binderInfo":"{info}"}}}}"#
            ),
            _ => format!(r#"{{"lam":{fields},"ie":{value}}}"#),
        };
        let line = match generator.below(4) {
            0 => generator.mutate(line),
            1 => line.replace(":0", ":00"),
            _ => line,
        };
        let framed = format!("{line}\n{:160}", "");
        let found = binder(framed.as_bytes(), &Decimal::new(value), value);
        let plain = plain_binder(&framed, value);
        let wide =
            plain.is_some_and(|plain| plain.body.max(plain.ty).max(plain.name) >= 1_000_000_000);
        assert!(
            found == plain || wide && found.is_none(),
            "{line}: {found:?}"
        );
        if found.is_some() {
            read = read.saturating_add(1);
            if let Some(slot) = hits.get_mut(shape) {
                *slot = slot.saturating_add(1);
            }
        } else {
            refused = refused.saturating_add(1);
        }
    }
    assert!(hits.iter().all(|&count| count > 5_000), "{hits:?}");
    assert!(read > 40_000 && refused > 40_000, "{read} {refused}");
}

#[test]
fn pooled_nested_objects_and_arrays_never_leak_across_errors_or_reuse() {
    let mut generator = Generator(101);
    let lines: Vec<String> = (0..8_000_usize)
        .map(|round| match round % 6 {
            0 => generator.value(6),
            1 => {
                let valid = generator.value(5);
                let cut = valid.floor_char_boundary(valid.len().wrapping_shr(1));
                format!("{}\"bad", valid.get(..cut).unwrap_or(""))
            }
            2 => {
                let inner = generator.value(4);
                format!(
                    r#"{{"a":1,"b":{inner},"c":[{inner},{{{inner_dup}}}],"d":2}}"#,
                    inner_dup = r#""k":1,"k":2"#
                )
            }
            3 => {
                let inner = generator.value(4);
                format!(r#"{{"a":1,"b":2,"c":3,"d":4,"e":5,"f":6,"g":7,"h":8,"i":{inner},"a":9}}"#)
            }
            4 => format!("{} trailing", generator.value(5)),
            _ => {
                let depth = 62_usize.saturating_add(generator.below(5));
                let open = if round % 12 == 5 { "{\"k\":" } else { "[" };
                let close = if round % 12 == 5 { "}" } else { "]" };
                format!("{}0{}", open.repeat(depth), close.repeat(depth))
            }
        })
        .collect();
    let mut buffers = JsonBuffers::default();
    let (mut accepted, mut rejected) = (0_usize, 0_usize);
    for (round, line) in lines.iter().enumerate() {
        let expected = model(line).map_err(JsonError::new);
        let actual = parse_json(line, &mut buffers);
        assert_eq!(actual, expected, "round {round}: {line}");
        if let Ok(value) = actual {
            accepted = accepted.saturating_add(1);
            buffers.recycle(value);
        } else {
            rejected = rejected.saturating_add(1);
        }
        assert!(buffers.objects.iter().all(|obj| obj.0.is_empty()));
        assert!(buffers.arrays.iter().all(Vec::is_empty));
        assert_eq!(buffers.outer.len(), 0);
        assert_eq!(buffers.inner.len(), 0);
    }
    assert!(
        accepted > 1_000 && rejected > 4_000,
        "{accepted} {rejected}"
    );
}
