use std::fmt::Write as _;

use super::super::{Random, Result};
use crate::json::{JsonBuffers, JsonValue, parse_json};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Doc {
    Flag(bool),
    Num(u64),
    Text(String),
    List(Vec<Self>),
    Map(Vec<(String, Self)>),
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Style {
    pub spaces: bool,
    pub escapes: bool,
    pub shuffled: bool,
}

pub fn map<const N: usize>(fields: [(&str, Doc); N]) -> Doc {
    Doc::Map(
        fields
            .into_iter()
            .map(|(key, value)| (key.into(), value))
            .collect(),
    )
}

impl Doc {
    pub fn parse(line: &str) -> Result<Self> {
        let mut buffers = JsonBuffers::default();
        let value = parse_json(line, &mut buffers).map_err(|err| format!("{err}: {line}"))?;
        Self::of(&value)
    }

    fn of(value: &JsonValue<'_>) -> Result<Self> {
        Ok(match value {
            JsonValue::Bool(flag) => Self::Flag(*flag),
            JsonValue::UInt(number) => Self::Num(*number),
            JsonValue::Str(text) => Self::Text(text.to_string()),
            JsonValue::Array(items) => {
                Self::List(items.iter().map(Self::of).collect::<Result<_>>()?)
            }
            JsonValue::Object(object) => Self::Map(
                object
                    .fields()
                    .iter()
                    .map(|(key, value)| Ok((key.to_string(), Self::of(value)?)))
                    .collect::<Result<_>>()?,
            ),
            JsonValue::Null | JsonValue::OtherNumber => return Err("unexpected token".into()),
        })
    }

    pub fn fields(&self) -> &[(String, Self)] {
        match self {
            Self::Map(fields) => fields,
            _ => &[],
        }
    }

    pub const fn fields_mut(&mut self) -> Option<&mut Vec<(String, Self)>> {
        match self {
            Self::Map(fields) => Some(fields),
            _ => None,
        }
    }

    pub fn items(&self) -> &[Self] {
        match self {
            Self::List(items) => items,
            _ => &[],
        }
    }

    pub const fn items_mut(&mut self) -> Option<&mut Vec<Self>> {
        match self {
            Self::List(items) => Some(items),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&Self> {
        self.fields()
            .iter()
            .find_map(|(name, value)| (name == key).then_some(value))
    }

    pub fn get_mut(&mut self, key: &str) -> Option<&mut Self> {
        self.fields_mut()?
            .iter_mut()
            .find_map(|(name, value)| (name == key).then_some(value))
    }

    pub fn num(&self, key: &str) -> Option<u64> {
        self.get(key).and_then(Self::number)
    }

    pub const fn number(&self) -> Option<u64> {
        match self {
            Self::Num(number) => Some(*number),
            _ => None,
        }
    }

    pub fn has(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn set(&mut self, key: &str, value: Self) -> bool {
        self.get_mut(key).map(|slot| *slot = value).is_some()
    }

    pub fn remove(&mut self, key: &str) -> Option<Self> {
        let fields = self.fields_mut()?;
        let at = fields.iter().position(|(name, _)| name == key)?;
        Some(fields.remove(at).1)
    }

    pub fn add(&mut self, key: &str, value: Self) {
        if let Some(fields) = self.fields_mut() {
            fields.push((key.into(), value));
        }
    }

    pub fn each(&mut self, visit: &mut impl FnMut(&str, &mut Self)) {
        match self {
            Self::Map(fields) => {
                for (key, value) in fields {
                    visit(key, value);
                    value.each(visit);
                }
            }
            Self::List(items) => items.iter_mut().for_each(|item| item.each(visit)),
            _ => {}
        }
    }

    pub fn render(&self) -> String {
        let mut text = String::new();
        self.write(&mut text, Style::default(), &mut Random(1));
        text
    }

    pub fn styled(&self, style: Style, random: &mut Random) -> String {
        let mut text = String::new();
        self.write(&mut text, style, random);
        text
    }

    fn write(&self, out: &mut String, style: Style, random: &mut Random) {
        gap(out, style, random);
        match self {
            Self::Flag(flag) => {
                let _ = write!(out, "{flag}");
            }
            Self::Num(number) => {
                let _ = write!(out, "{number}");
            }
            Self::Text(text) => quote(out, text, style, random),
            Self::List(items) => {
                out.push('[');
                for (at, item) in items.iter().enumerate() {
                    if at > 0 {
                        out.push(',');
                    }
                    item.write(out, style, random);
                }
                gap(out, style, random);
                out.push(']');
            }
            Self::Map(fields) => {
                let mut order: Vec<&(String, Self)> = fields.iter().collect();
                if style.shuffled {
                    for at in 1..order.len() {
                        order.swap(at, random.below(at.saturating_add(1)));
                    }
                }
                out.push('{');
                for (at, (key, value)) in order.into_iter().enumerate() {
                    if at > 0 {
                        out.push(',');
                    }
                    gap(out, style, random);
                    quote(out, key, style, random);
                    gap(out, style, random);
                    out.push(':');
                    value.write(out, style, random);
                }
                gap(out, style, random);
                out.push('}');
            }
        }
        gap(out, style, random);
    }
}

fn gap(out: &mut String, style: Style, random: &mut Random) {
    if style.spaces && random.below(4) == 0 {
        out.push_str(random.pick(&[" ", "\t", "  ", "\r"]).unwrap_or(&" "));
    }
}

fn quote(out: &mut String, text: &str, style: Style, random: &mut Random) {
    out.push('"');
    for letter in text.chars() {
        let plain = !matches!(letter, '"' | '\\') && u32::from(letter) >= 0x20;
        if plain && !(style.escapes && random.below(3) == 0) {
            out.push(letter);
            continue;
        }
        for unit in letter.encode_utf16(&mut [0; 2]) {
            let _ = if random.below(2) == 0 {
                write!(out, "\\u{unit:04x}")
            } else {
                write!(out, "\\u{unit:04X}")
            };
        }
    }
    out.push('"');
}
