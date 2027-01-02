use super::super::Random;
use super::graph::Graph;
use super::{Mutant, Want};

const NUMBERS: [(&str, Want); 14] = [
    ("-0", Want::Reject),
    ("-1", Want::Reject),
    ("+1", Want::Reject),
    ("00", Want::Reject),
    ("1.0", Want::Reject),
    ("1e0", Want::Reject),
    ("1E+2", Want::Reject),
    ("0x1", Want::Reject),
    ("null", Want::Reject),
    ("\"1\"", Want::Reject),
    ("4294967296", Want::Free),
    ("18446744073709551615", Want::Free),
    ("18446744073709551616", Want::Reject),
    ("99999999999999999999999999", Want::Reject),
];
const STRINGS: [(&str, Want); 11] = [
    ("\\ud800", Want::Reject),
    ("\\udc00\\ud800", Want::Reject),
    ("\\uD83D", Want::Reject),
    ("\\u12G4", Want::Reject),
    ("\\x41", Want::Reject),
    ("\\'", Want::Reject),
    ("\u{1}", Want::Reject),
    ("\t", Want::Reject),
    ("\\ud83d\\ude00", Want::Free),
    ("\\u0000", Want::Free),
    ("\u{2028}\u{feff}", Want::Free),
];
const ODD: [&str; 7] = [
    "\u{b}", "\u{c}", "\u{a0}", "\u{feff}", "\0", "\u{2003}", "\u{85}",
];

type Made = Option<(&'static str, Want)>;

fn after(line: &str, random: &mut Random, starts: impl Fn(&str) -> bool) -> Option<usize> {
    let mut quoted = false;
    let mut found = Vec::new();
    let mut escaped = false;
    for (at, letter) in line.char_indices() {
        if !quoted && line.get(at..).is_some_and(&starts) && outside(line, at) {
            found.push(at);
        }
        if escaped {
            escaped = false;
        } else if letter == '\\' {
            escaped = true;
        } else if letter == '"' {
            quoted = !quoted;
        }
    }
    random.pick(&found).copied()
}

fn outside(line: &str, at: usize) -> bool {
    !line
        .get(..at)
        .is_some_and(|head| head.ends_with(|letter: char| letter.is_ascii_digit()))
}

fn number(line: &mut String, random: &mut Random) -> Made {
    let digit = |rest: &str| rest.starts_with(|letter: char| letter.is_ascii_digit());
    let at = after(line, random, digit)?;
    let tail = line.get(at..)?;
    let len = tail
        .find(|letter: char| !letter.is_ascii_digit())
        .unwrap_or(tail.len());
    let &(text, want) = random.pick(&NUMBERS)?;
    line.replace_range(at..at.saturating_add(len), text);
    Some(("number token", want))
}

fn string(line: &mut String, random: &mut Random) -> Made {
    let at = after(line, random, |rest| rest.starts_with('"'))?;
    let &(text, want) = random.pick(&STRINGS)?;
    line.insert_str(at.saturating_add(1), text);
    Some(("string token", want))
}

fn grammar(line: &mut String, random: &mut Random) -> Made {
    Some(match random.below(9) {
        0 => {
            line.pop()?;
            ("unclosed", Want::Reject)
        }
        1 => {
            line.push('}');
            ("trailing", Want::Reject)
        }
        2 => {
            let at = line.rfind('}')?;
            line.insert(at, ',');
            ("trailing comma", Want::Reject)
        }
        3 => {
            line.push_str("//");
            ("comment", Want::Reject)
        }
        4 => {
            let at = after(line, random, |rest| rest.starts_with(':'))?;
            line.replace_range(at..=at, random.pick(&["=", "::", " "]).copied()?);
            ("separator", Want::Reject)
        }
        5 => {
            let odd = *random.pick(&ODD)?;
            let at = after(line, random, |rest| rest.starts_with([':', ',', '{', '}']))?;
            line.insert_str(at, odd);
            ("odd whitespace", Want::Reject)
        }
        6 => {
            let at = after(line, random, |rest| rest.starts_with([':', ',', '{', '}']))?;
            line.insert_str(at, random.pick(&[" ", "\t", "\r", "  \t"]).copied()?);
            ("whitespace", Want::Accept)
        }
        7 => {
            let key = after(line, random, |rest| rest.starts_with('"'))?;
            let letter = line.get(key.saturating_add(1)..)?.chars().next()?;
            if !letter.is_ascii_alphabetic() {
                return None;
            }
            let escape = format!("\\u{:04x}", u32::from(letter));
            let at = key.saturating_add(1);
            line.replace_range(at..at.saturating_add(1), &escape);
            ("escaped letter", Want::Accept)
        }
        _ => {
            let depth = [40, 63, 64, 65, 5000].get(random.below(5)).copied()?;
            *line = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
            ("nesting", Want::Reject)
        }
    })
}

fn lines(lines: &mut Vec<String>, at: usize, random: &mut Random) -> Made {
    Some(match random.below(5) {
        0 => {
            let next = lines.get(at.saturating_add(1))?.clone();
            let line = lines.get_mut(at)?;
            line.push_str(&next);
            lines.remove(at.saturating_add(1));
            ("two records on a line", Want::Reject)
        }
        1 => {
            let line = lines.get_mut(at)?;
            let cut = after(line, random, |rest| rest.starts_with([':', ',']))?;
            line.insert(cut, '\n');
            ("record on two lines", Want::Reject)
        }
        2 => {
            lines.insert(at, random.pick(&["", " ", "\t", "\r"]).copied()?.into());
            ("blank line", Want::Accept)
        }
        3 => {
            lines.insert(at, random.pick(&ODD).copied()?.into());
            ("odd blank line", Want::Reject)
        }
        _ => {
            lines.insert(at, random.pick(&["{}", "[]", "0", "\"\""]).copied()?.into());
            ("empty record", Want::Reject)
        }
    })
}

fn raw(bytes: &mut Vec<u8>, random: &mut Random) -> Made {
    let at = random.below(bytes.len());
    Some(match random.below(6) {
        0 => {
            bytes.insert(at, *random.pick(&[0x80, 0xc0, 0xf8, 0xff])?);
            ("invalid byte", Want::Reject)
        }
        1 => {
            let bad: &[u8] = random.pick::<&[u8]>(&[
                &[0xc0, 0xaf],
                &[0xed, 0xa0, 0x80],
                &[0xf4, 0x90, 0x80, 0x80],
                &[0xe2, 0x82],
            ])?;
            bytes.splice(at..at, bad.iter().copied());
            ("invalid sequence", Want::Reject)
        }
        2 => {
            bytes.truncate(at);
            ("truncated", Want::Free)
        }
        3 => {
            let slot = bytes.get_mut(at)?;
            *slot ^= 1_u8 << random.below(7).min(7);
            ("flipped bit", Want::Free)
        }
        4 => {
            bytes.remove(at);
            ("missing byte", Want::Free)
        }
        _ => {
            let other = *bytes.get(random.below(bytes.len()))?;
            bytes.insert(at, other);
            ("extra byte", Want::Free)
        }
    })
}

pub fn mutate(graph: &Graph, decl: usize, random: &mut Random) -> Option<Mutant> {
    let mut all: Vec<String> = graph.lines.iter().map(super::doc::Doc::render).collect();
    let at = if random.below(3) == 0 {
        decl
    } else {
        random.below(all.len())
    };
    let choice = random.below(5);
    let made = match choice {
        0 => number(all.get_mut(at)?, random)?,
        1 => string(all.get_mut(at)?, random)?,
        2 => grammar(all.get_mut(at)?, random)?,
        3 => lines(&mut all, at, random)?,
        _ => ("", Want::Free),
    };
    let mut bytes = all.join("\n").into_bytes();
    bytes.push(b'\n');
    let (op, want) = if choice == 4 {
        raw(&mut bytes, random)?
    } else {
        made
    };
    Some(Mutant { op, bytes, want })
}
