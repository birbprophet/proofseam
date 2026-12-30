#![forbid(unsafe_code)]

use std::io::{self, BufRead, Write};
use std::panic::{AssertUnwindSafe, catch_unwind, set_hook};
use std::process::ExitCode;

#[derive(Clone, Copy)]
enum Mode {
    Wrap,
    Sat,
    Chk,
    Panic,
}

#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Shl,
    Shr,
    Mix,
}

enum Out {
    Val(u64),
    None,
    Panic,
}

fn parse_u64<'a>(it: &mut impl Iterator<Item = &'a str>) -> Option<u64> {
    it.next()?.parse().ok()
}

fn parse_mode(s: &str) -> Option<Mode> {
    match s {
        "wrap" => Some(Mode::Wrap),
        "sat" => Some(Mode::Sat),
        "chk" => Some(Mode::Chk),
        "panic" => Some(Mode::Panic),
        _ => None,
    }
}

fn parse_op(s: &str) -> Option<Op> {
    match s {
        "add" => Some(Op::Add),
        "sub" => Some(Op::Sub),
        "mul" => Some(Op::Mul),
        "div" => Some(Op::Div),
        "shl" => Some(Op::Shl),
        "shr" => Some(Op::Shr),
        "mix" => Some(Op::Mix),
        _ => None,
    }
}

const fn max_for_width(width: u32) -> Option<u64> {
    match width {
        2 => Some(3),
        4 => Some(15),
        8 => Some(255),
        64 => Some(u64::MAX),
        _ => None,
    }
}

fn shift_amt_u32(b: u64, width: u32) -> u32 {
    let rem = b.checked_rem(u64::from(width)).unwrap_or(0);
    u32::try_from(rem).unwrap_or(0)
}

fn sat_shl_u64(a: u64, b: u64, width: u32, max: u64) -> u64 {
    if a == 0 {
        return 0;
    }
    if b >= u64::from(width) {
        return max;
    }
    let sh = u32::try_from(b).unwrap_or(width);
    let limit = max.checked_shr(sh).unwrap_or(0);
    if a > limit {
        max
    } else {
        a.checked_shl(sh).unwrap_or(max) & max
    }
}

fn eval_wrap(op: Op, width: u32, max: u64, a: u64, b: u64, c: u64) -> Out {
    match op {
        Op::Add => Out::Val(a.wrapping_add(b) & max),
        Op::Sub => Out::Val(a.wrapping_sub(b) & max),
        Op::Mul => Out::Val(a.wrapping_mul(b) & max),
        Op::Div => a.checked_div(b).map_or(Out::Panic, |v| Out::Val(v & max)),
        Op::Shl => Out::Val(a.wrapping_shl(shift_amt_u32(b, width)) & max),
        Op::Shr => Out::Val(a.wrapping_shr(shift_amt_u32(b, width)) & max),
        Op::Mix => Out::Val(a.wrapping_add(b).wrapping_mul(c) & max),
    }
}

fn eval_sat(op: Op, width: u32, max: u64, a: u64, b: u64, c: u64) -> Out {
    match op {
        Op::Add => Out::Val(a.saturating_add(b).min(max)),
        Op::Sub => Out::Val(a.saturating_sub(b)),
        Op::Mul => Out::Val(a.saturating_mul(b).min(max)),
        Op::Div => a.checked_div(b).map_or(Out::Panic, Out::Val),
        Op::Shl => Out::Val(sat_shl_u64(a, b, width, max)),
        Op::Shr => {
            if b >= u64::from(width) {
                Out::Val(0)
            } else {
                let sh = u32::try_from(b).unwrap_or(width);
                Out::Val(a.checked_shr(sh).unwrap_or(0))
            }
        }
        Op::Mix => Out::Val(a.saturating_add(b).min(max).saturating_mul(c).min(max)),
    }
}

fn eval_chk(op: Op, width: u32, max: u64, a: u64, b: u64, c: u64) -> Out {
    let bounded = |v: u64| if v <= max { Out::Val(v) } else { Out::None };
    match op {
        Op::Add => a.checked_add(b).map_or(Out::None, bounded),
        Op::Sub => a.checked_sub(b).map_or(Out::None, bounded),
        Op::Mul => a.checked_mul(b).map_or(Out::None, bounded),
        Op::Div => a.checked_div(b).map_or(Out::None, bounded),
        Op::Shl => {
            if b >= u64::from(width) {
                Out::None
            } else {
                u32::try_from(b)
                    .ok()
                    .and_then(|s| a.checked_shl(s))
                    .map_or(Out::None, bounded)
            }
        }
        Op::Shr => {
            if b >= u64::from(width) {
                Out::None
            } else {
                u32::try_from(b)
                    .ok()
                    .and_then(|s| a.checked_shr(s))
                    .map_or(Out::None, bounded)
            }
        }
        Op::Mix => a
            .checked_add(b)
            .filter(|s| *s <= max)
            .and_then(|s| s.checked_mul(c))
            .map_or(Out::None, bounded),
    }
}

fn eval_panic(op: Op, width: u32, max: u64, a: u64, b: u64, c: u64) -> Out {
    if width < 64 {
        return match eval_chk(op, width, max, a, b, c) {
            Out::Val(v) => Out::Val(v),
            Out::None | Out::Panic => Out::Panic,
        };
    }
    let res = catch_unwind(AssertUnwindSafe(|| match op {
        Op::Add => a.strict_add(b),
        Op::Sub => a.strict_sub(b),
        Op::Mul => a.strict_mul(b),
        Op::Div => a.strict_div(b),
        Op::Shl => a.strict_shl(u32::try_from(b).unwrap_or(u32::MAX)),
        Op::Shr => a.strict_shr(u32::try_from(b).unwrap_or(u32::MAX)),
        Op::Mix => a.strict_add(b).strict_mul(c),
    }));
    res.map_or(Out::Panic, Out::Val)
}

fn eval_into(line: &str, out: &mut impl Write) -> io::Result<bool> {
    let mut it = line.split_whitespace();
    let Some(mode) = it.next().and_then(parse_mode) else {
        return Ok(false);
    };
    let Some(width) = it.next().and_then(|s| s.parse::<u32>().ok()) else {
        return Ok(false);
    };
    let Some(max) = max_for_width(width) else {
        return Ok(false);
    };
    let Some(op) = it.next().and_then(parse_op) else {
        return Ok(false);
    };
    let Some(a) = parse_u64(&mut it) else {
        return Ok(false);
    };
    let Some(b) = parse_u64(&mut it) else {
        return Ok(false);
    };
    let c = if matches!(op, Op::Mix) {
        let Some(v) = parse_u64(&mut it) else {
            return Ok(false);
        };
        v
    } else {
        0
    };
    if it.next().is_some() || a > max || b > max || c > max {
        return Ok(false);
    }
    let val = match mode {
        Mode::Wrap => eval_wrap(op, width, max, a, b, c),
        Mode::Sat => eval_sat(op, width, max, a, b, c),
        Mode::Chk => eval_chk(op, width, max, a, b, c),
        Mode::Panic => eval_panic(op, width, max, a, b, c),
    };
    match val {
        Out::Val(v) => writeln!(out, "val {v}")?,
        Out::None => out.write_all(b"none\n")?,
        Out::Panic => out.write_all(b"panic\n")?,
    }
    Ok(true)
}

fn main() -> ExitCode {
    set_hook(Box::new(|_| {}));
    let mut stdin = io::stdin().lock();
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut line = String::new();
    loop {
        line.clear();
        match stdin.read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {
                let s = line.trim();
                if s.is_empty() {
                    continue;
                }
                if !matches!(eval_into(s, &mut out), Ok(true)) {
                    let _ = out.flush();
                    return ExitCode::FAILURE;
                }
            }
            Err(_) => {
                let _ = out.flush();
                return ExitCode::FAILURE;
            }
        }
    }
    if out.flush().is_err() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

#[cfg(test)]
mod tests {
    use super::eval_into;

    fn eval(line: &str) -> Option<String> {
        let mut buf = Vec::new();
        match eval_into(line, &mut buf) {
            Ok(true) => String::from_utf8(buf)
                .ok()
                .map(|s| s.trim_end_matches('\n').to_owned()),
            Ok(false) | Err(_) => None,
        }
    }

    #[test]
    fn exhaustive_u2_and_u64_boundaries_and_refusals() {
        for a in 0_u64..=3 {
            for b in 0_u64..=3 {
                assert_eq!(
                    eval(&format!("wrap 2 add {a} {b}")),
                    Some(format!("val {}", (a.wrapping_add(b)) & 3))
                );
                assert_eq!(
                    eval(&format!("sat 2 add {a} {b}")),
                    Some(format!("val {}", (a.saturating_add(b)).min(3)))
                );
                let chk_add = if a.saturating_add(b) <= 3 {
                    format!("val {}", a.saturating_add(b))
                } else {
                    String::from("none")
                };
                let panic_add = if a.saturating_add(b) <= 3 {
                    format!("val {}", a.saturating_add(b))
                } else {
                    String::from("panic")
                };
                assert_eq!(eval(&format!("chk 2 add {a} {b}")), Some(chk_add));
                assert_eq!(eval(&format!("panic 2 add {a} {b}")), Some(panic_add));
            }
        }
        let cases: &[(&str, &str)] = &[
            ("wrap 64 add 18446744073709551615 1", "val 0"),
            (
                "sat 64 add 18446744073709551615 1",
                "val 18446744073709551615",
            ),
            ("chk 64 add 18446744073709551615 1", "none"),
            ("panic 64 add 18446744073709551615 1", "panic"),
            ("wrap 64 sub 0 1", "val 18446744073709551615"),
            ("sat 64 sub 0 1", "val 0"),
            ("chk 64 sub 0 1", "none"),
            ("panic 64 sub 0 1", "panic"),
            ("wrap 64 mul 9223372036854775808 2", "val 0"),
            (
                "sat 64 mul 9223372036854775808 2",
                "val 18446744073709551615",
            ),
            ("chk 64 mul 9223372036854775808 2", "none"),
            ("panic 64 mul 9223372036854775808 2", "panic"),
            ("chk 64 div 7 0", "none"),
            ("panic 64 div 7 0", "panic"),
            ("wrap 64 div 7 0", "panic"),
            ("sat 64 div 7 0", "panic"),
            ("wrap 64 shl 1 64", "val 1"),
            ("sat 64 shl 1 64", "val 18446744073709551615"),
            ("chk 64 shl 1 64", "none"),
            ("panic 64 shl 1 64", "panic"),
            ("wrap 64 shr 9007199254740993 64", "val 9007199254740993"),
            ("sat 64 shr 9007199254740993 64", "val 0"),
            ("chk 64 shr 9007199254740993 64", "none"),
            ("panic 64 shr 9007199254740993 64", "panic"),
            ("wrap 64 mix 18446744073709551615 1 2", "val 0"),
            (
                "sat 64 mix 18446744073709551615 1 2",
                "val 18446744073709551615",
            ),
            ("chk 64 mix 18446744073709551615 1 2", "none"),
            ("panic 64 mix 18446744073709551615 1 2", "panic"),
            ("chk 64 add 9007199254740992 1", "val 9007199254740993"),
        ];
        for &(input, expected) in cases {
            assert_eq!(eval(input).as_deref(), Some(expected), "{input}");
        }
        for bad in [
            "",
            "unknown 64 add 1 2",
            "wrap 3 add 1 2",
            "wrap 2 add 4 0",
            "wrap 64 add 1 2 extra",
            "wrap 64 mix 1 2",
            "wrap 64 mix 1 2 3 4",
        ] {
            assert_eq!(eval(bad), None, "{bad}");
        }
    }
}
