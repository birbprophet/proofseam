#![forbid(unsafe_code)]

use std::io::{self, BufRead, Write};
use std::process::ExitCode;

use proofseam_core::sdf::{
    Vec3, abs_i64, isqrt_u64, norm_sq_u64, op_intersect, op_smooth_union_approx, op_subtract,
    op_union, sd_box, sd_plane, sd_sphere, sd_sphere_sq, translate,
};

fn ni<'a>(it: &mut impl Iterator<Item = &'a str>) -> Option<i64> {
    it.next()?.parse().ok()
}

fn nu<'a>(it: &mut impl Iterator<Item = &'a str>) -> Option<u64> {
    it.next()?.parse().ok()
}

fn nv<'a>(it: &mut impl Iterator<Item = &'a str>) -> Option<Vec3> {
    Some(Vec3::new(ni(it)?, ni(it)?, ni(it)?))
}

fn write_opt<T: std::fmt::Display>(out: &mut impl Write, v: Option<T>) -> io::Result<()> {
    match v {
        Some(n) => writeln!(out, "some {n}"),
        None => out.write_all(b"none\n"),
    }
}

fn write_opt_v(out: &mut impl Write, v: Option<Vec3>) -> io::Result<()> {
    match v {
        Some(p) => writeln!(out, "some {} {} {}", p.x, p.y, p.z),
        None => out.write_all(b"none\n"),
    }
}

enum Out {
    OptI(Option<i64>),
    OptU(Option<u64>),
    OptV(Option<Vec3>),
    I(i64),
    U(u64),
}

fn eval_into(line: &str, out: &mut impl Write) -> io::Result<bool> {
    let mut it = line.split_whitespace();
    let Some(op) = it.next() else {
        return Ok(false);
    };
    let Some(val) = (match op {
        "abs" => ni(&mut it).map(|a| Out::OptI(abs_i64(a))),
        "neg" => nv(&mut it).map(|p| Out::OptV(p.checked_neg())),
        "tr" => nv(&mut it).and_then(|p| nv(&mut it).map(|o| Out::OptV(translate(p, o)))),
        "isqrt" => nu(&mut it).map(|n| Out::U(isqrt_u64(n))),
        "nsq" => nv(&mut it).map(|p| Out::OptU(norm_sq_u64(p))),
        "sphsq" => nv(&mut it).and_then(|p| nu(&mut it).map(|r| Out::OptI(sd_sphere_sq(p, r)))),
        "sph" => nv(&mut it).and_then(|p| nu(&mut it).map(|r| Out::OptI(sd_sphere(p, r)))),
        "box" => nv(&mut it).and_then(|p| nv(&mut it).map(|b| Out::OptI(sd_box(p, b)))),
        "plane" => nv(&mut it).and_then(|p| {
            nv(&mut it).and_then(|n| ni(&mut it).map(|d| Out::OptI(sd_plane(p, n, d))))
        }),
        "un" => ni(&mut it).and_then(|a| ni(&mut it).map(|b| Out::I(op_union(a, b)))),
        "in" => ni(&mut it).and_then(|a| ni(&mut it).map(|b| Out::I(op_intersect(a, b)))),
        "sub" => ni(&mut it).and_then(|a| ni(&mut it).map(|b| Out::OptI(op_subtract(a, b)))),
        "sun" => ni(&mut it).and_then(|a| {
            ni(&mut it)
                .and_then(|b| ni(&mut it).map(|k| Out::OptI(op_smooth_union_approx(a, b, k))))
        }),
        _ => None,
    }) else {
        return Ok(false);
    };
    if it.next().is_some() {
        return Ok(false);
    }
    match val {
        Out::OptI(v) => write_opt(out, v)?,
        Out::OptU(v) => write_opt(out, v)?,
        Out::OptV(v) => write_opt_v(out, v)?,
        Out::I(v) => writeln!(out, "{v}")?,
        Out::U(v) => writeln!(out, "{v}")?,
    }
    Ok(true)
}

#[cfg(test)]
fn eval(line: &str) -> Option<String> {
    let mut buf = Vec::new();
    match eval_into(line, &mut buf) {
        Ok(true) => {
            let s = String::from_utf8(buf).ok()?;
            Some(s.trim_end_matches('\n').to_owned())
        }
        Ok(false) | Err(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::eval;

    #[test]
    fn exhaustive_opcode_arity_and_trailing_token_refusal() {
        for line in [
            "abs -5 extra",
            "isqrt 16 trailing",
            "un 1 2 3",
            "sun 10 14 16 junk",
        ] {
            assert_eq!(eval(line), None);
        }
        for x in [i64::MIN, -5, i64::MAX].into_iter().chain(-64..=64) {
            let expected = if x == i64::MIN {
                String::from("none")
            } else {
                format!("some {}", x.unsigned_abs())
            };
            assert_eq!(eval(&format!("abs {x}")), Some(expected));
            assert_eq!(eval(&format!("abs {x} 1")), None);
        }
        for root in (1_u64..=128).chain([1024, 65535, u64::from(u32::MAX)]) {
            let square = root * root;
            for (n, expected) in [(square - 1, root - 1), (square, root), (square + 1, root)] {
                assert_eq!(eval(&format!("isqrt {n}")), Some(expected.to_string()));
            }
        }
        let opcodes: &[(&str, usize, &str)] = &[
            ("abs", 1, "some 0"),
            ("neg", 3, "some 0 -1 -2"),
            ("tr", 6, "some -3 -3 -3"),
            ("isqrt", 1, "0"),
            ("nsq", 3, "some 5"),
            ("sphsq", 4, "some -4"),
            ("sph", 4, "some -1"),
            ("box", 6, "some -3"),
            ("plane", 7, "some 20"),
            ("un", 2, "0"),
            ("in", 2, "1"),
            ("sub", 2, "some 0"),
            ("sun", 3, "some 0"),
        ];
        assert_eq!(eval(""), None);
        assert_eq!(eval("unknown 1 2"), None);
        for &(op, arity, expected) in opcodes {
            let mut valid = String::from(op);
            for i in 0..arity {
                valid.push(' ');
                valid.push_str(&i.to_string());
            }
            assert_eq!(eval(&valid).as_deref(), Some(expected), "{valid}");
            assert_eq!(eval(&format!("{valid} 0")), None);

            let mut extra = valid.clone();
            extra.push_str(" extra");
            assert_eq!(eval(&extra), None, "trailing token accepted: {extra}");

            let mut truncated = String::from(op);
            for i in 0..arity.saturating_sub(1) {
                truncated.push(' ');
                truncated.push_str(&i.to_string());
            }
            assert_eq!(
                eval(&truncated),
                None,
                "truncated opcode accepted: {truncated}"
            );
        }
    }
}

fn main() -> ExitCode {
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
