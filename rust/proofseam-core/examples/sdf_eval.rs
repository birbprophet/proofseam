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

fn opt<T: std::fmt::Display>(v: Option<T>) -> String {
    v.map_or_else(|| String::from("none"), |n| format!("some {n}"))
}

fn opt_v(v: Option<Vec3>) -> String {
    v.map_or_else(
        || String::from("none"),
        |p| format!("some {} {} {}", p.x, p.y, p.z),
    )
}

fn eval(line: &str) -> Option<String> {
    let mut it = line.split_whitespace();
    let out = match it.next()? {
        "abs" => opt(abs_i64(ni(&mut it)?)),
        "neg" => opt_v(nv(&mut it)?.checked_neg()),
        "tr" => opt_v(translate(nv(&mut it)?, nv(&mut it)?)),
        "isqrt" => isqrt_u64(nu(&mut it)?).to_string(),
        "nsq" => opt(norm_sq_u64(nv(&mut it)?)),
        "sphsq" => opt(sd_sphere_sq(nv(&mut it)?, nu(&mut it)?)),
        "sph" => opt(sd_sphere(nv(&mut it)?, nu(&mut it)?)),
        "box" => opt(sd_box(nv(&mut it)?, nv(&mut it)?)),
        "plane" => opt(sd_plane(nv(&mut it)?, nv(&mut it)?, ni(&mut it)?)),
        "un" => op_union(ni(&mut it)?, ni(&mut it)?).to_string(),
        "in" => op_intersect(ni(&mut it)?, ni(&mut it)?).to_string(),
        "sub" => opt(op_subtract(ni(&mut it)?, ni(&mut it)?)),
        "sun" => opt(op_smooth_union_approx(
            ni(&mut it)?,
            ni(&mut it)?,
            ni(&mut it)?,
        )),
        _ => return None,
    };
    if it.next().is_some() {
        return None;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::eval;

    #[test]
    fn rejects_trailing_garbage_tokens() {
        assert_eq!(eval("abs -5"), Some(String::from("some 5")));
        assert_eq!(eval("abs -5 extra"), None);
        assert_eq!(eval("isqrt 16 trailing"), None);
        assert_eq!(eval("un 1 2 3"), None);
        assert_eq!(eval("sun 10 14 16 junk"), None);
    }
}

fn main() -> ExitCode {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let Ok(line) = line else {
            return ExitCode::FAILURE;
        };
        let s = line.trim();
        if s.is_empty() {
            continue;
        }
        let Some(res) = eval(s) else {
            return ExitCode::FAILURE;
        };
        if writeln!(out, "{res}").is_err() {
            return ExitCode::FAILURE;
        }
    }
    if out.flush().is_err() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
