#![forbid(unsafe_code)]

use proofseam_core::{bps_mul_ceil_u64, bps_mul_floor_u64, bps_mul_round_u64, ceil_div_u64};
use std::io::{self, BufRead, Write};
use std::panic::{catch_unwind, set_hook};
use std::process::ExitCode;

fn eval_op(op: &str, mode: &str, width: &str, max: u64, a: u64, b: u64) -> Result<Option<u64>, ()> {
    match op {
        "add" => Ok(match mode {
            "wrap" => Some(a.wrapping_add(b) & max),
            "sat" => Some(a.saturating_add(b).min(max)),
            "chk" => a.checked_add(b).filter(|v| *v <= max),
            "panic" => catch_unwind(|| a.strict_add(b)).ok().filter(|v| *v <= max),
            _ => return Err(()),
        }),
        "sub" => Ok(match mode {
            "wrap" => Some(a.wrapping_sub(b) & max),
            "sat" => Some(a.saturating_sub(b).min(max)),
            "chk" => a.checked_sub(b).filter(|v| *v <= max),
            "panic" => catch_unwind(|| a.strict_sub(b)).ok().filter(|v| *v <= max),
            _ => return Err(()),
        }),
        "mul" => Ok(match mode {
            "wrap" => Some(a.wrapping_mul(b) & max),
            "sat" => Some(a.saturating_mul(b).min(max)),
            "chk" => a.checked_mul(b).filter(|v| *v <= max),
            "panic" => catch_unwind(|| a.strict_mul(b)).ok().filter(|v| *v <= max),
            _ => return Err(()),
        }),
        "div" => Ok(match mode {
            "wrap" => Some(a.checked_div(b).unwrap_or(0) & max),
            "sat" => Some(a.checked_div(b).unwrap_or(0).min(max)),
            "chk" => a.checked_div(b).filter(|v| *v <= max),
            "panic" => catch_unwind(|| a.strict_div(b)).ok().filter(|v| *v <= max),
            _ => return Err(()),
        }),
        "ceil_div" if width == "64" && mode == "chk" => Ok(ceil_div_u64(a, b)),
        "bps_floor" if width == "64" && mode == "chk" => Ok(bps_mul_floor_u64(a, b)),
        "bps_ceil" if width == "64" && mode == "chk" => Ok(bps_mul_ceil_u64(a, b)),
        "bps_round" if width == "64" && mode == "chk" => Ok(bps_mul_round_u64(a, b)),
        _ => Err(()),
    }
}

fn evaluate(line: &str, out: &mut impl Write) -> Option<()> {
    let parts: Vec<&str> = line.split_whitespace().collect();
    let (op, mode, width, raw_a, raw_b) = match parts.as_slice() {
        [mode, width, a, b] => ("add", *mode, *width, *a, *b),
        [op, mode, width, a, b] => (*op, *mode, *width, *a, *b),
        _ => return None,
    };
    let max = match width {
        "2" => 3,
        "4" => 15,
        "64" => u64::MAX,
        _ => return None,
    };
    let a = raw_a.parse::<u64>().ok()?;
    let b = raw_b.parse::<u64>().ok()?;
    if a > max || b > max {
        return None;
    }
    let result = eval_op(op, mode, width, max, a, b).ok()?;
    match result {
        Some(v) => writeln!(out, "{v}"),
        None if mode == "chk" => writeln!(out, "none"),
        None => writeln!(out, "panic"),
    }
    .ok()
}

fn main() -> ExitCode {
    set_hook(Box::new(|_| {}));
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        if line.ok().and_then(|s| evaluate(&s, &mut out)).is_none() {
            return ExitCode::FAILURE;
        }
    }
    if out.flush().is_ok() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
