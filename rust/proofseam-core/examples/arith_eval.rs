#![forbid(unsafe_code)]

use std::io::{self, BufRead, Write};
use std::panic::{catch_unwind, set_hook};
use std::process::ExitCode;

fn evaluate(line: &str, out: &mut impl Write) -> Option<()> {
    let mut fields = line.split_whitespace();
    let mode = fields.next()?;
    let max = match fields.next()? {
        "2" => 3,
        "4" => 15,
        "64" => u64::MAX,
        _ => return None,
    };
    let a = fields.next()?.parse::<u64>().ok()?;
    let b = fields.next()?.parse::<u64>().ok()?;
    if a > max || b > max || fields.next().is_some() {
        return None;
    }
    let result = match mode {
        "wrap" => Some(a.wrapping_add(b) & max),
        "sat" => Some(a.saturating_add(b).min(max)),
        "chk" => a.checked_add(b).filter(|v| *v <= max),
        "panic" => catch_unwind(|| a.strict_add(b)).ok().filter(|v| *v <= max),
        _ => return None,
    };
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
