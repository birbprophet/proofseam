#![forbid(unsafe_code)]

mod json;
mod ndjson;

use std::fs::File;
use std::io::{self, BufReader, Write};
use std::process::ExitCode;

use proofseam_kcheck_core::policy::{AxiomPolicy, STANDARD_AXIOMS};

use crate::ndjson::{CheckErrorKind, check_ndjson_stream};

struct CliArgs {
    input: String,
    parse_only: bool,
    strict_axioms: bool,
    allowed_axioms: Vec<String>,
    show_help: bool,
}

fn parse_args<I>(args: I) -> Result<CliArgs, String>
where
    I: IntoIterator<Item = String>,
{
    let mut input: Option<String> = None;
    let mut parse_only = false;
    let mut strict_axioms = false;
    let mut allowed_axioms = Vec::new();
    let mut show_help = false;
    let mut iter = args.into_iter();
    let _ = iter.next();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                show_help = true;
            }
            "--parse-only" => {
                parse_only = true;
            }
            "--strict-axioms" => {
                strict_axioms = true;
            }
            "--allow-axiom" => {
                let name = iter
                    .next()
                    .ok_or_else(|| String::from("--allow-axiom requires a name"))?;
                if name.is_empty() {
                    return Err(String::from("--allow-axiom name must not be empty"));
                }
                allowed_axioms.push(name);
            }
            _ if arg.starts_with("--allow-axiom=") => {
                let name = arg
                    .strip_prefix("--allow-axiom=")
                    .ok_or_else(|| String::from("invalid --allow-axiom argument"))?;
                if name.is_empty() {
                    return Err(String::from("--allow-axiom name must not be empty"));
                }
                allowed_axioms.push(name.to_string());
            }
            "-" => {
                if input.is_some() {
                    return Err(String::from("only one input path may be specified"));
                }
                input = Some(arg);
            }
            _ if arg.starts_with('-') => {
                return Err(format!("unknown option: {arg}"));
            }
            _ => {
                if input.is_some() {
                    return Err(String::from("only one input path may be specified"));
                }
                input = Some(arg);
            }
        }
    }
    if show_help {
        return Ok(CliArgs {
            input: String::new(),
            parse_only,
            strict_axioms,
            allowed_axioms,
            show_help: true,
        });
    }
    let Some(path) = input else {
        return Err(String::from("missing input path (use '-' for stdin)"));
    };
    Ok(CliArgs {
        input: path,
        parse_only,
        strict_axioms,
        allowed_axioms,
        show_help: false,
    })
}

fn build_policy(strict_axioms: bool, allowed_axioms: &[String]) -> AxiomPolicy {
    if strict_axioms {
        if allowed_axioms.is_empty() {
            AxiomPolicy::strict()
        } else {
            AxiomPolicy::custom(allowed_axioms.iter().cloned())
        }
    } else if allowed_axioms.is_empty() {
        AxiomPolicy::standard()
    } else {
        let mut combined: Vec<String> = STANDARD_AXIOMS
            .into_iter()
            .map(ToString::to_string)
            .collect();
        combined.extend(allowed_axioms.iter().cloned());
        AxiomPolicy::custom(combined)
    }
}

fn write_line_stdout(text: &str) {
    let mut out = io::stdout().lock();
    let _ = out.write_all(text.as_bytes());
    let _ = out.write_all(b"\n");
    let _ = out.flush();
}

fn write_line_stderr(text: &str) {
    let mut err = io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.write_all(b"\n");
    let _ = err.flush();
}

fn main() -> ExitCode {
    let args = match parse_args(std::env::args()) {
        Ok(parsed) => parsed,
        Err(msg) => {
            write_line_stderr(&format!("error: {msg}"));
            return ExitCode::from(2);
        }
    };
    if args.show_help {
        write_line_stdout(
            "usage: proofseam-kcheck [--parse-only] [--strict-axioms] [--allow-axiom <name>]... (<file>|-)",
        );
        return ExitCode::SUCCESS;
    }
    let policy = build_policy(args.strict_axioms, &args.allowed_axioms);
    let result = if args.input == "-" {
        let stdin = io::stdin().lock();
        check_ndjson_stream(stdin, policy, args.parse_only)
    } else {
        match File::open(&args.input) {
            Ok(file) => check_ndjson_stream(BufReader::new(file), policy, args.parse_only),
            Err(err) => {
                write_line_stderr(&format!("error: failed to open {}: {err}", args.input));
                return ExitCode::from(2);
            }
        }
    };
    match result {
        Ok(summary) => {
            let c = summary.counts;
            write_line_stdout(&format!(
                "ok format={} lean={} names={} levels={} exprs={} decls={} axioms={} defs={} thms={} opaques={} quots={} inductives={} ctors={} recs={}",
                summary.format_version,
                summary.lean_version,
                summary.names_count,
                summary.levels_count,
                summary.exprs_count,
                summary.total_decls,
                c.axioms,
                c.definitions,
                c.theorems,
                c.opaques,
                c.quots,
                c.inductives,
                c.constructors,
                c.recursors
            ));
            ExitCode::SUCCESS
        }
        Err(err) => {
            write_line_stderr(&format!("error: {err}"));
            match err.kind {
                CheckErrorKind::Io => ExitCode::from(2),
                CheckErrorKind::Policy => ExitCode::from(3),
                CheckErrorKind::Parse | CheckErrorKind::TypeCheck | CheckErrorKind::Duplicate => {
                    ExitCode::from(1)
                }
            }
        }
    }
}
