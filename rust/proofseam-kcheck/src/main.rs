#![forbid(unsafe_code)]

mod json;
mod ndjson;

#[cfg(feature = "mimalloc")]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

use std::fs::File;
use std::io::{self, Write};
use std::process::ExitCode;
use std::str::FromStr;

use proofseam_kcheck_core::limits::{DEFAULT_MAX_EXPORT_NODES, Limits};
use proofseam_kcheck_core::policy::{AxiomPolicy, STANDARD_AXIOMS};

use crate::ndjson::{
    CheckError, CheckErrorKind, Pool, StreamSummary, check_ndjson_file, check_ndjson_stream,
    stack_for,
};

struct CliArgs {
    input: String,
    parse_only: bool,
    strict_axioms: bool,
    allowed_axioms: Vec<String>,
    limits: Limits,
    max_export: u32,
    jobs: usize,
    show_help: bool,
}

const LIMITS: Limits = Limits {
    max_depth: 1 << 15,
    ..Limits::DEFAULT
};
const MOST_DEFAULT_JOBS: usize = 8;
const MOST_JOBS: usize = 256;

fn default_jobs() -> usize {
    std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(MOST_DEFAULT_JOBS)
}

fn parse_limit<T: FromStr + PartialOrd + From<u8>>(flag: &str, raw: &str) -> Result<T, String> {
    raw.parse()
        .ok()
        .filter(|value| *value > T::from(0))
        .ok_or_else(|| format!("{flag} requires a positive integer in range"))
}

fn parse_jobs(raw: &str) -> Result<usize, String> {
    raw.parse()
        .ok()
        .filter(|jobs| (1..=MOST_JOBS).contains(jobs))
        .ok_or_else(|| format!("--jobs requires an integer from 1 to {MOST_JOBS}"))
}

fn set_limit(
    limits: &mut Limits,
    max_export: &mut u32,
    flag: &str,
    raw: &str,
) -> Result<(), String> {
    match flag {
        "--max-steps" => limits.max_steps = parse_limit(flag, raw)?,
        "--max-depth" => limits.max_depth = parse_limit(flag, raw)?,
        _ => {
            limits.max_nodes = parse_limit(flag, raw)?;
            *max_export = limits.max_nodes;
        }
    }
    Ok(())
}

fn parse_args<I>(args: I) -> Result<CliArgs, String>
where
    I: IntoIterator<Item = String>,
{
    let mut input: Option<String> = None;
    let mut parse_only = false;
    let mut strict_axioms = false;
    let mut allowed_axioms = Vec::new();
    let mut limits = LIMITS;
    let mut max_export = DEFAULT_MAX_EXPORT_NODES;
    let mut jobs = default_jobs();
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
            "--max-steps" | "--max-depth" | "--max-nodes" => {
                let value = iter
                    .next()
                    .ok_or_else(|| format!("{arg} requires a value"))?;
                set_limit(&mut limits, &mut max_export, &arg, &value)?;
            }
            "--jobs" => {
                let value = iter
                    .next()
                    .ok_or_else(|| format!("{arg} requires a value"))?;
                jobs = parse_jobs(&value)?;
            }
            _ if let Some(value) = arg.strip_prefix("--jobs=") => jobs = parse_jobs(value)?,
            _ if let Some((flag @ ("--max-steps" | "--max-depth" | "--max-nodes"), raw)) =
                arg.split_once('=') =>
            {
                set_limit(&mut limits, &mut max_export, flag, raw)?;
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
            limits,
            max_export,
            jobs,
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
        limits,
        max_export,
        jobs,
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
            "usage: proofseam-kcheck [--parse-only] [--strict-axioms] [--allow-axiom <name>]... [--max-steps <n>] [--max-depth <n>] [--max-nodes <n>] [--jobs <n>] (<file>|-)",
        );
        return ExitCode::SUCCESS;
    }
    #[cfg(feature = "verify-caches")]
    let audited = audit_stride();
    let result = if args.parse_only {
        Some(check_input(&args))
    } else {
        let stack = stack_for(args.limits);
        match std::thread::Builder::new()
            .stack_size(stack)
            .spawn(move || check_input(&args))
            .map(std::thread::JoinHandle::join)
        {
            Ok(Ok(result)) => Some(result),
            Ok(Err(_)) => {
                write_line_stderr("error: checker thread failed");
                None
            }
            Err(err) => {
                write_line_stderr(&format!(
                    "error: failed to reserve {stack} stack bytes: {err}"
                ));
                None
            }
        }
    };
    #[cfg(feature = "attribution")]
    for (name, count) in proofseam_kcheck_core::nbe::tally::totals() {
        write_line_stderr(&format!("{count:>14} {name}"));
    }
    #[cfg(feature = "verify-caches")]
    if audited {
        report_audit();
    }
    result.map_or_else(|| ExitCode::from(2), report)
}

#[cfg(feature = "verify-caches")]
fn audit_stride() -> bool {
    let stride = std::env::var("PROOFSEAM_VERIFY_STRIDE")
        .ok()
        .map(|raw| raw.parse().unwrap_or(1));
    if let Some(stride) = stride {
        proofseam_kcheck_core::nbe::audit::every(stride);
    }
    stride.is_some()
}

#[cfg(feature = "verify-caches")]
fn report_audit() {
    for found in proofseam_kcheck_core::nbe::audit::totals() {
        let (hits, held, open) = (found.hits, found.held, found.open);
        write_line_stderr(&format!(
            "{hits:>14} hits {held:>12} held {open:>10} open  {}",
            found.name
        ));
    }
}

fn check_input(args: &CliArgs) -> Result<StreamSummary, CheckError> {
    let policy = build_policy(args.strict_axioms, &args.allowed_axioms);
    let pool = Pool::new(args.jobs, stack_for(args.limits));
    if args.input == "-" {
        return check_ndjson_stream(
            io::stdin(),
            policy,
            args.limits,
            args.max_export,
            args.parse_only,
            pool,
        );
    }
    let file = File::open(&args.input).map_err(|err| CheckError {
        kind: CheckErrorKind::Io,
        line: 0,
        message: format!("failed to open {}: {err}", args.input),
    })?;
    check_ndjson_file(
        &file,
        policy,
        args.limits,
        args.max_export,
        args.parse_only,
        pool,
    )
}

fn report(result: Result<StreamSummary, CheckError>) -> ExitCode {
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
                CheckErrorKind::Policy(_) => ExitCode::from(3),
                CheckErrorKind::Parse
                | CheckErrorKind::Exporter
                | CheckErrorKind::TypeCheck
                | CheckErrorKind::Limit
                | CheckErrorKind::Duplicate => ExitCode::from(1),
            }
        }
    }
}
