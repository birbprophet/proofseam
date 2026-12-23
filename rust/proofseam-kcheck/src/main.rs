#![forbid(unsafe_code)]

mod json;
mod ndjson;

use std::fs::File;
use std::io::{self, BufReader, Write};
use std::process::ExitCode;
use std::str::FromStr;

use proofseam_kcheck_core::limits::{DEFAULT_MAX_EXPORT_NODES, Limits};
use proofseam_kcheck_core::policy::{AxiomPolicy, STANDARD_AXIOMS};

use proofseam_kcheck_core::nbe::Switches;

use crate::ndjson::{CheckError, CheckErrorKind, Engine, StreamSummary, check_ndjson_stream};

struct CliArgs {
    input: String,
    parse_only: bool,
    strict_axioms: bool,
    allowed_axioms: Vec<String>,
    limits: Limits,
    engine: Engine,
    show_help: bool,
}

const LIMITS: Limits = Limits {
    max_depth: 1 << 15,
    ..Limits::DEFAULT
};
const READ_BUFFER: usize = 1 << 18;
const STACK_BASE: usize = 8 << 20;
const STACK_PER_DEPTH: usize = 8 << 10;

fn parse_limit<T: FromStr + PartialOrd + From<u8>>(flag: &str, raw: &str) -> Result<T, String> {
    raw.parse()
        .ok()
        .filter(|value| *value > T::from(0))
        .ok_or_else(|| format!("{flag} requires a positive integer in range"))
}

fn set_limit(limits: &mut Limits, flag: &str, raw: &str) -> Result<(), String> {
    match flag {
        "--max-steps" => limits.max_steps = parse_limit(flag, raw)?,
        "--max-depth" => limits.max_depth = parse_limit(flag, raw)?,
        _ => limits.max_nodes = parse_limit(flag, raw)?,
    }
    Ok(())
}

struct NbeArgs {
    switches: Option<Switches>,
    export: u32,
}

impl NbeArgs {
    fn accept(&mut self, arg: &str) -> Result<bool, String> {
        if arg == "--nbe" {
            self.switches = Some(Switches::ALL);
        } else if let Some(mask) = arg.strip_prefix("--nbe-caches=") {
            let mask = mask
                .parse()
                .map_err(|_| String::from("--nbe-caches requires a bit mask"))?;
            self.switches = Some(Switches(mask));
        } else if let Some(raw) = arg.strip_prefix("--max-export-nodes=") {
            self.export = parse_limit("--max-export-nodes", raw)?;
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    fn engine(&self) -> Engine {
        self.switches.map_or(Engine::Current, |switches| {
            Engine::Nbe(switches, self.export)
        })
    }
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
    let mut nbe = NbeArgs {
        switches: None,
        export: DEFAULT_MAX_EXPORT_NODES,
    };
    let mut show_help = false;
    let mut iter = args.into_iter();
    let _ = iter.next();
    while let Some(arg) = iter.next() {
        if nbe.accept(&arg)? {
            continue;
        }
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
                set_limit(&mut limits, &arg, &value)?;
            }
            _ if let Some((flag @ ("--max-steps" | "--max-depth" | "--max-nodes"), raw)) =
                arg.split_once('=') =>
            {
                set_limit(&mut limits, flag, raw)?;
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
    let engine = nbe.engine();
    if show_help {
        return Ok(CliArgs {
            input: String::new(),
            parse_only,
            strict_axioms,
            allowed_axioms,
            limits,
            engine,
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
        engine,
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
            "usage: proofseam-kcheck [--parse-only] [--strict-axioms] [--allow-axiom <name>]... [--max-steps <n>] [--max-depth <n>] [--max-nodes <n>] (<file>|-)",
        );
        return ExitCode::SUCCESS;
    }
    let stack = usize::try_from(args.limits.max_depth)
        .unwrap_or(usize::MAX)
        .saturating_mul(STACK_PER_DEPTH)
        .saturating_add(STACK_BASE);
    let outcome = std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || check_input(&args))
        .map(std::thread::JoinHandle::join);
    #[cfg(feature = "attribution")]
    for (name, count) in proofseam_kcheck_core::nbe::tally::totals() {
        write_line_stderr(&format!("{count:>14} {name}"));
    }
    match outcome {
        Ok(Ok(result)) => report(result),
        Ok(Err(_)) => {
            write_line_stderr("error: checker thread failed");
            ExitCode::from(2)
        }
        Err(err) => {
            write_line_stderr(&format!(
                "error: failed to reserve {stack} stack bytes: {err}"
            ));
            ExitCode::from(2)
        }
    }
}

fn check_input(args: &CliArgs) -> Result<StreamSummary, CheckError> {
    let policy = build_policy(args.strict_axioms, &args.allowed_axioms);
    if args.input == "-" {
        let reader = BufReader::with_capacity(READ_BUFFER, io::stdin().lock());
        return check_ndjson_stream(reader, policy, args.limits, args.parse_only, args.engine);
    }
    let file = File::open(&args.input).map_err(|err| CheckError {
        kind: CheckErrorKind::Io,
        line: 0,
        message: format!("failed to open {}: {err}", args.input),
    })?;
    let reader = BufReader::with_capacity(READ_BUFFER, file);
    check_ndjson_stream(reader, policy, args.limits, args.parse_only, args.engine)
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
                CheckErrorKind::Policy => ExitCode::from(3),
                CheckErrorKind::Parse | CheckErrorKind::TypeCheck | CheckErrorKind::Duplicate => {
                    ExitCode::from(1)
                }
            }
        }
    }
}
