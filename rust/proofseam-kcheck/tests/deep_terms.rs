use std::fmt::Write as _;
use std::io::{ErrorKind, Write as _};
use std::process::{Command, Output, Stdio};
use std::thread;

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4","githash":"0"}}}"#;
const DEPTH_LIMIT: &str = "kernel recursion depth limit exceeded";

type Result<T> = std::result::Result<T, String>;

fn check(stream: &str, limits: &[&str]) -> Result<std::result::Result<(), String>> {
    let axioms = ["A", "T", "R", "P", "l", "c"].map(|name| format!("--allow-axiom={name}"));
    let mut child = Command::new(env!("CARGO_BIN_EXE_proofseam-kcheck"))
        .args(limits)
        .arg("-")
        .args(axioms)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| err.to_string())?;
    let mut input = child.stdin.take().ok_or("missing stdin")?;
    match input.write_all(stream.as_bytes()) {
        Err(err) if err.kind() != ErrorKind::BrokenPipe => return Err(err.to_string()),
        _ => drop(input),
    }
    let Output { status, stderr, .. } = child.wait_with_output().map_err(|err| err.to_string())?;
    let message = String::from_utf8_lossy(&stderr).into_owned();
    match status.code() {
        Some(0) => Ok(Ok(())),
        Some(1) => Ok(Err(message)),
        code => Err(format!("checker ended with {code:?}: {message}")),
    }
}

struct Lines {
    text: String,
    next: usize,
}

impl Lines {
    fn push(&mut self, node: &str) -> usize {
        let id = self.next;
        let _ = writeln!(self.text, "{{\"ie\":{id},{node}}}");
        self.next = id.saturating_add(1);
        id
    }

    fn constant(&mut self, name: usize, levels: &str) -> usize {
        self.push(&format!("\"const\":{{\"name\":{name},\"us\":[{levels}]}}"))
    }

    fn apply(&mut self, head: usize, args: &[usize]) -> usize {
        args.iter().fold(head, |head, arg| {
            self.push(&format!("\"app\":{{\"fn\":{head},\"arg\":{arg}}}"))
        })
    }

    fn bind(&mut self, kind: &str, ty: usize, body: usize) -> usize {
        self.push(&format!(
            "\"{kind}\":{{\"name\":0,\"type\":{ty},\"body\":{body},\"binderInfo\":\"default\"}}"
        ))
    }
}

fn nested(shape: usize, depth: usize) -> String {
    let mut lines = Lines {
        text: format!("{META}\n{{\"il\":1,\"succ\":0}}\n"),
        next: 0,
    };
    let mut names = 0_usize;
    let mut axiom = |lines: &mut Lines, name: &str, ty: usize| {
        names = names.saturating_add(1);
        let _ = writeln!(
            lines.text,
            "{{\"in\":{names},\"str\":{{\"pre\":0,\"str\":\"{name}\"}}}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{names},\"type\":{ty}}}}}"
        );
        lines.constant(names, "")
    };
    let sort = lines.push("\"sort\":1");
    let a = axiom(&mut lines, "A", sort);
    let point = axiom(&mut lines, "l", a);
    let map = lines.bind("forallE", a, a);
    let f = axiom(&mut lines, "R", map);
    let higher = lines.bind("forallE", map, a);
    let g = axiom(&mut lines, "T", higher);
    let var = lines.push("\"bvar\":0");
    let identity = lines.bind("lam", a, var);
    let mut term = match shape {
        0 => a,
        1 => var,
        _ => point,
    };
    for _ in 0..depth {
        term = match shape {
            0 => lines.bind("forallE", term, a),
            1 | 2 => lines.apply(f, &[term]),
            3 => {
                let inner = lines.bind("lam", a, term);
                lines.apply(g, &[inner])
            }
            4 => lines.apply(identity, &[term]),
            _ => {
                let bound = lines.push(&format!(
                    "\"letE\":{{\"body\":{var},\"name\":0,\"nondep\":false,\"type\":{a},\"value\":{term}}}"
                ));
                lines.apply(f, &[bound])
            }
        };
    }
    let (ty, value) = match shape {
        0 => (sort, term),
        1 => (map, lines.bind("lam", a, term)),
        _ => (a, term),
    };
    let _ = writeln!(
        lines.text,
        "{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"deep\"}}}}\n{{\"def\":{{\"all\":[5],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":5,\"safety\":\"safe\",\"type\":{ty},\"value\":{value}}}}}"
    );
    lines.text
}

#[test]
fn nesting_of_thirty_thousand_levels_never_crashes() -> Result<()> {
    let shape = |shape: usize| -> Result<()> {
        let deep = nested(shape, 30_000);
        let parse_only = check(&deep, &["--parse-only"])?;
        let narrow = check(&deep, &["--max-depth", "2000"])?;
        let shallow = check(&nested(shape, 20), &["--max-depth", "2000"])?;
        let default = check(&deep, &[])?;
        let fits = matches!(shape, 0..=2 | 4);
        let limited = |found: &std::result::Result<(), String>| matches!(found, Err(message) if message.contains(DEPTH_LIMIT));
        if parse_only.is_err()
            || shallow.is_err()
            || !limited(&narrow)
            || !(if fits {
                default.is_ok()
            } else {
                limited(&default)
            })
        {
            return Err(format!(
                "shape {shape}: {parse_only:?} {shallow:?} {narrow:?} {default:?}"
            ));
        }
        Ok(())
    };
    let shape = &shape;
    thread::scope(|scope| {
        let mut runs = Vec::new();
        for at in 0..6 {
            runs.push(scope.spawn(move || shape(at)));
        }
        runs.into_iter()
            .try_for_each(|run| run.join().map_err(|_| "worker failed")?)
    })
}

fn ignored_arguments(length: usize) -> String {
    let mut lines = Lines {
        text: format!("{META}\n{{\"il\":1,\"succ\":0}}\n"),
        next: 0,
    };
    for (at, name) in ["A", "l", "c", "R", "P", "first", "check"]
        .into_iter()
        .enumerate()
    {
        let id = at.saturating_add(1);
        let _ = writeln!(
            lines.text,
            "{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"{name}\"}}}}"
        );
    }
    let axiom = |lines: &mut Lines, name: usize, ty: usize| {
        let _ = writeln!(
            lines.text,
            "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{name},\"type\":{ty}}}}}"
        );
        lines.constant(name, "")
    };
    let define = |lines: &mut Lines, name: usize, ty: usize, value: usize| {
        let _ = writeln!(
            lines.text,
            "{{\"def\":{{\"all\":[{name}],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":{name},\"safety\":\"safe\",\"type\":{ty},\"value\":{value}}}}}"
        );
    };
    let (sort, prop) = (lines.push("\"sort\":1"), lines.push("\"sort\":0"));
    let domain = axiom(&mut lines, 1, sort);
    let ends = [axiom(&mut lines, 2, domain), axiom(&mut lines, 3, domain)];
    let map = lines.bind("forallE", domain, domain);
    let step = axiom(&mut lines, 4, map);
    let predicate = lines.bind("forallE", domain, prop);
    let predicate = axiom(&mut lines, 5, predicate);
    let binary = lines.bind("forallE", domain, map);
    let outer = lines.push("\"bvar\":1");
    let inner = lines.bind("lam", domain, outer);
    let first = lines.bind("lam", domain, inner);
    define(&mut lines, 6, binary, first);
    let first = lines.constant(6, "");
    let [from, to] = ends.map(|end| {
        let ignored = lines.apply(step, &[end]);
        let chain = (0..length).fold(ends[0], |chain, _| lines.apply(first, &[chain, ignored]));
        lines.apply(predicate, &[chain])
    });
    let ty = lines.bind("forallE", from, to);
    let var = lines.push("\"bvar\":0");
    let value = lines.bind("lam", from, var);
    define(&mut lines, 7, ty, value);
    lines.text
}

#[test]
fn chains_that_differ_only_in_ignored_arguments_are_equal() -> Result<()> {
    for length in [1, 7, 400, 3_000, 10_000] {
        let found = check(&ignored_arguments(length), &[])?;
        if found.is_err() {
            return Err(format!("length {length}: {found:?}"));
        }
    }
    Ok(())
}
