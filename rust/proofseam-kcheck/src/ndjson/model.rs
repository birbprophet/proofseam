use std::fmt::Write as _;
use std::io::{BufRead, BufReader};

use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprId};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::pipeline::{read_blocks, read_serially};
use super::store::{Shared, Store};
use super::tests::META;
use super::tree::Tree;
use super::vectors::STREAMS;
use super::{CheckError, CheckErrorKind, MAX_LINE_BYTES, Pool, StreamState, handle_bytes};
use crate::json::model::{Generator, model};
use crate::json::{JsonBuffers, JsonObject, JsonValue};

type Checked<T> = Result<T, String>;

const NAME: &str = r#"{"in":1,"str":{"pre":0,"str":"x"}}"#;
const REQUIRED: &str = "meta line must contain only|expected expr id|expr id out of bounds|prefix name id|expression limit exceeded\
    |external id limit exceeded|stream did not contain valid UTF-8|missing 'fn' field\
    |missing 'body' field|invalid binderInfo: inst\n|integer overflow for 'bvar'\
    |unexpected field in 'app'|unexpected field in 'lam'|expected string for 'binderInfo'\
    |expected non-negative integer for 'fn'|invalid expr record fields|unknown expr record variant";
const SHAPES: &str = r#"{"app":{"arg":0,"fn":0},"ie":ID}
{"ie":ID,"lam":{"binderInfo":"default","body":0,"name":0,"type":0}}
{"forallE":{"binderInfo":"default","body":0,"name":0,"type":0},"ie":ID}"#;
const BVARS: &str = "{\"bvar\":0,\"ie\":0}\n{\"bvar\":0,\"ie\":1}\n";
const PARTIAL: &str = r#"1|{"app":{"arg":0|{"app":{"arg":0,"fn":0"#;
const INFO: &str = "default|default|default|default|default|default|default|default|default|default|implicit|strictImplicit|instImplicit|inst|";

fn state<S: Store>(store: S, limits: Limits) -> StreamState<S> {
    StreamState::new(
        store,
        AxiomPolicy::strict(),
        limits,
        limits.max_nodes,
        false,
    )
}
fn tree(limits: Limits) -> StreamState<Tree> {
    state(Tree::new(limits), limits)
}
fn shared(limits: Limits) -> StreamState<Shared> {
    state(
        Shared::new(limits, limits.max_nodes, Switches::ALL, Pool::ALONE),
        limits,
    )
}

struct Records {
    open: bool,
    names: usize,
    limit: usize,
    spare: usize,
    ids: Vec<ExprId>,
    nodes: Vec<Expr>,
}

fn field<'a>(obj: &'a JsonObject<'a>, key: &str) -> Checked<&'a JsonValue<'a>> {
    obj.get(key).ok_or_else(|| format!("missing '{key}' field"))
}

fn index(obj: &JsonObject<'_>, key: &str) -> Checked<usize> {
    match field(obj, key)? {
        JsonValue::UInt(n) => {
            usize::try_from(*n).map_err(|_| format!("index overflow for '{key}'"))
        }
        _ => Err(format!("expected non-negative integer for '{key}'")),
    }
}

impl Records {
    fn child(&self, obj: &JsonObject<'_>, key: &str) -> Checked<ExprId> {
        let id = self.ids.get(index(obj, key)?);
        id.copied().ok_or_else(|| "expr id out of bounds".into())
    }

    fn node(&self, kind: &str, value: &JsonValue<'_>) -> Checked<Expr> {
        let JsonValue::Object(obj) = value else {
            return Err(format!("expected object for '{kind}'"));
        };
        if obj.len() > if kind == "app" { 2 } else { 4 } {
            return Err(format!("unexpected field in '{kind}'"));
        }
        if kind == "app" {
            let fn_expr = self.child(obj, "fn")?;
            let arg_expr = self.child(obj, "arg")?;
            return Ok(Expr::App { fn_expr, arg_expr });
        }
        let prefix = index(obj, "name")?;
        if prefix >= self.names {
            return Err(format!("prefix name id {prefix} out of bounds"));
        }
        let (name, binder_info) = (NameId(0), BinderInfo::Default);
        let ty = self.child(obj, "type")?;
        let body = self.child(obj, "body")?;
        let JsonValue::Str(info) = field(obj, "binderInfo")? else {
            return Err("expected string for 'binderInfo'".into());
        };
        if !["default", "implicit", "strictImplicit", "instImplicit"].contains(&&**info) {
            return Err(format!("invalid binderInfo: {info}"));
        }
        Ok(if kind == "lam" {
            Expr::Lam {
                name,
                ty,
                body,
                binder_info,
            }
        } else {
            Expr::Forall {
                name,
                ty,
                body,
                binder_info,
            }
        })
    }

    fn line(&mut self, line: &[u8]) -> Checked<()> {
        let text = std::str::from_utf8(line)
            .map_err(|_| "stream did not contain valid UTF-8")?
            .trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n'));
        if text.is_empty() {
            return Ok(());
        }
        let JsonValue::Object(obj) = model(text)? else {
            return Err("expected JSON object".into());
        };
        if !self.open {
            let message = match obj.len() {
                1 => "missing 'meta' field",
                _ => "meta line must contain only 'meta'",
            };
            return Err(message.into());
        }
        if !obj.contains_key("ie") {
            let message = match obj.len() {
                1 => "unknown record kind",
                _ => "declaration line must contain exactly one key",
            };
            return Err(message.into());
        }
        if obj.len() != 2 {
            return Err("invalid expr record fields".into());
        }
        let (id, expected) = (index(&obj, "ie")?, self.ids.len());
        if id != expected {
            return Err(format!("expected expr id {expected}, got {id}"));
        }
        let node = if obj.contains_key("bvar") {
            let idx = u32::try_from(index(&obj, "bvar")?);
            Expr::BVar(idx.map_err(|_| "integer overflow for 'bvar'")?)
        } else {
            let kinds = ["app", "lam", "forallE"];
            let found = kinds.iter().find_map(|kind| Some((kind, obj.get(kind)?)));
            let (kind, value) = found.ok_or("unknown expr record variant")?;
            self.node(kind, value)?
        };
        let count = self.nodes.len();
        let known = self.nodes.iter().position(|known| *known == node);
        if self.ids.len().saturating_add(self.names) > self.spare {
            return Err("external id limit exceeded".into());
        }
        if self.ids.len() >= self.limit {
            return Err("expression limit exceeded".into());
        }
        if known.is_none() {
            self.nodes.push(node);
        }
        let id = u32::try_from(known.unwrap_or(count)).map_err(|_| "model id")?;
        self.ids.push(ExprId(id));
        Ok(())
    }
}

fn record(generator: &mut Generator, next: usize, open: bool) -> String {
    let mut near = |spread: usize| match generator.below(120) {
        0 => next.saturating_add(generator.below(3)),
        1 => usize::MAX,
        _ => generator.below(spread.max(1)),
    };
    let (a, b, name) = (near(next), near(next), near(2).min(9));
    let id = if generator.below(90) == 0 { a } else { next };
    let info = generator.pick(INFO);
    let binder = format!(r#"{{"binderInfo":"{info}","body":{a},"name":{name},"type":{b}}}"#);
    let line = match generator.below(9) {
        _ if open && next == 0 => format!(r#"{{"bvar":0,"ie":{id}}}"#),
        0 => format!(r#"{{"bvar":{a},"ie":{id}}}"#),
        1 | 2 => format!(r#"{{"ie":{id},"lam":{binder}}}"#),
        3 | 4 => format!(r#"{{"forallE":{binder},"ie":{id}}}"#),
        5 => format!(r#"{{"ie":{id}, "app":{{"fn":{a},"arg":{b}}}}}"#),
        _ => format!(r#"{{"app":{{"arg":{a},"fn":{b}}},"ie":{id}}}"#),
    };
    match generator.below(40) {
        0 => generator.mutate(line),
        1 => line.replace(generator.pick("fn|arg|body|name|type|binderInfo"), "zz"),
        2 => line.replacen('}', ",\"z\":0}", 1),
        3 => line.replace("\"default\"", "0").replace(":0", ":-1"),
        4 => format!("{line}\r"),
        5 => format!("\n \t\n{line}"),
        6 => format!("{}{line}", generator.pick(PARTIAL)),
        _ => line,
    }
}

fn direct_reads(mut state: StreamState<Tree>, stream: &[u8]) -> usize {
    let contents = |state: &StreamState<Tree>| {
        (
            state.store.exprs.len(),
            state.store.export_len(),
            state.free_ids,
        )
    };
    let (mut rest, mut reads) = (stream, 0_usize);
    let limit = usize::try_from(state.env.limits().max_nodes).unwrap_or(0);
    while !rest.is_empty() {
        let (before, full) = (contents(&state), state.store.export_len() >= limit);
        if let Some(next) = state.read_record(rest) {
            assert!(!full, "read a record into a full arena");
            rest = next;
            reads = reads.saturating_add(1);
            continue;
        }
        assert_eq!(contents(&state), before, "stepping aside left a change");
        let mut lines = rest.splitn(2, |&b| b == b'\n');
        let line = lines.next().unwrap_or_default();
        rest = lines.next().unwrap_or_default();
        if handle_bytes(&mut state, 0, line, &mut JsonBuffers::default()).is_err() {
            break;
        }
    }
    reads
}

fn decoded(state: &mut StreamState<Tree>) -> (Vec<ExprId>, Vec<Expr>) {
    let exports = 0..state.store.export_len();
    let ids = exports.map_while(|index| {
        let id = state.store.export_id(index)?;
        let closed = state.store.export_is_closed(id);
        let term = state.store.resolve_type(id)?;
        assert_eq!(closed, state.store.exprs.is_closed(term), "export {index}");
        Some(term)
    });
    let ids = ids.collect();
    let nodes = (0..)
        .map_while(|id| state.store.exprs.get(ExprId(id)))
        .collect();
    (ids, nodes)
}

fn compare(stream: &[u8], open: bool, [names, limit, spare, size]: [usize; 4]) -> (String, usize) {
    let mut records = Records {
        open,
        names,
        limit,
        spare,
        ids: Vec::new(),
        nodes: Vec::new(),
    };
    let lines = (1..).zip(stream.split(|&b| b == b'\n')).skip(2);
    let checked = lines.map(|(at, line)| records.line(line).map_err(|message| (at, message)));
    let expected: Result<(), (usize, String)> = checked.collect();
    let max_nodes = u32::try_from(records.limit).unwrap_or(0);
    let start = || {
        let mut limits = Limits::DEFAULT;
        limits.max_nodes = max_nodes;
        let mut state = tree(limits);
        state.free_ids = u32::try_from(records.spare).unwrap_or(0);
        state
    };
    let mut state = start();
    let actual = read_stream(&mut BufReader::with_capacity(size, stream), &mut state);
    let actual = actual.map_err(|error| (error.line, error.message));
    let text = String::from_utf8_lossy(stream);
    assert_eq!(actual, expected, "{text}");
    assert!(
        state.store.exprs.is_empty(),
        "decoded before any use: {text}"
    );
    let arena = decoded(&mut state);
    assert_eq!(arena, (records.ids, records.nodes), "{text}");
    let message = expected.err().unwrap_or_default().1;
    (message, direct_reads(start(), stream))
}

#[test]
fn direct_records_need_metadata_and_a_free_id() {
    let cases = [
        (true, 3, "", 1),
        (true, 2, "external id limit exceeded", 0),
        (false, 3, "meta line must contain only 'meta'", 0),
    ];
    for version in ["3.1.0", "3.2.0"] {
        for ((open, spare, refusal, reads), shape) in cases
            .into_iter()
            .flat_map(|case| SHAPES.lines().map(move |shape| (case, shape)))
        {
            let (header, id) = if open { (META, "2") } else { ("", "0") };
            let bvars = if open { BVARS } else { "" };
            let shape = shape.replace("ID", id);
            let stream = format!("{header}\n\n{bvars}{shape}\n{:9}\n", "");
            let stream = stream.replace("3.1.0", version);
            let outcome = compare(stream.as_bytes(), open, [1, spare, spare, 4096]);
            assert_eq!(outcome, (refusal.into(), reads), "{stream}");
        }
    }
}

#[test]
fn stream_agrees_with_the_reference_records() {
    let mut generator = Generator(67);
    let (mut refused, mut accepted) = (String::new(), 0_usize);
    for round in 0..60_000_u32 {
        let open = generator.below(30) != 0;
        let version = generator.pick("3.1.0|3.2.0");
        let meta = META.repeat(usize::from(open)).replace("3.1.0", version);
        let names = if open { generator.below(2) } else { 0 }.saturating_add(1);
        let limit = if generator.below(2) == 0 { 12 } else { 1000 };
        let spare = if generator.below(2) == 0 { 12 } else { 1000 };
        let name = if names == 1 { "" } else { NAME };
        let mut stream = format!("{meta}\n{name}\n").into_bytes();
        let header = stream.len();
        for next in 0..generator.below(40) {
            let line = record(&mut generator, next, open);
            if !line.contains("\"in\"") {
                stream.extend([line.as_bytes(), b"\n"].concat());
            }
        }
        if generator.below(20) == 0 {
            let at = generator.below(stream.len()).max(header);
            stream.insert(at, 0xff);
        } else if generator.below(4) == 0 {
            stream.pop();
        }
        let size = 1_usize.wrapping_shl(round % 14);
        let size = generator.below(size).saturating_add(1);
        let message = compare(&stream, open, [names, limit, spare, size]).0;
        accepted = accepted.saturating_add(usize::from(message.is_empty()));
        refused.extend([&message, "\n"]);
    }
    for required in REQUIRED.split('|') {
        assert!(refused.contains(required), "never refused: {required}");
    }
    assert!(accepted > 5_000, "only {accepted} accepted streams");
}

const LANES: &str = "app|binder|const|forallE|letE|name|proj";

fn mixed_line(generator: &mut Generator, [names, levels, exprs]: [usize; 3]) -> (usize, String) {
    let mut near = |count: usize| {
        let stray = usize::from(generator.below(150) == 0);
        generator
            .below(count.max(1))
            .saturating_add(stray.saturating_mul(count))
    };
    let [a, b, c] = [near(exprs), near(exprs), near(exprs)];
    let [name, universe, second] = [near(names), near(levels), near(levels)];
    let id = near(1).saturating_add(exprs);
    let label = if near(60) == 0 { name } else { names };
    let info = generator.pick("default|implicit|strictImplicit|instImplicit");
    let part = generator.pick("a|0|17|x.y|αβ|a b|long component text|n\\u0061|");
    let flag = generator.pick("true|false");
    let universes = generator
        .pick("|U|U,V|U,V,U")
        .replace('U', &universe.to_string());
    let universes = universes.replace('V', &second.to_string());
    let binder = format!(r#"{{"binderInfo":"{info}","body":{a},"name":{name},"type":{b}}}"#);
    match generator.below(9) {
        0 => (0, format!(r#"{{"app":{{"arg":{a},"fn":{b}}},"ie":{id}}}"#)),
        1 => (1, format!(r#"{{"ie":{id},"lam":{binder}}}"#)),
        2 => (
            2,
            format!(r#"{{"const":{{"name":{name},"us":[{universes}]}},"ie":{id}}}"#),
        ),
        3 => (3, format!(r#"{{"forallE":{binder},"ie":{id}}}"#)),
        4 => {
            let head = format!(r#"{{"ie":{id},"letE":{{"body":{a},"name":{name},"nondep":{flag}"#);
            (4, format!(r#"{head},"type":{b},"value":{c}}}}}"#))
        }
        5 => (
            5,
            format!(r#"{{"in":{label},"str":{{"pre":{name},"str":"{part}"}}}}"#),
        ),
        6 => (
            5,
            format!(r#"{{"in":{label},"num":{{"i":{a},"pre":{name}}}}}"#),
        ),
        7 => (
            6,
            format!(r#"{{"ie":{id},"proj":{{"idx":{c},"struct":{a},"typeName":{name}}}}}"#),
        ),
        _ => (7, format!(r#"{{"il":{levels},"succ":{universe}}}"#)),
    }
}

type Reading = (
    Result<(), CheckError>,
    [usize; 3],
    u32,
    Vec<String>,
    Vec<Expr>,
);

impl<S: Store> StreamState<S> {
    fn counts(&self) -> [usize; 3] {
        [
            self.name_ids.len(),
            self.level_ids.len(),
            self.store.export_len(),
        ]
    }
}

fn read_stream(
    reader: &mut impl BufRead,
    state: &mut StreamState<impl Store>,
) -> Result<(), CheckError> {
    let read = read_serially(reader, state);
    state.settle(read)
}

type SharedReading = (Result<(), CheckError>, [usize; 3], u32, String);

fn reading(stream: &str, limits: Limits) -> Reading {
    let mut state = tree(limits);
    let outcome = read_stream(&mut stream.as_bytes(), &mut state);
    let counts = state.counts();
    let texts = (0..counts[0]).map(|index| state.name_text(index).unwrap_or_default().into());
    let texts = texts.collect();
    let free_ids = state.free_ids;
    let (_, nodes) = decoded(&mut state);
    (outcome, counts, free_ids, texts, nodes)
}

fn shared_reading(stream: &str, limits: Limits, size: usize) -> SharedReading {
    let mut state = shared(limits);
    let padded = format!("{stream}{:200}", "");
    let mut reader = BufReader::with_capacity(size, padded.as_bytes());
    let outcome = read_stream(&mut reader, &mut state);
    let counts = state.counts();
    let contents = if outcome.is_ok() {
        state.store.contents()
    } else {
        String::new()
    };
    (outcome, counts, state.free_ids, contents)
}

#[test]
fn direct_lanes_agree_with_the_json_reader() {
    let mut generator = Generator(71);
    let lanes = LANES.split('|').count();
    let mut direct = vec![0_usize; lanes];
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for _ in 0..20_000_u32 {
        let version = generator.pick("3.1.0|3.2.0");
        let start = r#"{"ie":0,"sort":0}"#;
        let meta = META.replace("3.1.0", version);
        let mut stream = format!("{meta}\n{start}\n");
        let mut probe = tree(Limits::DEFAULT);
        for line in [&meta, start] {
            let opened = handle_bytes(&mut probe, 0, line.as_bytes(), &mut JsonBuffers::default());
            assert_eq!(opened, Ok(()));
        }
        for at in 3..generator.below(30).saturating_add(3) {
            let next = [
                probe.name_ids.len(),
                probe.level_ids.len(),
                probe.store.export_len(),
            ];
            let (kind, line) = mixed_line(&mut generator, next);
            let line = if generator.below(60) == 0 {
                generator.mutate(line)
            } else {
                line
            };
            stream.extend([&line, "\n"]);
            let framed = format!("{line}\n        ");
            if probe.read_record(framed.as_bytes()).is_some() {
                if let Some(count) = direct.get_mut(kind) {
                    *count = count.saturating_add(1);
                }
            } else if handle_bytes(&mut probe, at, line.as_bytes(), &mut JsonBuffers::default())
                .is_err()
            {
                break;
            }
        }
        let mut limits = Limits::DEFAULT;
        if generator.below(4) == 0 {
            limits.max_nodes = u32::try_from(generator.below(40)).unwrap_or(0).max(1);
        }
        let spaced = stream.replace('\n', "\n ");
        let (fast, slow) = (reading(&stream, limits), reading(&spaced, limits));
        assert_eq!(fast, slow, "{stream}");
        let size = generator.below(600).saturating_add(1);
        let plain = shared_reading(&spaced, limits, 1 << 18);
        for size in [size, 1 << 18] {
            assert_eq!(shared_reading(&stream, limits, size), plain, "{stream}");
        }
        assert_eq!((&plain.0, plain.1, plain.2), (&slow.0, slow.1, slow.2));
        let count = if fast.0.is_ok() {
            &mut accepted
        } else {
            &mut refused
        };
        *count = count.saturating_add(1);
    }
    assert!(
        direct.iter().all(|&count| count > 1_000),
        "{LANES}: {direct:?}"
    );
    assert!(accepted > 1_000 && refused > 1_000, "{accepted} {refused}");
}

fn verdict(stream: &str) -> (Result<(), CheckError>, usize, usize) {
    let mut state = shared(Limits::DEFAULT);
    let outcome = read_stream(&mut stream.as_bytes(), &mut state);
    let admitted = super::total(state.store.counts());
    (outcome, admitted, state.payload.get())
}

fn renumber(generator: &mut Generator, line: &str) -> String {
    let marks: Vec<_> = line.match_indices(|c: char| c.is_ascii_digit()).collect();
    let Some(&(at, digit)) = marks.get(generator.below(marks.len().max(1))) else {
        return line.into();
    };
    let mut line = String::from(line);
    line.replace_range(
        at..at.saturating_add(digit.len()),
        generator.pick("0|1|2|9|12"),
    );
    line
}

#[test]
fn direct_entries_agree_with_the_json_reader() {
    let mut generator = Generator(97);
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for round in 0..1_600_usize {
        let source = STREAMS.get(round % STREAMS.len()).copied().unwrap_or("");
        let mut lines: Vec<_> = source.lines().map(String::from).collect();
        let entries: Vec<_> = (0..lines.len())
            .filter(|&at| {
                let line = lines.get(at).map_or("", String::as_str);
                line.starts_with("{\"def\"") || line.starts_with("{\"thm\"")
            })
            .collect();
        if let Some(&first) = entries.first().filter(|_| round < STREAMS.len()) {
            let (before, after) = lines.split_at(first);
            let mut state = shared(Limits::DEFAULT);
            let head = before.join("\n") + "\n";
            assert_eq!(read_stream(&mut head.as_bytes(), &mut state), Ok(()));
            let rest = after.join("\n") + "\n        ";
            let read = state
                .read_entry(rest.as_bytes(), 0)
                .map(|read| read.map(<[u8]>::len));
            let line = after.first().map_or(0, String::len);
            assert_eq!(
                read,
                Some(Ok(rest.len().saturating_sub(line).saturating_sub(1)))
            );
        }
        let chosen = entries.get(generator.below(entries.len())).copied();
        if let Some(line) = chosen.and_then(|at| lines.get_mut(at)) {
            *line = match generator.below(5) {
                0 => line.clone(),
                1 => generator.mutate(line.clone()),
                _ => renumber(&mut generator, line),
            };
        }
        let stream = lines.join("\n") + "\n";
        let spaced = stream.replace("\n{\"def\"", "\n {\"def\"");
        let spaced = spaced.replace("\n{\"thm\"", "\n {\"thm\"");
        let (fast, slow) = (verdict(&stream), verdict(&spaced));
        assert_eq!((&fast.0, fast.1), (&slow.0, slow.1));
        if fast.0.is_ok() {
            assert_eq!(fast.2, slow.2);
            accepted = accepted.saturating_add(1);
        } else {
            refused = refused.saturating_add(1);
        }
    }
    assert!(accepted > 200 && refused > 200, "{accepted} {refused}");
}

fn parameter_union_stream(padding: usize) -> String {
    let name = |id: usize| format!("{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"x{id}\"}}}}\n");
    let param = |id: usize| format!("{{\"il\":{id},\"param\":{id}}}\n");
    let mut head = format!("{META}\n");
    for id in 1..=64 {
        head += &(name(id) + &param(id));
    }
    for id in 1..=64_usize {
        let _ = writeln!(head, "{{\"ie\":{},\"sort\":{id}}}", id.saturating_sub(1));
    }
    let start = 64_usize.saturating_add(padding);
    for id in 64..start {
        let _ = writeln!(head, r#"{{"app":{{"arg":0,"fn":0}},"ie":{id}}}"#);
    }
    for arg in 1..64_usize {
        let id = start.saturating_add(arg).saturating_sub(1);
        let function = if arg == 1 { 0 } else { id.saturating_sub(1) };
        let _ = writeln!(
            head,
            "{{\"app\":{{\"arg\":{arg},\"fn\":{function}}},\"ie\":{id}}}"
        );
    }
    let tail = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n";
    head + tail
}

#[test]
fn a_refused_run_stops_the_stream_at_its_own_record() {
    let stream = parameter_union_stream(0);
    let mut refusals = 0_usize;
    for max_nodes in 200..1_600 {
        let mut limits = Limits::DEFAULT;
        limits.max_nodes = max_nodes;
        let spaced = stream.replace("\n{", "\n {");
        let fast = shared_reading(&stream, limits, 1 << 18);
        let slow = shared_reading(&spaced, limits, 1 << 18);
        assert_eq!(fast.0, slow.0, "{max_nodes}");
        let refusal = fast.0.err();
        if let Some(error) = refusal.filter(|error| (194..=256).contains(&error.line)) {
            assert_eq!(error.message, "expression limit exceeded");
            refusals = refusals.saturating_add(1);
        }
    }
    assert!(refusals > 100, "{refusals}");
}

fn read_generic(bytes: &[u8], state: &mut StreamState<Shared>) -> Result<(), CheckError> {
    (1..)
        .zip(bytes.split(|&b| b == b'\n'))
        .try_for_each(|(line, raw)| handle_bytes(state, line, raw, &mut JsonBuffers::default()))
}

#[test]
fn partial_run_refusals_charge_the_same_ids_as_json() {
    let stream = parameter_union_stream(512);
    let bytes = stream.as_bytes();
    for max_nodes in [800, 768, 832] {
        let limits = Limits {
            max_nodes,
            ..Limits::DEFAULT
        };
        let snapshot = |delivery| {
            let mut state = shared(limits);
            let result = match delivery {
                None => read_generic(bytes, &mut state),
                Some((readers, block)) => read_blocks(bytes, &mut state, readers, block),
            };
            (
                state.settle(result),
                state.store.export_len(),
                state.free_ids,
                state.next_expr.snapshot(),
            )
        };
        let expected = snapshot(None);
        assert!(matches!(&expected.0, Err(err) if err.message == "expression limit exceeded"));
        if max_nodes == 800 {
            assert_eq!(
                expected,
                (
                    Err(CheckError::parse(747, "expression limit exceeded")),
                    617,
                    54,
                    crate::json::Decimal::new(617).snapshot(),
                )
            );
        }
        for mode in [(1, 1 << 18), (3, 4093), (3, 1 << 18)] {
            assert_eq!(snapshot(Some(mode)), expected, "{max_nodes} {mode:?}");
        }
    }
}

#[test]
fn long_lists_are_refused_before_they_are_copied() {
    let mut head = format!("{META}\n{NAME}\n{{\"ie\":0,\"sort\":0}}\n");
    head += "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"y\"}}\n";
    let long = format!("[{}2]", "2,".repeat(5_000));
    let fields = |params: &str, all: &str, ctors: &str| {
        format!(
            r#""levelParams":{params},"name":1,"type":0,"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":{all},"ctors":{ctors},"isRec":false,"isReflexive":false"#
        )
    };
    let family = |ty: &str, recs: &str| {
        format!(r#"{{"inductive":{{"types":[{{{ty}}}],"ctors":[],"recs":[{recs}]}}}}"#)
    };
    let rules = format!("[{}0]", "0,".repeat(5_000));
    let recursor = format!(
        r#"{{"name":1,"levelParams":[],"type":0,"isUnsafe":false,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"k":false,"rules":{rules}}}"#
    );
    let entry = |params: &str| {
        format!(r#"{{"thm":{{"all":[1],"levelParams":{params},"name":1,"type":0,"value":0}}}}"#)
    };
    let lines = [
        family(&fields(&long, "[1]", "[]"), ""),
        family(&fields("[]", &long, "[]"), ""),
        family(&fields("[]", "[1]", &long), ""),
        family(&fields("[]", "[1]", "[]"), &recursor),
        format!(r#"{{"inductive":{{"types":{rules},"ctors":[],"recs":[]}}}}"#),
        entry(&long),
        format!(" {}", entry(&long)),
    ];
    let outcome = |line: &str, limits: Limits| {
        let stream = format!("{head}{line}\n");
        let refused = read_stream(&mut stream.as_bytes(), &mut shared(limits)).err();
        refused.map(|error| (error.line, error.message))
    };
    for line in &lines {
        let mut limits = Limits::DEFAULT;
        limits.max_steps = 5_000;
        let steps = "kernel reduction step limit exceeded";
        assert_eq!(outcome(line, limits), Some((5, steps.into())), "{line:.90}");
    }
    for line in [&lines[0], &lines[1], &lines[2], &lines[3], &lines[6]] {
        let mut limits = Limits::DEFAULT;
        limits.max_nodes = 15_000;
        let size = "declaration limit exceeded";
        assert_eq!(outcome(line, limits), Some((5, size.into())), "{line:.90}");
    }
}

#[test]
fn line_limit_is_the_same_for_every_buffer_shape() {
    let mut head = format!("{META}\n{NAME}\n");
    for id in 1..=10 {
        head.extend([format!(r#"{{"il":{id},"succ":0}}"#), "\n".into()]);
    }
    let open = r#"{"const":{"name":1,"us":["#;
    let close = r#"]},"ie":0}"#;
    let fixed = open.len().saturating_add(close.len());
    let near = MAX_LINE_BYTES.saturating_sub(16);
    std::thread::scope(|s| {
        for length in [near, MAX_LINE_BYTES, MAX_LINE_BYTES + 1, MAX_LINE_BYTES + 2] {
            let head = &head;
            s.spawn(move || {
                let room = length.saturating_sub(fixed);
                let first = if room.is_multiple_of(2) { "10" } else { "0" };
                let rest = room.saturating_sub(first.len()).wrapping_shr(1);
                let line = format!("{open}{first}{}{close}", ",0".repeat(rest));
                assert_eq!(line.len(), length);
                let stream = format!("{head}{line}\n");
                let fresh = || tree(Limits::DEFAULT);
                let (mut whole, mut chunked, mut direct, mut parted) =
                    (fresh(), fresh(), fresh(), fresh());
                let contiguous = read_stream(&mut stream.as_bytes(), &mut whole);
                let mut buffered = BufReader::with_capacity(1 << 16, stream.as_bytes());
                assert_eq!(contiguous, read_stream(&mut buffered, &mut chunked));
                assert_eq!(
                    contiguous,
                    read_blocks(stream.as_bytes(), &mut parted, 2, 1 << 16)
                );
                assert_eq!(whole.store.export_len(), chunked.store.export_len());
                assert_eq!(whole.store.export_len(), parted.store.export_len());
                assert_eq!(read_stream(&mut head.as_bytes(), &mut direct), Ok(()));
                let framed = format!("{line}\n{:9}", "");
                let fits = length <= MAX_LINE_BYTES;
                assert_eq!(
                    direct.read_record(framed.as_bytes()).map(<[u8]>::len),
                    fits.then_some(9),
                    "{length}"
                );
                let expected = fits
                    .then_some(())
                    .ok_or_else(|| CheckError::parse(13, "line length limit exceeded"));
                assert_eq!(contiguous, expected, "{length}");
            });
        }
    });
}

#[test]
fn numeric_and_escaped_names_agree_across_direct_and_json_lanes() {
    let mut stream = format!("{META}\n");
    let mut expected = vec![String::new()];
    let mut next_id = 1_usize;
    for (pre, part, want) in [
        (0_usize, "Foo", "Foo"),
        (1, "0", "Foo.\\0"),
        (0, "42", "\\42"),
        (1, "a.b\\c", "Foo.a\\.b\\\\c"),
        (0, "αβ😀", "αβ😀"),
    ] {
        let escaped = part.replace('\\', "\\\\");
        let _ = writeln!(
            stream,
            r#"{{"in":{next_id},"str":{{"pre":{pre},"str":"{escaped}"}}}}"#
        );
        expected.push(String::from(want));
        next_id = next_id.saturating_add(1);
    }
    let nums = [
        0_u64,
        1,
        9,
        10,
        99,
        100,
        999_999_999,
        1_000_000_000,
        u64::from(u32::MAX),
        u64::MAX.saturating_sub(1),
        u64::MAX,
    ];
    for &num in &nums {
        for pre in [0_usize, 1, 5] {
            for pre_first in [false, true] {
                if pre_first {
                    let _ = writeln!(
                        stream,
                        r#"{{"in":{next_id},"num":{{"pre":{pre},"i":{num}}}}}"#
                    );
                } else {
                    let _ = writeln!(
                        stream,
                        r#"{{"in":{next_id},"num":{{"i":{num},"pre":{pre}}}}}"#
                    );
                }
                let want = match expected.get(pre).map_or("", String::as_str) {
                    "" => num.to_string(),
                    prefix => format!("{prefix}.{num}"),
                };
                expected.push(want);
                next_id = next_id.saturating_add(1);
            }
        }
    }
    let spaced = stream.replace('\n', "\n ");
    let fast = reading(&stream, Limits::DEFAULT);
    let slow = reading(&spaced, Limits::DEFAULT);
    assert_eq!(fast.0, Ok(()));
    assert_eq!(fast, slow);
    assert_eq!(fast.3, expected);
    let shared_fast = shared_reading(&stream, Limits::DEFAULT, 1 << 16);
    let shared_slow = shared_reading(&spaced, Limits::DEFAULT, 1 << 16);
    assert_eq!(shared_fast, shared_slow);
    assert_eq!(shared_fast.0, Ok(()));
    assert_eq!(shared_fast.1, fast.1);
    let padded = format!("{stream}{:16}", "");
    let direct = direct_reads(tree(Limits::DEFAULT), padded.as_bytes());
    assert_eq!(direct, next_id.saturating_sub(2));
}

fn shuffled_object(generator: &mut Generator, mut fields: Vec<String>) -> String {
    let len = fields.len();
    for i in (1..len).rev() {
        let j = generator.below(i.saturating_add(1));
        fields.swap(i, j);
    }
    format!("{{{}}}", fields.join(","))
}

fn permuted_expr_pair(
    generator: &mut Generator,
    [id, name_id, nonzero_name]: [usize; 3],
    [a, b, c, name, level]: [usize; 5],
) -> (String, String) {
    let info =
        generator.pick("default|default|implicit|strictImplicit|instImplicit|default2|inst|");
    let flag = generator.pick("true|false");
    let kind = generator.below(9);
    let ie = format!(r#""ie":{id}"#);
    match kind {
        0 | 1 => {
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""name":{name}"#),
                    format!(r#""type":{a}"#),
                    format!(r#""body":{b}"#),
                    format!(r#""binderInfo":"{info}""#),
                ],
            );
            let tag = if kind == 0 { "forallE" } else { "lam" };
            (ie, format!(r#""{tag}":{inner}"#))
        }
        2 => {
            let bvar = if generator.below(16) == 0 {
                String::from("4294967296")
            } else {
                a.to_string()
            };
            (ie, format!(r#""bvar":{bvar}"#))
        }
        3 => (ie, format!(r#""sort":{level}"#)),
        4 => {
            let inner = shuffled_object(
                generator,
                vec![format!(r#""fn":{a}"#), format!(r#""arg":{b}"#)],
            );
            (ie, format!(r#""app":{inner}"#))
        }
        5 => {
            let us = if generator.below(2) == 0 {
                String::new()
            } else {
                level.to_string()
            };
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""name":{nonzero_name}"#),
                    format!(r#""us":[{us}]"#),
                ],
            );
            (ie, format!(r#""const":{inner}"#))
        }
        6 => {
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""name":{name}"#),
                    format!(r#""type":{a}"#),
                    format!(r#""value":{b}"#),
                    format!(r#""body":{c}"#),
                    format!(r#""nondep":{flag}"#),
                ],
            );
            (ie, format!(r#""letE":{inner}"#))
        }
        7 => {
            let idx = if generator.below(16) == 0 {
                String::from("4294967296")
            } else {
                c.to_string()
            };
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""typeName":{nonzero_name}"#),
                    format!(r#""idx":{idx}"#),
                    format!(r#""struct":{a}"#),
                ],
            );
            (ie, format!(r#""proj":{inner}"#))
        }
        _ => {
            let num = match generator.below(6) {
                0 => u64::MAX.to_string(),
                1 => String::from("18446744073709551616"),
                2 => String::from("0"),
                _ => a.to_string(),
            };
            let inner = shuffled_object(
                generator,
                vec![format!(r#""pre":{name}"#), format!(r#""i":{num}"#)],
            );
            (format!(r#""in":{name_id}"#), format!(r#""num":{inner}"#))
        }
    }
}

fn permuted_record(generator: &mut Generator, [names, levels, exprs]: [usize; 3]) -> String {
    let mut pick_id = |count: usize| {
        if generator.below(30) == 0 {
            count.saturating_add(generator.below(3))
        } else {
            generator.below(count.max(1))
        }
    };
    let [a, b, c] = [pick_id(exprs), pick_id(exprs), pick_id(exprs)];
    let [name, level] = [pick_id(names), pick_id(levels)];
    let id = if generator.below(40) == 0 { a } else { exprs };
    let name_id = if generator.below(40) == 0 {
        name
    } else {
        names
    };
    let nonzero_name = if generator.below(8) == 0 {
        0
    } else {
        name.max(1).min(names.saturating_sub(1))
    };
    let (first, second) = permuted_expr_pair(
        generator,
        [id, name_id, nonzero_name],
        [a, b, c, name, level],
    );
    let line = if generator.below(2) == 0 {
        format!("{{{second},{first}}}")
    } else {
        format!("{{{first},{second}}}")
    };
    adversarial_mutate(generator, line)
}

fn adversarial_mutate(generator: &mut Generator, line: String) -> String {
    match generator.below(64) {
        0 => line.replacen('}', r#","extra":0}"#, 1),
        1 => format!("{line} "),
        2 => format!("{line}x"),
        3 => line.replacen('}', r#","ie":0}"#, 1),
        4 => line.replacen(r#""pre":"#, r#""pre":0,"pre":"#, 1),
        5 => line.replacen(r#""name":"#, r#""name":0,"name":"#, 1),
        6 => line.replacen(r#""bvar":"#, r#""bvar":4294967296,"bvar":"#, 1),
        7 => line.replacen(r#""bvar":"#, r#""bvar":01,"x":"#, 1),
        8 => line.replacen(r#""ie":"#, r#""\u0069e":"#, 1),
        9 => line.replacen(r#""pre":"#, r#""\u0070re":"#, 1),
        10 => line.replacen(r#""default""#, r#""default\u0020""#, 1),
        11 => line.replacen(r#""default""#, r#""default\\""#, 1),
        12 => line.replacen(":0", ":00", 1),
        13 => line.replacen(":0", ":-1", 1),
        14 => line.replacen(":0", ":1.5", 1),
        15 => format!("{line}\r"),
        16 => line.replacen(r#""binderInfo":"#, r#""binderInfo":0,"x":"#, 1),
        17 => line.replacen(r#""type":"#, r#""type":0,"type":"#, 1),
        18 => generator.mutate(line),
        19 => format!("{line}{}", generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        20 => format!("{}{line}", generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        21 => format!(" {line}{} ", generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        22 => String::from(generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        _ => line,
    }
}

const EXTENDED_LANES: &str = "app_noncanon|lam_struct|const_id|forall_struct|forall_id_alpha|forall_id_struct|bvar_id|sort_id|let_struct|proj_struct|num_pre";

fn extended_line(generator: &mut Generator, [names, levels, exprs]: [usize; 3]) -> (usize, String) {
    let mut near = |count: usize| {
        let stray = usize::from(generator.below(150) == 0);
        generator
            .below(count.max(1))
            .saturating_add(stray.saturating_mul(count))
    };
    let [a, b, c] = [near(exprs), near(exprs), near(exprs)];
    let [name, universe, second] = [near(names), near(levels), near(levels)];
    let id = near(1).saturating_add(exprs);
    let label = if near(60) == 0 { name } else { names };
    let info = generator.pick("default|implicit|strictImplicit|instImplicit");
    let flag = generator.pick("true|false");
    let universes = generator
        .pick("|U|U,V|U,V,U")
        .replace('U', &universe.to_string())
        .replace('V', &second.to_string());
    let alpha_binder = format!(r#"{{"binderInfo":"{info}","body":{a},"name":{name},"type":{b}}}"#);
    let struct_binder = format!(r#"{{"name":{name},"type":{b},"body":{a},"binderInfo":"{info}"}}"#);
    match generator.below(12) {
        0 => match generator.below(3) {
            0 => (0, format!(r#"{{"app":{{"fn":{b},"arg":{a}}},"ie":{id}}}"#)),
            1 => (0, format!(r#"{{"ie":{id},"app":{{"fn":{b},"arg":{a}}}}}"#)),
            _ => (0, format!(r#"{{"ie":{id},"app":{{"arg":{a},"fn":{b}}}}}"#)),
        },
        1 => (1, format!(r#"{{"ie":{id},"lam":{struct_binder}}}"#)),
        2 => (
            2,
            format!(r#"{{"ie":{id},"const":{{"name":{name},"us":[{universes}]}}}}"#),
        ),
        3 => (3, format!(r#"{{"forallE":{struct_binder},"ie":{id}}}"#)),
        4 => (4, format!(r#"{{"ie":{id},"forallE":{alpha_binder}}}"#)),
        5 => (5, format!(r#"{{"ie":{id},"forallE":{struct_binder}}}"#)),
        6 => (6, format!(r#"{{"ie":{id},"bvar":{a}}}"#)),
        7 => (7, format!(r#"{{"ie":{id},"sort":{universe}}}"#)),
        8 => (
            8,
            format!(
                r#"{{"ie":{id},"letE":{{"name":{name},"type":{b},"value":{c},"body":{a},"nondep":{flag}}}}}"#
            ),
        ),
        9 => (
            9,
            format!(r#"{{"ie":{id},"proj":{{"typeName":{name},"idx":{c},"struct":{a}}}}}"#),
        ),
        10 => (
            10,
            format!(r#"{{"in":{label},"num":{{"pre":{name},"i":{a}}}}}"#),
        ),
        _ => (11, format!(r#"{{"il":{levels},"succ":{universe}}}"#)),
    }
}

#[test]
fn extended_direct_lanes_agree_with_the_json_reader() {
    let mut generator = Generator(113);
    let lanes = EXTENDED_LANES.split('|').count();
    let mut direct = vec![0_usize; lanes];
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for _ in 0..20_000_u32 {
        let version = generator.pick("3.1.0|3.2.0");
        let start = r#"{"ie":0,"sort":0}"#;
        let meta = META.replace("3.1.0", version);
        let mut stream = format!("{meta}\n{NAME}\n{start}\n");
        let mut probe = tree(Limits::DEFAULT);
        for line in [&meta, NAME, start] {
            let opened = handle_bytes(&mut probe, 0, line.as_bytes(), &mut JsonBuffers::default());
            assert_eq!(opened, Ok(()));
        }
        for at in 4..generator.below(30).saturating_add(4) {
            let next = [
                probe.name_ids.len(),
                probe.level_ids.len(),
                probe.store.export_len(),
            ];
            let (kind, line) = extended_line(&mut generator, next);
            let line = if generator.below(60) == 0 {
                generator.mutate(line)
            } else {
                line
            };
            stream.extend([&line, "\n"]);
            let framed = format!("{line}\n        ");
            if probe.read_record(framed.as_bytes()).is_some() {
                if let Some(count) = direct.get_mut(kind) {
                    *count = count.saturating_add(1);
                }
            } else if handle_bytes(&mut probe, at, line.as_bytes(), &mut JsonBuffers::default())
                .is_err()
            {
                break;
            }
        }
        let mut limits = Limits::DEFAULT;
        if generator.below(4) == 0 {
            limits.max_nodes = u32::try_from(generator.below(40)).unwrap_or(0).max(1);
        }
        let spaced = stream.replace('\n', "\n ");
        let (fast, slow) = (reading(&stream, limits), reading(&spaced, limits));
        assert_eq!(fast, slow, "{stream}");
        let size = generator.below(600).saturating_add(1);
        let plain = shared_reading(&spaced, limits, 1 << 18);
        for size in [size, 1 << 18] {
            assert_eq!(shared_reading(&stream, limits, size), plain, "{stream}");
        }
        if fast.0.is_ok() {
            accepted = accepted.saturating_add(1);
        } else {
            refused = refused.saturating_add(1);
        }
    }
    assert!(
        direct.iter().all(|&count| count > 1_000),
        "{EXTENDED_LANES}: {direct:?}"
    );
    assert!(accepted > 1_000 && refused > 1_000, "{accepted} {refused}");
}

fn read_raw_bytes(
    bytes: &[u8],
    limits: Limits,
    size: usize,
) -> (Result<(), CheckError>, [usize; 3]) {
    let mut state = shared(limits);
    let mut reader = BufReader::with_capacity(size, bytes);
    let outcome = read_stream(&mut reader, &mut state);
    let counts = state.counts();
    let mut parted = shared(limits);
    let read = read_blocks(bytes, &mut parted, 3, size);
    let read = parted.settle(read);
    assert_eq!((&read, parted.counts()), (&outcome, counts), "{size}");
    (outcome, counts)
}

#[test]
fn permuted_orders_and_adversarial_records_agree_with_json_reader() {
    let mut generator = Generator(107);
    let (mut accepted, mut refused, mut invalid_utf8) = (0_usize, 0_usize, 0_usize);
    for round in 0..12_000_u32 {
        let mut stream =
            format!("{META}\n{NAME}\n{{\"il\":1,\"succ\":0}}\n{{\"ie\":0,\"sort\":0}}\n");
        let mut probe = tree(Limits::DEFAULT);
        assert_eq!(read_stream(&mut stream.as_bytes(), &mut probe), Ok(()));
        for _ in 0..generator.below(18).saturating_add(1) {
            let counts = probe.counts();
            let line = permuted_record(&mut generator, counts);
            stream.extend([&line, "\n"]);
            if handle_bytes(&mut probe, 0, line.as_bytes(), &mut JsonBuffers::default()).is_err() {
                break;
            }
        }
        let mut limits = Limits::DEFAULT;
        if generator.below(5) == 0 {
            limits.max_nodes = u32::try_from(generator.below(20)).unwrap_or(0).max(1);
        }
        let size = generator.below(256).saturating_add(1);
        if generator.below(25) == 0 {
            let mut raw = stream.into_bytes();
            let at = generator.below(raw.len().saturating_sub(META.len()).max(1));
            let pos = META
                .len()
                .saturating_add(1)
                .saturating_add(at)
                .min(raw.len());
            raw.insert(pos, 0xff);
            let mut spaced_raw = Vec::with_capacity(raw.len().saturating_add(32));
            for &b in &raw {
                spaced_raw.push(b);
                if b == b'\n' {
                    spaced_raw.push(b' ');
                }
            }
            let fast = read_raw_bytes(&raw, limits, size);
            let slow = read_raw_bytes(&spaced_raw, limits, 1 << 16);
            assert_eq!(fast, slow, "raw round {round}");
            invalid_utf8 = invalid_utf8.saturating_add(1);
            continue;
        }
        if generator.below(6) == 0 {
            stream.pop();
        }
        let spaced = stream.replace('\n', "\n ");
        let (fast, slow) = (reading(&stream, limits), reading(&spaced, limits));
        assert_eq!(fast, slow, "round {round}:\n{stream}");
        let shared_fast = shared_reading(&stream, limits, size);
        let shared_slow = shared_reading(&spaced, limits, 1 << 16);
        assert_eq!(shared_fast, shared_slow, "shared round {round}:\n{stream}");
        if fast.0.is_ok() {
            accepted = accepted.saturating_add(1);
        } else {
            refused = refused.saturating_add(1);
        }
    }
    assert!(
        accepted > 1_000 && refused > 5_000 && invalid_utf8 > 200,
        "{accepted} {refused} {invalid_utf8}"
    );
}

#[test]
fn deep_non_canonical_stream_agrees_with_json_reader() {
    let mut stream = format!(
        "{META}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"deep\"}}}}\n{{\"ie\":0,\"sort\":0}}\n{{\"ie\":1,\"bvar\":256}}\n{{\"ie\":2,\"bvar\":0}}\n"
    );
    let mut next = 3_usize;
    let mut ty = 1_usize;
    let mut value = 2_usize;
    for idx in (0..256_usize).rev() {
        let dom = next;
        next = next.saturating_add(1);
        let _ = writeln!(stream, r#"{{"ie":{dom},"bvar":{idx}}}"#);
        let next_ty = next;
        next = next.saturating_add(1);
        let _ = writeln!(
            stream,
            r#"{{"ie":{next_ty},"forallE":{{"name":0,"type":{dom},"body":{ty},"binderInfo":"default"}}}}"#
        );
        ty = next_ty;
        let next_val = next;
        next = next.saturating_add(1);
        let _ = writeln!(
            stream,
            r#"{{"ie":{next_val},"lam":{{"name":0,"type":{dom},"body":{value},"binderInfo":"default"}}}}"#
        );
        value = next_val;
    }
    let next_ty = next;
    next = next.saturating_add(1);
    let _ = writeln!(
        stream,
        r#"{{"ie":{next_ty},"forallE":{{"name":0,"type":0,"body":{ty},"binderInfo":"default"}}}}"#
    );
    let next_val = next;
    let _ = writeln!(
        stream,
        r#"{{"ie":{next_val},"lam":{{"name":0,"type":0,"body":{value},"binderInfo":"default"}}}}"#
    );
    let _ = writeln!(
        stream,
        r#"{{"thm":{{"name":1,"levelParams":[],"type":{next_ty},"value":{next_val},"all":[1]}}}}"#
    );
    let spaced = stream.replace('\n', "\n ");
    let fast = shared_reading(&stream, Limits::DEFAULT, 1 << 16);
    let slow = shared_reading(&spaced, Limits::DEFAULT, 1 << 16);
    assert_eq!(fast.0, Ok(()));
    assert_eq!(fast, slow);
    let chunked = shared_reading(&stream, Limits::DEFAULT, 64);
    assert_eq!(chunked, slow);
}

const NON_JSON_WS: [char; 9] = [
    '\x0b', '\x0c', '\u{0085}', '\u{00a0}', '\u{2000}', '\u{2028}', '\u{2029}', '\u{3000}',
    '\u{feff}',
];

fn assert_non_json_ws_rejected(prefix: &str, bad_line: &str, with_newline: bool) {
    let line_no = prefix
        .bytes()
        .filter(|&b| b == b'\n')
        .count()
        .saturating_add(1);
    let mut probe = shared(Limits::DEFAULT);
    assert_eq!(read_stream(&mut prefix.as_bytes(), &mut probe), Ok(()));
    let framed = format!("{bad_line}\n        ");
    let framed_bytes = framed.as_bytes();
    assert_eq!(probe.read_run(framed_bytes, line_no), Ok((framed_bytes, 0)));
    assert_eq!(probe.read_record(framed_bytes), None);
    assert_eq!(probe.read_entry(framed_bytes, line_no), None);
    let fallback = handle_bytes(
        &mut probe,
        line_no,
        bad_line.as_bytes(),
        &mut JsonBuffers::default(),
    );
    assert!(
        fallback.is_err(),
        "fallback accepted non-JSON whitespace: {bad_line:?}"
    );
    if let Err(fallback_err) = fallback {
        assert_eq!(fallback_err.kind, CheckErrorKind::Parse, "{bad_line:?}");
        assert_eq!(fallback_err.line, line_no, "{bad_line:?}");
        let ending = if with_newline { "\n" } else { "" };
        let direct_stream = format!("{prefix}{bad_line}{ending}");
        let spaced_stream = format!("{prefix} {bad_line}{ending}");
        for size in [1_usize, 7, 64, 4096] {
            let fast = read_raw_bytes(direct_stream.as_bytes(), Limits::DEFAULT, size);
            let slow = read_raw_bytes(spaced_stream.as_bytes(), Limits::DEFAULT, size);
            assert_eq!(fast.0, Err(fallback_err.clone()), "{bad_line:?}");
            assert_eq!(slow.0, Err(fallback_err.clone()), "{bad_line:?}");
            assert_eq!(fast, slow, "{bad_line:?}");
        }
    }
}

fn assert_rfc_ws_accepted(prefix: &str, record: &str) {
    for wrapped in [
        format!("{prefix}{record}\n"),
        format!("{prefix} \t{record}\t \r\n"),
        format!("{prefix} \t\r\n{record} \r\n \t\r\n"),
    ] {
        let mut state = shared(Limits::DEFAULT);
        assert_eq!(
            read_stream(&mut wrapped.as_bytes(), &mut state),
            Ok(()),
            "{wrapped:?}"
        );
    }
}

#[test]
fn non_json_whitespace_is_rejected_by_direct_and_fallback_paths() {
    let sort_prefix = format!("{META}\n");
    let sort_line = r#"{"ie":0,"sort":0}"#;
    assert_rfc_ws_accepted(&sort_prefix, sort_line);
    for ws in NON_JSON_WS {
        for bad_line in [
            format!("{sort_line}{ws}"),
            format!("{sort_line}{ws} \t\r"),
            format!("{ws}{sort_line}"),
            format!(" \t{ws}{sort_line}"),
            ws.to_string(),
            format!(" \t{ws}\r"),
        ] {
            assert_non_json_ws_rejected(&sort_prefix, &bad_line, true);
            assert_non_json_ws_rejected(&sort_prefix, &bad_line, false);
        }
    }

    let rich_prefix = format!(
        concat!(
            "{}\n",
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"a\"}}}}\n",
            "{{\"il\":1,\"succ\":0}}\n",
            "{{\"ie\":0,\"sort\":0}}\n",
            "{{\"ie\":1,\"sort\":1}}\n",
            "{{\"ie\":2,\"bvar\":0}}\n",
            "{{\"ie\":3,\"bvar\":1}}\n",
            "{{\"ie\":4,\"forallE\":{{\"name\":0,\"type\":2,\"body\":3,\"binderInfo\":\"default\"}}}}\n",
            "{{\"ie\":5,\"forallE\":{{\"name\":0,\"type\":0,\"body\":4,\"binderInfo\":\"default\"}}}}\n",
            "{{\"ie\":6,\"lam\":{{\"name\":0,\"type\":2,\"body\":2,\"binderInfo\":\"default\"}}}}\n",
            "{{\"ie\":7,\"lam\":{{\"name\":0,\"type\":0,\"body\":6,\"binderInfo\":\"default\"}}}}\n",
        ),
        META
    );
    let lanes = [
        r#"{"in":2,"str":{"pre":1,"str":"b"}}"#,
        r#"{"in":2,"num":{"pre":1,"i":7}}"#,
        r#"{"in":2,"num":{"i":7,"pre":1}}"#,
        r#"{"ie":8,"sort":0}"#,
        r#"{"ie":8,"bvar":0}"#,
        r#"{"app":{"arg":0,"fn":1},"ie":8}"#,
        r#"{"ie":8,"app":{"fn":1,"arg":0}}"#,
        r#"{"ie":8,"lam":{"binderInfo":"default","body":0,"name":0,"type":0}}"#,
        r#"{"forallE":{"name":0,"type":0,"body":0,"binderInfo":"default"},"ie":8}"#,
        r#"{"const":{"name":1,"us":[0]},"ie":8}"#,
        r#"{"ie":8,"letE":{"name":0,"type":0,"value":0,"body":0,"nondep":false}}"#,
        r#"{"ie":8,"proj":{"typeName":1,"idx":0,"struct":0}}"#,
        r#"{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}"#,
        r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":5,"value":7}}"#,
    ];
    for record in lanes {
        assert_rfc_ws_accepted(&rich_prefix, record);
        for ws in NON_JSON_WS {
            assert_non_json_ws_rejected(&rich_prefix, &format!("{record}{ws}"), true);
            assert_non_json_ws_rejected(&rich_prefix, &format!("{ws}{record}"), true);
        }
    }

    let mut generator = Generator(131);
    let mut checked = 0_usize;
    for _ in 0..200_u32 {
        let (_, record) = if generator.below(2) == 0 {
            extended_line(&mut generator, [2, 2, 8])
        } else {
            mixed_line(&mut generator, [2, 2, 8])
        };
        let clean = format!("{rich_prefix}{record}\n");
        let mut probe = shared(Limits::DEFAULT);
        if read_stream(&mut clean.as_bytes(), &mut probe).is_err() {
            continue;
        }
        let ws = NON_JSON_WS
            .get(generator.below(NON_JSON_WS.len()))
            .copied()
            .unwrap_or('\x0b');
        let bad_line = match generator.below(4) {
            0 => format!("{record}{ws}"),
            1 => format!("{ws}{record}"),
            2 => format!(" \t{record}{ws} \r"),
            _ => format!(" {ws} "),
        };
        assert_non_json_ws_rejected(&rich_prefix, &bad_line, generator.below(2) == 0);
        checked = checked.saturating_add(1);
    }
    assert!(checked > 100, "only {checked} generated records checked");
}

fn run_snapshot(bytes: &[u8], split: Option<usize>, parse_only: bool) -> SharedReading {
    use std::io::Read as _;

    let mut state = shared(Limits::DEFAULT);
    state.parse_only = parse_only;
    let result = if let Some((first, second)) = split.and_then(|at| bytes.split_at_checked(at)) {
        read_blocks(first.chain(second), &mut state, 1, 0)
    } else {
        read_generic(bytes, &mut state)
    };
    (
        state.settle(result),
        state.counts(),
        state.free_ids,
        state.store.contents(),
    )
}

#[test]
fn every_run_split_matches_json_nodes_and_refusals() {
    let header = META.replace(
        r#""format":{"version":"3.1.0""#,
        r#""format":{"version":"\u0033.2.0""#,
    );
    let start = format!("{header}\n{NAME}\n{BVARS}");
    let run = [
        r#"{"app":{"arg":0,"fn":1},"ie":2}"#,
        r#"{"ie":3,"lam":{"binderInfo":"implicit","body":2,"name":1,"type":0}}"#,
        r#"{"forallE":{"binderInfo":"default","body":3,"name":0,"type":1},"ie":4}"#,
    ]
    .join("\n");
    let tail = format!("\n{:160}\n", "");
    let stream = format!("{start}{run}{tail}");
    let escaped = stream
        .replace("implicit", r"impl\u0069cit")
        .replace("arg", r"\u0061rg");
    let spaced = stream.replace(':', " :\t").replace('\n', "\r\n");
    for (input, valid) in [
        (stream.clone(), true),
        (escaped, true),
        (spaced, true),
        (stream.replace("\"ie\":3", "\"ie\":2"), false),
        (stream.replace("\"ie\":4", "\"ie\":5"), false),
        (stream.replace("\"arg\":0", "\"arg\":00"), false),
        (
            stream.replace("\"fn\":1", "\"fn\":18446744073709551616"),
            false,
        ),
        (stream.replace("\"body\":2", "\"body\":3"), false),
        (stream.replace("\"name\":1", "\"name\":2"), false),
        (stream.replace("implicit", "implicitX"), false),
        (stream.replace("forallE", "forallZ"), false),
        (stream.replace("\"ie\":2}", "\"ie\":2}x"), false),
        (stream.replace("\"fn\":1", r#""fn":1,"\u0066n":1"#), false),
    ] {
        for parse_only in [true, false] {
            let expected = run_snapshot(input.as_bytes(), None, parse_only);
            assert_eq!(expected.0.is_ok(), valid, "{input}");
            for at in 0..=input.len() {
                let got = run_snapshot(input.as_bytes(), Some(at), parse_only);
                assert_eq!(got, expected, "split {at} parse_only={parse_only} {input}");
            }
        }
    }
    for offset in 0..run.len() {
        let mut bytes = stream.as_bytes().to_vec();
        let at = start.len().saturating_add(offset);
        if let Some(byte) = bytes.get_mut(at) {
            *byte = 0xff;
        }
        let expected = run_snapshot(&bytes, None, true);
        assert!(expected.0.is_err());
        for split in [at, at.saturating_add(1), bytes.len()] {
            assert_eq!(
                run_snapshot(&bytes, Some(split), true),
                expected,
                "byte {at}"
            );
        }
    }
}

#[test]
fn long_runs_match_the_json_reader_across_id_carries_and_limits() {
    let mut stream = format!("{META}\n{BVARS}");
    for id in 2..1_030_usize {
        let prev = id.saturating_sub(1);
        let record = match id % 17 {
            0 => format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{prev},"name":0,"type":1}}}}"#
            ),
            1 => format!(
                r#"{{"forallE":{{"binderInfo":"implicit","body":1,"name":0,"type":{prev}}},"ie":{id}}}"#
            ),
            _ => format!(r#"{{"app":{{"arg":0,"fn":{prev}}},"ie":{id}}}"#),
        };
        let _ = writeln!(stream, "{record}");
    }
    let spaced = stream.replace("\n{", "\n {");
    for max_nodes in [511, 512, 513, 999, 1_000, 1_029, 1_030] {
        let limits = Limits {
            max_nodes,
            ..Limits::DEFAULT
        };
        let reference = shared_reading(&spaced, limits, 1 << 18);
        assert_eq!(reference.0.is_ok(), max_nodes == 1_030, "{max_nodes}");
        for size in [4093, 1 << 18] {
            let fast = shared_reading(&stream, limits, size);
            assert_eq!(fast, reference, "max_nodes={max_nodes}, size={size}");
        }
    }
}
