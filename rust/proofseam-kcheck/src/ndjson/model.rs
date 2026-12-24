use std::fmt::Write as _;
use std::io::BufReader;

use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprId};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::store::{Shared, Store};
use super::tests::META;
use super::tree::Tree;
use super::{CheckError, MAX_LINE_BYTES, StreamState, handle_bytes, read_stream};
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

fn tree(limits: Limits) -> StreamState<Tree> {
    let store = Tree::new(limits);
    StreamState::new(
        store,
        AxiomPolicy::strict(),
        limits,
        limits.max_nodes,
        false,
    )
}

fn shared(limits: Limits) -> StreamState<Shared> {
    let store = Shared::new(limits, limits.max_nodes, Switches::ALL);
    StreamState::new(
        store,
        AxiomPolicy::strict(),
        limits,
        limits.max_nodes,
        false,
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
        let text = std::str::from_utf8(line).map_err(|_| "stream did not contain valid UTF-8")?;
        if text.trim().is_empty() {
            return Ok(());
        }
        let JsonValue::Object(obj) = model(text.trim())? else {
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

type SharedReading = (Result<(), CheckError>, [usize; 3], u32, String);

fn reading(stream: &str, limits: Limits) -> Reading {
    let mut state = tree(limits);
    let outcome = read_stream(&mut stream.as_bytes(), &mut state);
    let counts = [
        state.name_ids.len(),
        state.level_ids.len(),
        state.store.export_len(),
    ];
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
    let counts = [
        state.name_ids.len(),
        state.level_ids.len(),
        state.store.export_len(),
    ];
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

const STREAMS: [&str; 4] = [
    include_str!("../../tests/annotations.ndjson"),
    include_str!("../../tests/nested-eta320.ndjson"),
    include_str!("../../tests/families.ndjson"),
    include_str!("../../tests/prop-eta320.ndjson"),
];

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

#[test]
fn a_refused_run_stops_the_stream_at_its_own_record() {
    let name = |id: usize| format!("{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"x{id}\"}}}}\n");
    let param = |id: usize| format!("{{\"il\":{id},\"param\":{id}}}\n");
    let mut head = format!("{META}\n");
    for id in 1..=64 {
        head += &(name(id) + &param(id));
    }
    for id in 1..=64_usize {
        let _ = writeln!(head, "{{\"ie\":{},\"sort\":{id}}}", id.saturating_sub(1));
    }
    for id in 64..127_usize {
        let function = if id == 64 { 0 } else { id.saturating_sub(1) };
        let arg = id.saturating_sub(63);
        let _ = writeln!(
            head,
            "{{\"app\":{{\"arg\":{arg},\"fn\":{function}}},\"ie\":{id}}}"
        );
    }
    let tail = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n";
    let stream = head + tail;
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
    for length in [near, MAX_LINE_BYTES]
        .into_iter()
        .chain((1..=2).map(|over| MAX_LINE_BYTES.saturating_add(over)))
    {
        let room = length.saturating_sub(fixed);
        let first = if room.is_multiple_of(2) { "10" } else { "0" };
        let rest = room.saturating_sub(first.len()).wrapping_shr(1);
        let line = format!("{open}{first}{}{close}", ",0".repeat(rest));
        assert_eq!(line.len(), length);
        let stream = format!("{head}{line}\n");
        let fresh = || tree(Limits::DEFAULT);
        let (mut whole, mut chunked, mut direct) = (fresh(), fresh(), fresh());
        let contiguous = read_stream(&mut stream.as_bytes(), &mut whole);
        let mut buffered = BufReader::with_capacity(1 << 16, stream.as_bytes());
        assert_eq!(contiguous, read_stream(&mut buffered, &mut chunked));
        assert_eq!(whole.store.export_len(), chunked.store.export_len());
        assert_eq!(read_stream(&mut head.as_bytes(), &mut direct), Ok(()));
        let framed = format!("{line}\n{:9}", "");
        let read = direct.read_record(framed.as_bytes()).map(<[u8]>::len);
        assert_eq!(read, (length == near).then_some(9), "{length}");
        let refusal = CheckError::parse(13, "line length limit exceeded");
        let expected = if length <= MAX_LINE_BYTES {
            Ok(())
        } else {
            Err(refusal)
        };
        assert_eq!(contiguous, expected, "{length}");
    }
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
            let _ = writeln!(
                stream,
                r#"{{"in":{next_id},"num":{{"i":{num},"pre":{pre}}}}}"#
            );
            let want = match expected.get(pre).map_or("", String::as_str) {
                "" => num.to_string(),
                prefix => format!("{prefix}.{num}"),
            };
            expected.push(want);
            next_id = next_id.saturating_add(1);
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
}
