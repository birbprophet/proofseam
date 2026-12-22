use std::io::BufReader;

use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprId};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::tests::META;
use super::{StreamState, handle_bytes, read_stream};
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
        if known.is_none() {
            if count >= self.limit {
                return Err("expression limit exceeded".into());
            }
            self.nodes.push(node);
        }
        if self.ids.len().saturating_add(self.names) > self.spare {
            return Err("external id limit exceeded".into());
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

fn direct_reads(mut state: StreamState, stream: &[u8]) -> usize {
    let contents = |state: &StreamState| (state.exprs.len(), state.expr_ids.len(), state.free_ids);
    let (mut rest, mut reads) = (stream, 0_usize);
    while !rest.is_empty() {
        let (before, full) = (contents(&state), state.exprs.is_full());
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
        let mut state =
            StreamState::new(AxiomPolicy::strict(), limits, false, super::Engine::Current);
        state.free_ids = u32::try_from(records.spare).unwrap_or(0);
        state
    };
    let mut state = start();
    let actual = read_stream(&mut BufReader::with_capacity(size, stream), &mut state);
    let actual = actual.map_err(|error| (error.line, error.message));
    let text = String::from_utf8_lossy(stream);
    let nodes: Vec<_> = (0..).map_while(|id| state.exprs.get(ExprId(id))).collect();
    assert_eq!(actual, expected, "{text}");
    let arena = (state.expr_ids, nodes);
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
