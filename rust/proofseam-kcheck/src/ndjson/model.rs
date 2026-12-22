use std::io::BufReader;

use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprId};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::tests::META;
use super::{StreamState, read_stream};
use crate::json::model::{Generator, model};
use crate::json::{JsonObject, JsonValue};

type Checked<T> = Result<T, String>;

const NAME: &str = r#"{"in":1,"str":{"pre":0,"str":"x"}}"#;
const REQUIRED: &str = "meta line must contain only|expected expr id|expr id out of bounds|prefix name id|expression limit exceeded\
    |external id limit exceeded|stream did not contain valid UTF-8|missing 'fn' field\
    |missing 'body' field|invalid binderInfo: inst\n|integer overflow for 'bvar'\
    |unexpected field in 'app'|unexpected field in 'lam'|expected string for 'binderInfo'\
    |expected non-negative integer for 'fn'|invalid expr record fields|unknown expr record variant";
const PARTIAL: &str = r#"1|{"app":{"arg":0|{"app":{"arg":0,"fn":0"#;
const INFO: &str = "default|default|default|default|default|default|default|default|default|default|implicit|strictImplicit|instImplicit|inst|";

#[derive(Default)]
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

fn record(generator: &mut Generator, next: usize) -> String {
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
        _ if next == 0 => format!(r#"{{"bvar":0,"ie":{id}}}"#),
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

#[test]
fn stream_agrees_with_the_reference_records() {
    let mut generator = Generator(67);
    let (mut refused, mut accepted) = (String::new(), 0_usize);
    for round in 0..60_000_u32 {
        let open = generator.below(30) != 0;
        let meta = if open { META } else { "" };
        let names = if open { generator.below(2) } else { 0 }.saturating_add(1);
        let limit = if generator.below(2) == 0 { 12 } else { 1000 };
        let spare = if generator.below(2) == 0 { 12 } else { 1000 };
        let name = if names == 1 { "" } else { NAME };
        let mut stream = format!("{meta}\n{name}\n").into_bytes();
        let header = stream.len();
        for next in 0..generator.below(40) {
            let line = record(&mut generator, next);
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
        let mut records = Records {
            open,
            names,
            limit,
            spare,
            ..Records::default()
        };
        let lines = (1..).zip(stream.split(|&b| b == b'\n')).skip(2);
        let checked = lines.map(|(at, line)| records.line(line).map_err(|message| (at, message)));
        let expected: Result<(), (usize, String)> = checked.collect();
        let mut limits = Limits::DEFAULT;
        limits.max_nodes = u32::try_from(limit).unwrap_or(0);
        let mut state = StreamState::new(AxiomPolicy::strict(), limits, false);
        state.free_ids = u32::try_from(spare).unwrap_or(0);
        let size = 1_usize.wrapping_shl(round % 14);
        let size = generator.below(size).saturating_add(1);
        let mut reader = BufReader::with_capacity(size, stream.as_slice());
        let actual = read_stream(&mut reader, &mut state);
        let actual = actual.map_err(|error| (error.line, error.message));
        let text = String::from_utf8_lossy(&stream);
        assert_eq!(actual, expected, "{text}");
        assert_eq!(state.expr_ids, records.ids, "{text}");
        assert_eq!(state.exprs.len(), records.nodes.len(), "{text}");
        for (id, node) in (0..).zip(&records.nodes) {
            assert_eq!(state.exprs.get(ExprId(id)).as_ref(), Some(node), "{text}");
        }
        match expected {
            Ok(()) => accepted = accepted.saturating_add(1),
            Err((_, message)) => refused.extend([&message, "\n"]),
        }
    }
    for required in REQUIRED.split('|') {
        assert!(refused.contains(required), "never refused: {required}");
    }
    assert!(accepted > 5_000, "only {accepted} accepted streams");
}
