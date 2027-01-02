use std::cell::Cell;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};

use proofseam_kcheck_core::env::Environment;
use proofseam_kcheck_core::expr::{ExportNode, Literal, is_byte_hex};
use proofseam_kcheck_core::level::{Level, LevelId, NameId};
use proofseam_kcheck_core::limits::{Limits, payload_limit};
use proofseam_kcheck_core::nbe::tally::{Event, hit};
use proofseam_kcheck_core::nbe::{Records, Switches};
use proofseam_kcheck_core::policy::AxiomPolicy;

use crate::json::{Decimal, JsonBuffers, JsonValue, parse_json};

mod block;
mod codec;
mod decl;
mod entry;
mod error;
mod fast;
mod pipeline;
mod pool;
mod records;
mod store;

use codec::{is_json_whitespace, map_kernel_err, total};

pub use error::{CheckError, CheckErrorKind, StreamSummary};
pub use pool::{Pool, stack_for};

use pipeline::read_blocks;
use pool::Fault;
use store::{Shared, Store};

const MAX_LINE_BYTES: usize = 32 << 20;
const EXPR_LIMIT: &str = "expression limit exceeded";
const ID_LIMIT: &str = "external id limit exceeded";
const MAX_EXPLAINED: usize = 4;
const MOST_READERS: usize = 16;
const UNSHARED_BLOCKS: usize = 2;
const PARALLEL_MIN_BYTES: u64 = 8 << 20;

struct Lines<'a> {
    rest: &'a [u8],
    next: Decimal,
    names: usize,
}

impl Lines<'_> {
    #[inline]
    fn pass(&mut self, len: usize, at: usize) -> Option<()> {
        self.rest = self.rest.get(len..)?;
        self.next.advance(at.wrapping_add(1));
        Some(())
    }
}

impl Records for Lines<'_> {
    #[inline]
    fn application(&mut self, at: usize) -> Option<(u32, u32)> {
        let found = crate::json::application(self.rest, &self.next)?;
        if usize::try_from(found.function.max(found.arg)).ok()? >= at {
            return None;
        }
        self.pass(found.len, at)?;
        Some((found.function, found.arg))
    }

    #[inline(never)]
    fn binding(&mut self, at: usize) -> Option<proofseam_kcheck_core::nbe::Binding> {
        let found = crate::json::binder(self.rest, &self.next, at)?;
        let known = usize::try_from(found.name).ok()? < self.names
            && usize::try_from(found.ty.max(found.body)).ok()? < at;
        if !known {
            return None;
        }
        self.pass(found.len, at)?;
        Some(proofseam_kcheck_core::nbe::Binding {
            is_forall: found.is_forall,
            ty: found.ty,
            body: found.body,
        })
    }
}

struct StreamState<S> {
    store: S,
    env: Environment,
    name_ids: Vec<NameId>,
    names: usize,
    level_ids: Vec<LevelId>,
    level_args: Vec<LevelId>,
    entry_names: Vec<NameId>,
    name_buf: String,
    next_expr: Decimal,
    free_ids: u32,
    literal_steps: u64,
    parse_only: bool,
    any_exporter: bool,
    admitted: Vec<usize>,
    payload: Cell<usize>,
    max_payload: usize,
    format_version: Option<&'static str>,
    lean_version: Option<String>,
}

impl<S: Store> StreamState<S> {
    fn new(
        mut store: S,
        policy: AxiomPolicy,
        limits: Limits,
        max_export: u32,
        parse_only: bool,
    ) -> Self {
        Self {
            env: Environment::with_limits(policy, limits),
            name_ids: vec![NameId(0)],
            names: 0,
            level_ids: store.push_level(Level::Zero).into_iter().collect(),
            level_args: Vec::new(),
            entry_names: Vec::new(),
            name_buf: String::new(),
            next_expr: Decimal::new(0),
            free_ids: max_export,
            literal_steps: limits.max_steps,
            parse_only,
            any_exporter: false,
            admitted: Vec::new(),
            payload: Cell::new(0),
            max_payload: payload_limit(limits.max_nodes),
            format_version: None,
            lean_version: None,
            store,
        }
    }

    fn handle_line(&mut self, line_no: usize, value: &JsonValue<'_>) -> Result<(), CheckError> {
        let obj = value
            .as_object()
            .ok_or_else(|| CheckError::parse(line_no, "expected JSON object"))?;
        if self.format_version.is_none() {
            return self.handle_meta(line_no, obj);
        }
        if obj.contains_key("in") {
            return self.handle_name(line_no, obj);
        }
        if obj.contains_key("il") {
            return self.handle_level(line_no, obj);
        }
        if obj.contains_key("ie") {
            return self.handle_expr(line_no, obj);
        }
        self.handle_decl(line_no, obj)
    }

    fn admit_id(&mut self, line_no: usize) -> Result<(), CheckError> {
        self.free_ids = self
            .free_ids
            .checked_sub(1)
            .ok_or_else(|| CheckError::parse(line_no, ID_LIMIT))?;
        Ok(())
    }

    fn decode_bytes(
        &mut self,
        val: &JsonValue<'_>,
        line_no: usize,
    ) -> Result<ExportNode, CheckError> {
        let raw = val.as_str().filter(|raw| is_byte_hex(raw)).ok_or_else(|| {
            CheckError::parse(line_no, "expected lowercase hex bytes for 'byteArrayVal'")
        })?;
        self.store
            .intern_text(raw)
            .map(|text| ExportNode::Lit(Literal::Bytes(text)))
            .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT))
    }

    #[cfg(test)]
    fn name_text(&self, index: usize) -> Option<&str> {
        self.store.name(*self.name_ids.get(index)?)
    }

    fn settle(&mut self, read: Result<(), CheckError>) -> Result<(), CheckError> {
        match self.store.settle() {
            Ok(()) => read,
            Err(Fault::Refused(at, err)) => Err(map_kernel_err(
                self.admitted.get(at).copied().unwrap_or(0),
                err,
            )),
            Err(Fault::Failed) => read.and_then(|()| Err(CheckError::io(0, "checker failed"))),
            Err(Fault::Broken) => Err(CheckError::io(0, "checker thread failed")),
        }
    }

    fn forget_names(&mut self) {
        self.names = self.name_ids.len().saturating_sub(1);
        self.name_ids = Vec::new();
    }

    fn finish(self) -> Result<StreamSummary, CheckError> {
        let format_version = self
            .format_version
            .ok_or_else(|| CheckError::parse(0, "empty NDJSON stream: missing meta header"))?;
        let lean_version = self
            .lean_version
            .ok_or_else(|| CheckError::parse(0, "empty NDJSON stream: missing lean version"))?;
        let counts = if self.parse_only {
            self.env.counts()
        } else {
            self.store.counts()
        };
        Ok(StreamSummary {
            format_version: format_version.to_string(),
            lean_version,
            names_count: self.names.max(self.name_ids.len().saturating_sub(1)),
            levels_count: self.level_ids.len().saturating_sub(1),
            exprs_count: self.store.export_len(),
            total_decls: total(counts),
            counts,
        })
    }
}

pub fn check_ndjson_stream<R: Read + Send>(
    reader: R,
    policy: AxiomPolicy,
    limits: Limits,
    max_export: u32,
    parse_only: bool,
    pool: Pool,
) -> Result<StreamSummary, CheckError> {
    let store = Shared::new(limits, max_export, Switches::ALL, pool);
    let mut state = StreamState::new(store, policy, limits, max_export, parse_only);
    read_stream(reader, &mut state, pool)?;
    state.finish()
}

pub fn check_ndjson_file(
    mut file: &File,
    policy: AxiomPolicy,
    limits: Limits,
    max_export: u32,
    parse_only: bool,
    pool: Pool,
) -> Result<StreamSummary, CheckError> {
    let found = file.metadata().ok().filter(std::fs::Metadata::is_file);
    let regular = found.is_some();
    let whole = u64::try_from(pool.block.saturating_mul(UNSHARED_BLOCKS))
        .unwrap_or(u64::MAX)
        .max(PARALLEL_MIN_BYTES);
    let shared = found.is_some_and(|found| found.len() >= whole);
    let replayable = !parse_only && regular && file.stream_position().is_ok_and(|at| at == 0);
    let pool = Pool {
        readers: if shared {
            pool.jobs.min(MOST_READERS)
        } else {
            1
        },
        ..pool
    };
    let result = check_ndjson_stream(file, policy.clone(), limits, max_export, parse_only, pool);
    match result {
        Err(refusal) if replayable => Err(explain_refusal(
            refusal,
            policy,
            limits,
            max_export,
            pool,
            || {
                let mut source = file;
                source.seek(SeekFrom::Start(0)).ok()?;
                Some(file)
            },
        )),
        other => other,
    }
}

fn explain_refusal<R: Read + Send>(
    refusal: CheckError,
    policy: AxiomPolicy,
    limits: Limits,
    max_export: u32,
    pool: Pool,
    mut replay: impl FnMut() -> Option<R>,
) -> CheckError {
    let mut policy = policy;
    let mut found = refusal.clone();
    let mut any_exporter = false;
    for _ in 0..MAX_EXPLAINED {
        match found.kind {
            CheckErrorKind::Exporter => any_exporter = true,
            CheckErrorKind::Policy(name) => policy = policy.with_allowed(&name),
            CheckErrorKind::TypeCheck | CheckErrorKind::Duplicate => return found,
            _ => return refusal,
        }
        let Some(reader) = replay() else {
            return refusal;
        };
        let store = Shared::new(limits, max_export, Switches::ALL, pool);
        let mut state = StreamState::new(store, policy.clone(), limits, max_export, false);
        state.any_exporter = any_exporter;
        let Err(next) = read_stream(reader, &mut state, pool) else {
            return refusal;
        };
        found = next;
    }
    refusal
}

fn read_stream<R: Read + Send>(
    reader: R,
    state: &mut StreamState<impl Store>,
    pool: Pool,
) -> Result<(), CheckError> {
    let read = read_blocks(reader, state, pool.readers, pool.block);
    state.forget_names();
    state.settle(read)
}

fn handle_bytes<'a>(
    state: &mut StreamState<impl Store>,
    line_no: usize,
    bytes: &'a [u8],
    buffers: &mut JsonBuffers<'a>,
) -> Result<(), CheckError> {
    let line = std::str::from_utf8(bytes)
        .map_err(|_| CheckError::parse(line_no, "stream did not contain valid UTF-8"))?
        .trim_matches(is_json_whitespace);
    if line.is_empty() {
        return Ok(());
    }
    hit(Event::ReadGeneric);
    let value = parse_json(line, buffers).map_err(|err| CheckError::parse(line_no, err.message))?;
    state.handle_line(line_no, &value)?;
    buffers.recycle(value);
    Ok(())
}

#[cfg(test)]
mod differential;

#[cfg(test)]
mod model;

#[cfg(test)]
mod parallel;

#[cfg(test)]
mod refusal;

#[cfg(test)]
mod tree;

#[cfg(test)]
mod vectors;

#[cfg(test)]
mod tests {
    use super::{AxiomPolicy, CheckError, CheckErrorKind, Limits, Pool, check_ndjson_stream};

    pub const NODES: u32 = Limits::DEFAULT.max_nodes;
    pub const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4","githash":"0"}}}"#;

    #[test]
    fn every_buffer_boundary_preserves_strings_and_final_record() -> Result<(), CheckError> {
        let records = [
            META,
            "",
            r#"{"in":1,"str":{"pre":0,"str":"α.β\\x"}}"#,
            r#"{"ie":0,"strVal":"π\uD83D\uDE00中文"}"#,
            r#"{"ie":1,"strVal":"π😀中文"}"#,
            r#"{"ie":2,"sort":0}"#,
        ]
        .join("\r\n");
        for size in 1..=records.len() {
            let summary = check_ndjson_stream(
                records.as_bytes(),
                AxiomPolicy::strict(),
                Limits::DEFAULT,
                NODES,
                false,
                Pool {
                    readers: 2,
                    block: size,
                    ..Pool::ALONE
                },
            )?;
            assert_eq!(summary.names_count, 1);
            assert_eq!(summary.exprs_count, 3);
        }
        Ok(())
    }

    #[test]
    fn rejects_duplicate_decoded_keys_invalid_utf8_and_surrogates() {
        for bad in [
            r#"{"ie":0,"\u0069e":0,"sort":0}"#,
            r#"{"ie":0,"mdata":{"data":{"a":0,"b":0,"c":0,"d":0,"e":0,"f":0,"g":0,"h":0,"\u0061":1},"expr":0}}"#,
            r#"{"ie":0,"strVal":"\ud800"}"#,
            r#"{"ie":0,"strVal":"\udc00"}"#,
        ] {
            let input = format!("{META}\n\n{bad}");
            let result = check_ndjson_stream(
                input.as_bytes(),
                AxiomPolicy::strict(),
                Limits::DEFAULT,
                NODES,
                false,
                Pool::ALONE,
            );
            assert!(
                matches!(result, Err(CheckError { kind: CheckErrorKind::Parse, line: 3, ref message }) if message.contains("duplicate key") || message.contains("surrogate"))
            );
        }
        let input = [META.as_bytes(), b"\n\xff"].concat();
        let result = check_ndjson_stream(
            input.as_slice(),
            AxiomPolicy::strict(),
            Limits::DEFAULT,
            NODES,
            false,
            Pool::ALONE,
        );
        assert!(matches!(
            result,
            Err(CheckError {
                kind: CheckErrorKind::Parse,
                line: 2,
                ..
            })
        ));
    }
}
