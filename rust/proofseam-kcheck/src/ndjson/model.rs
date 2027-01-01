mod adversarial;
mod lanes;
mod limits_and_runs;
mod records;
mod whitespace;

use std::io::{BufRead, BufReader};

use proofseam_kcheck_core::expr::{Expr, ExprId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::pipeline::{read_blocks, read_serially};
use super::store::{Shared, Store};
use super::tree::Tree;
use super::{CheckError, Pool, StreamState, handle_bytes};
use crate::json::JsonBuffers;

const NAME: &str = r#"{"in":1,"str":{"pre":0,"str":"x"}}"#;
const BVARS: &str = "{\"bvar\":0,\"ie\":0}\n{\"bvar\":0,\"ie\":1}\n";

type Reading = (
    Result<(), CheckError>,
    [usize; 3],
    u32,
    Vec<String>,
    Vec<Expr>,
);

type SharedReading = (Result<(), CheckError>, [usize; 3], u32, String);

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

fn read_generic(bytes: &[u8], state: &mut StreamState<Shared>) -> Result<(), CheckError> {
    (1..)
        .zip(bytes.split(|&b| b == b'\n'))
        .try_for_each(|(line, raw)| handle_bytes(state, line, raw, &mut JsonBuffers::default()))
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
