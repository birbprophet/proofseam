use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, Read};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Mutex, PoisonError};
use std::thread::{Builder, scope};

use proofseam_kcheck_core::nbe::tally::{Event, hit, hit_many};

use super::block::{Block, Decoded, Run};
use super::error::CheckError;
use super::store::Store;
use super::{MAX_LINE_BYTES, StreamState, handle_bytes};
use crate::json::{Decimal, JsonBuffers};

const READ_BUFFER: usize = 1 << 18;
const BLOCKS_PER_JOB: usize = 3;

struct Source<R> {
    reader: R,
    size: usize,
    carry: Vec<u8>,
    seq: usize,
    ended: bool,
}

impl<R: Read> Source<R> {
    const fn new(reader: R, size: usize) -> Self {
        Self {
            reader,
            size,
            carry: Vec::new(),
            seq: 0,
            ended: false,
        }
    }

    fn fill(&mut self, block: &mut Block) -> bool {
        if self.ended {
            return false;
        }
        block.seq = self.seq;
        self.seq = self.seq.wrapping_add(1);
        block.fault = None;
        block.bytes.clear();
        block.bytes.append(&mut self.carry);
        let size = u64::try_from(self.size).unwrap_or(u64::MAX);
        loop {
            let start = block.bytes.len();
            let read = self
                .reader
                .by_ref()
                .take(size)
                .read_to_end(&mut block.bytes);
            match read {
                Ok(0) => self.ended = true,
                Ok(_) => {
                    let fresh = block.bytes.get(start..).unwrap_or_default();
                    if let Some(last) = fresh.iter().rposition(|&b| b == b'\n') {
                        let whole = start.saturating_add(last).saturating_add(1);
                        self.carry.extend(block.bytes.drain(whole..));
                        return true;
                    }
                    if block.bytes.len() <= MAX_LINE_BYTES {
                        continue;
                    }
                }
                Err(err) => {
                    self.ended = true;
                    block.fault = Some(err);
                }
            }
            return true;
        }
    }
}

struct Feeder<'a, S> {
    state: &'a mut StreamState<S>,
    spill: Vec<u8>,
    line_no: usize,
}

impl<'a, S: Store> Feeder<'a, S> {
    const fn new(state: &'a mut StreamState<S>) -> Self {
        Self {
            state,
            spill: Vec::new(),
            line_no: 1,
        }
    }

    fn feed(&mut self, buf: &[u8]) -> Result<(), CheckError> {
        let mut buffers = JsonBuffers::default();
        let mut rest = buf;
        loop {
            if self.spill.is_empty() {
                let count;
                (rest, count) = self.state.read_run(rest, self.line_no)?;
                self.line_no = self.line_no.saturating_add(count);
                hit_many(Event::ReadRun, count);
                if let Some(next) = self.state.read_record(rest) {
                    hit(Event::ReadDirect);
                    rest = next;
                    self.line_no = self.line_no.saturating_add(1);
                    continue;
                }
                if let Some(next) = self.state.read_entry(rest, self.line_no) {
                    hit(Event::ReadDirect);
                    rest = next?;
                    self.line_no = self.line_no.saturating_add(1);
                    continue;
                }
            }
            let line = rest;
            let taken = rest.skip_until(b'\n').unwrap_or(0);
            let line = line.get(..taken).unwrap_or(line);
            let ended = line.strip_suffix(b"\n");
            let line = ended.unwrap_or(line);
            if self.spill.len().saturating_add(line.len()) > MAX_LINE_BYTES {
                return Err(CheckError::parse(
                    self.line_no,
                    "line length limit exceeded",
                ));
            }
            if ended.is_none() {
                self.spill.extend_from_slice(line);
                return Ok(());
            }
            if self.spill.is_empty() {
                handle_bytes(self.state, self.line_no, line, &mut buffers)?;
            } else {
                self.spill.extend_from_slice(line);
                handle_bytes(
                    self.state,
                    self.line_no,
                    &self.spill,
                    &mut JsonBuffers::default(),
                )?;
                self.spill.clear();
            }
            self.line_no = self.line_no.saturating_add(1);
        }
    }

    fn stitch(&mut self, block: &Block) -> Result<(), CheckError> {
        for piece in &block.pieces {
            if let Some(run) = &piece.run
                && self.spill.is_empty()
            {
                let nodes = block.nodes.get(run.nodes.clone()).unwrap_or_default();
                let nodes = Decoded {
                    nodes: nodes.iter(),
                };
                if self.state.read_decoded(run, nodes, self.line_no)? {
                    hit_many(Event::ReadRun, run.nodes.len());
                    self.line_no = self.line_no.saturating_add(run.nodes.len());
                    continue;
                }
            }
            self.feed(block.bytes.get(piece.bytes.clone()).unwrap_or_default())?;
        }
        match &block.fault {
            Some(err) => Err(CheckError::io(self.line_no, err.to_string())),
            None => Ok(()),
        }
    }

    fn finish(self) -> Result<(), CheckError> {
        if self.spill.is_empty() {
            return Ok(());
        }
        handle_bytes(
            self.state,
            self.line_no,
            &self.spill,
            &mut JsonBuffers::default(),
        )
    }
}

impl<S: Store> StreamState<S> {
    fn read_decoded(
        &mut self,
        run: &Run,
        mut records: Decoded<'_>,
        line_no: usize,
    ) -> Result<bool, CheckError> {
        let count = run.nodes.len();
        let free = usize::try_from(self.free_ids).unwrap_or(0);
        if self.format_version.is_none()
            || run.first != self.store.export_len()
            || run.names > self.name_ids.len()
            || count > free
            || self.store.room() < count
        {
            return Ok(false);
        }
        self.append(&mut records, count, line_no)?;
        self.next_expr = Decimal::new(self.store.export_len());
        Ok(true)
    }
}

pub fn read_serially<R: BufRead>(
    reader: &mut R,
    state: &mut StreamState<impl Store>,
) -> Result<(), CheckError> {
    let mut feeder = Feeder::new(state);
    loop {
        let buf = match reader.fill_buf() {
            Ok(buf) => buf,
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(CheckError::io(feeder.line_no, err.to_string())),
        };
        if buf.is_empty() {
            return feeder.finish();
        }
        let len = buf.len();
        feeder.feed(buf)?;
        reader.consume(len);
    }
}

pub fn read_blocks<R: Read + Send>(
    reader: R,
    state: &mut StreamState<impl Store>,
    jobs: usize,
    size: usize,
) -> Result<(), CheckError> {
    if jobs <= 1 {
        return read_serially(&mut BufReader::with_capacity(READ_BUFFER, reader), state);
    }
    let mut source = Source::new(reader, size);
    let mut block = Block::default();
    let mut feeder = Feeder::new(state);
    for _ in 0..2 {
        if !source.fill(&mut block) {
            return feeder.finish();
        }
        block.decode();
        feeder.stitch(&block)?;
    }
    let first = source.seq;
    let source = Mutex::new(source);
    let (give, empties) = channel();
    let empties = Mutex::new(empties);
    let (ready, blocks) = channel();
    for _ in 0..jobs.saturating_mul(BLOCKS_PER_JOB) {
        let _ = give.send(Block::default());
    }
    scope(|scope| {
        let mut started = 0_usize;
        for _ in 1..jobs {
            let (source, empties, ready) = (&source, &empties, ready.clone());
            let work = move || decode_blocks(source, empties, &ready);
            if Builder::new().spawn_scoped(scope, work).is_err() {
                break;
            }
            started = started.saturating_add(1);
        }
        drop(ready);
        if started == 0 {
            let mut source = source.lock().unwrap_or_else(PoisonError::into_inner);
            while source.fill(&mut block) {
                block.decode();
                feeder.stitch(&block)?;
            }
            return feeder.finish();
        }
        let result = stitch_all(&mut feeder, first, &blocks, &give);
        drop(blocks);
        drop(give);
        result?;
        let whole = source.lock().is_ok_and(|source| source.ended);
        if !whole {
            return Err(CheckError::io(0, "reader thread failed"));
        }
        feeder.finish()
    })
}

fn decode_blocks<R: Read>(
    source: &Mutex<Source<R>>,
    empties: &Mutex<Receiver<Block>>,
    ready: &Sender<Block>,
) {
    loop {
        let Ok(mut block) = empties
            .lock()
            .map_err(|_| ())
            .and_then(|empties| empties.recv().map_err(|_| ()))
        else {
            return;
        };
        let filled = source
            .lock()
            .is_ok_and(|mut source| source.fill(&mut block));
        if !filled {
            return;
        }
        block.decode();
        if ready.send(block).is_err() {
            return;
        }
    }
}

fn stitch_all(
    feeder: &mut Feeder<'_, impl Store>,
    first: usize,
    blocks: &Receiver<Block>,
    give: &Sender<Block>,
) -> Result<(), CheckError> {
    let mut waiting = BTreeMap::new();
    let mut next = first;
    for block in blocks {
        waiting.insert(block.seq, block);
        while let Some(block) = waiting.remove(&next) {
            feeder.stitch(&block)?;
            next = next.wrapping_add(1);
            let _ = give.send(block);
        }
    }
    if waiting.is_empty() {
        return Ok(());
    }
    Err(CheckError::io(0, "reader thread failed"))
}
