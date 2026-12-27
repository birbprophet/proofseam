use std::collections::BTreeMap;
use std::io::{self, BufRead, Read};
use std::sync::Mutex;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::thread::{Builder, scope};

use proofseam_kcheck_core::nbe::tally::{Event, hit, hit_many};

use super::block::{Block, Decoded, Run, decode_run};
use super::error::CheckError;
use super::store::Store;
use super::{MAX_LINE_BYTES, StreamState, UNSHARED_BLOCKS, handle_bytes};
use crate::json::{Decimal, JsonBuffers};

const INITIAL_READ_BUFFER: usize = 1 << 18;
const MAX_READ_BUFFER: usize = 1 << 21;
const BATCH_SIZE: usize = 512;
const EXTRA_BLOCKS: usize = 4;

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
        let target = self.carry.len().saturating_add(self.size);
        block.bytes.reserve(target);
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
    batch: Box<[[u32; 2]; BATCH_SIZE]>,
    line_no: usize,
}

impl<'a, S: Store> Feeder<'a, S> {
    fn new(state: &'a mut StreamState<S>) -> Self {
        Self {
            state,
            spill: Vec::new(),
            batch: Box::new([[0_u32; 2]; BATCH_SIZE]),
            line_no: 1,
        }
    }

    fn feed_batch<'b>(&mut self, mut rest: &'b [u8]) -> Result<&'b [u8], CheckError> {
        if self.state.format_version.is_none() {
            return Ok(rest);
        }
        while matches!(rest.get(2), Some(b'a' | b'f' | b'i')) && rest.get(3) != Some(&b'n') {
            let most = usize::try_from(self.state.free_ids)
                .unwrap_or(0)
                .min(self.state.store.room())
                .min(BATCH_SIZE);
            let Some(out) = self.batch.get_mut(..most).filter(|_| most > 0) else {
                break;
            };
            let first = self.state.store.export_len();
            let mut next_expected = self.state.next_expr;
            let (consumed, count) = decode_run(
                rest,
                first,
                self.state.name_ids.len(),
                &mut next_expected,
                out,
            );
            if count == 0 {
                break;
            }
            let Some(nodes) = out.get(..count) else {
                break;
            };
            let mut records = Decoded {
                nodes: nodes.iter(),
            };
            let pushed = self.state.append(&mut records, count, self.line_no)?;
            if pushed == count {
                self.state.next_expr = next_expected;
            } else {
                self.state.next_expr = Decimal::new(self.state.store.export_len());
                break;
            }
            self.line_no = self.line_no.saturating_add(count);
            hit_many(Event::ReadRun, count);
            rest = rest.get(consumed..).unwrap_or_default();
        }
        Ok(rest)
    }

    fn feed_inner<'b>(
        &mut self,
        buf: &'b [u8],
        buffers: &mut JsonBuffers<'b>,
        hold_partial: bool,
    ) -> Result<usize, CheckError> {
        let mut rest = buf;
        loop {
            if rest.is_empty() {
                return Ok(buf.len());
            }
            if self.spill.is_empty() {
                rest = self.feed_batch(rest)?;
                if rest.is_empty() {
                    return Ok(buf.len());
                }
                let mut direct = false;
                while let Some(next) = self.state.read_record(rest) {
                    hit(Event::ReadDirect);
                    rest = next;
                    self.line_no = self.line_no.saturating_add(1);
                    direct = true;
                    if matches!(rest.get(2), Some(b'a' | b'f' | b'i')) && rest.get(3) != Some(&b'n')
                    {
                        break;
                    }
                }
                if direct {
                    continue;
                }
                if matches!(rest.get(2), Some(b't' | b'd'))
                    && let Some(next) = self.state.read_entry(rest, self.line_no)
                {
                    hit(Event::ReadDirect);
                    rest = next?;
                    self.line_no = self.line_no.saturating_add(1);
                    continue;
                }
            }
            let line_start = rest;
            let taken = rest.skip_until(b'\n').unwrap_or(0);
            let line = line_start.get(..taken).unwrap_or(line_start);
            let ended = line.strip_suffix(b"\n");
            let line = ended.unwrap_or(line);
            if ended.is_none() && hold_partial && self.spill.is_empty() && line.len() < buf.len() {
                return Ok(buf.len().saturating_sub(line_start.len()));
            }
            if self.spill.len().saturating_add(line.len()) > MAX_LINE_BYTES {
                return Err(CheckError::parse(
                    self.line_no,
                    "line length limit exceeded",
                ));
            }
            if ended.is_none() {
                self.spill.extend_from_slice(line);
                return Ok(buf.len());
            }
            if self.spill.is_empty() {
                handle_bytes(self.state, self.line_no, line, buffers)?;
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

    fn feed<'b>(&mut self, buf: &'b [u8], buffers: &mut JsonBuffers<'b>) -> Result<(), CheckError> {
        let _ = self.feed_inner(buf, buffers, false)?;
        Ok(())
    }

    fn stitch(&mut self, block: &Block) -> Result<(), CheckError> {
        let mut buffers = JsonBuffers::default();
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
            let bytes = block.bytes.get(piece.bytes.clone()).unwrap_or_default();
            self.feed(bytes, &mut buffers)?;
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

#[cfg(test)]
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
        feeder.feed(buf, &mut JsonBuffers::default())?;
        reader.consume(len);
    }
}

fn read_sliding<R: Read>(
    mut reader: R,
    state: &mut StreamState<impl Store>,
) -> Result<(), CheckError> {
    let mut feeder = Feeder::new(state);
    let mut buf = vec![0_u8; INITIAL_READ_BUFFER];
    let mut filled = 0_usize;
    loop {
        let Some(dst) = buf.get_mut(filled..) else {
            return Err(CheckError::io(feeder.line_no, "read buffer out of bounds"));
        };
        let n = match reader.read(dst) {
            Ok(n) => n,
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => {
                if filled > 0 {
                    let slice = buf.get(..filled).unwrap_or_default();
                    feeder.feed_inner(slice, &mut JsonBuffers::default(), false)?;
                }
                return Err(CheckError::io(feeder.line_no, err.to_string()));
            }
        };
        if n == 0 {
            if filled > 0 {
                let slice = buf.get(..filled).unwrap_or_default();
                feeder.feed_inner(slice, &mut JsonBuffers::default(), false)?;
            }
            return feeder.finish();
        }
        let was_full = n == dst.len();
        filled = filled.saturating_add(n);
        let consumed = {
            let slice = buf.get(..filled).unwrap_or_default();
            feeder.feed_inner(slice, &mut JsonBuffers::default(), true)?
        };
        let tail = filled.saturating_sub(consumed);
        if tail > 0 && consumed > 0 {
            buf.copy_within(consumed..filled, 0);
        }
        filled = tail;
        if was_full && buf.len() < MAX_READ_BUFFER && filled < buf.len() {
            let next_len = buf.len().saturating_mul(2).min(MAX_READ_BUFFER);
            buf.resize(next_len, 0);
        }
    }
}

pub fn read_blocks<R: Read + Send>(
    reader: R,
    state: &mut StreamState<impl Store>,
    readers: usize,
    size: usize,
) -> Result<(), CheckError> {
    if readers <= 1 {
        return read_sliding(reader, state);
    }
    let mut source = Source::new(reader, size);
    let mut block = Block::default();
    let mut feeder = Feeder::new(state);
    for _ in 0..UNSHARED_BLOCKS {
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
    for _ in 0..readers.saturating_add(EXTRA_BLOCKS) {
        let _ = give.send(Block::default());
    }
    scope(|scope| {
        let started = (1..readers).try_for_each(|_| {
            let (source, empties, ready) = (&source, &empties, ready.clone());
            let work = move || decode_blocks(source, empties, &ready);
            let thread = Builder::new().spawn_scoped(scope, work);
            thread
                .map(|_| ())
                .map_err(|err| CheckError::io(0, format!("failed to start a reader: {err}")))
        });
        drop(ready);
        let result = started.and_then(|()| stitch_all(&mut feeder, first, &blocks, &give));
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
