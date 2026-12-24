//! Modules' streams, copied to the file as they are built.
//!
//! A module's stream is in its builder's caches when it is done. Kept in
//! memory until all are, Chromium's took 5 GB of fresh pages, which were read
//! twice more from there. The blocks must not depend on the workers' timing:
//! rows get theirs in order, each once those before it have. Builders take
//! modules in order too, so few streams wait.

use crate::prefix::{Batch, FIRST};
use anyhow::{Context, Result};
use bald_pdb_msf_copy::{Digest, PART, digest};
use bald_pdb_msf_write::write::{allocate_blocks, block_width, copy_stream};

pub struct Placer<'o> {
    block_size: usize,
    hashed: bool,
    copied: bool,
    state: bald_par::Mutex<State<'o>>,
    rows: Vec<bald_par::Once<Row>>,
}

struct State<'o> {
    /// The first row without blocks, and the first block after those of the
    /// rows before it.
    row: usize,
    block: u32,
    /// Streams of later rows, and how many of their last bytes may change.
    waiting: Vec<Option<(Vec<u8>, usize)>>,
    /// The file from byte `offset` on.
    out: Option<&'o mut [u8]>,
    offset: usize,
    ready: Vec<Ready<'o>>,
    failed: Option<anyhow::Error>,
}

/// A stream with its blocks, to be copied by any worker.
struct Ready<'o> {
    row: usize,
    stream: Vec<u8>,
    blocks: Vec<u32>,
    /// The file from the first of the blocks to the last.
    out: Option<&'o mut [u8]>,
}

struct Row {
    blocks: Vec<u32>,
    digests: Vec<Digest>,
    /// What is still in memory: the rest of a copied stream.
    stream: Vec<u8>,
}

impl<'o> Placer<'o> {
    /// For `rows` streams, the first of a PDB with blocks of `block_size`, in
    /// `out`, the start of its file; without that, each stream only gets its
    /// blocks and, if `hashed`, its digests, which are the same.
    pub fn new(rows: usize, block_size: usize, hashed: bool, out: Option<&'o mut [u8]>) -> Self {
        Self {
            block_size,
            hashed,
            copied: out.is_some(),
            state: bald_par::Mutex::new(State {
                row: 0,
                block: FIRST,
                waiting: (0..rows).map(|_| None).collect(),
                out,
                offset: 0,
                ready: Vec::new(),
                failed: None,
            }),
            rows: (0..rows).map(|_| bald_par::Once::new()).collect(),
        }
    }

    /// Row `row` is `stream`, whose last `changing` bytes are not final yet.
    pub fn submit(&self, row: usize, stream: Vec<u8>, changing: usize) {
        self.state.with(|state| {
            state.waiting[row] = Some((stream, changing));
            while let Some((stream, changing)) = state.waiting.get_mut(state.row).and_then(Option::take) {
                match state.place(stream, changing, self.block_size) {
                    Ok(ready) => state.ready.push(ready),
                    Err(error) => drop(state.failed.get_or_insert(error)),
                }
                state.row += 1;
            }
        });
        // Whoever has time copies what now has blocks, its own or another's.
        while let Some(ready) = self.state.with(|state| state.ready.pop()) {
            let row = ready.row;
            let _ = self.rows[row].set(self.copy(ready));
        }
    }

    fn copy(&self, Ready { stream, blocks, out, .. }: Ready<'_>) -> Row {
        let parts = || stream[..blocks.len() * self.block_size].chunks(self.block_size * PART).zip(blocks.chunks(PART));
        let mut digests = Vec::with_capacity(if self.hashed { blocks.len().div_ceil(PART) } else { 0 });
        let mut out = out;
        for (part, places) in parts() {
            if let Some(out) = &mut out {
                let from = (places[0] - blocks[0]) as usize * self.block_size;
                copy_stream(&mut out[from..], part, places, places[0], self.block_size);
            }
            if self.hashed {
                digests.push(digest(part));
            }
        }
        let stream = if out.is_some() { stream[blocks.len() * self.block_size..].to_vec() } else { stream };
        Row { blocks, digests, stream }
    }

    /// The batch of every row, and what is left of each in memory: the bytes
    /// after its blocks, or the whole stream where none was copied.
    pub fn finish(self) -> Result<(Batch, Vec<Vec<u8>>)> {
        let state = self.state.into_inner();
        if let Some(error) = state.failed {
            return Err(error);
        }
        let (mut blocks, mut digests, mut streams) = (Vec::new(), Vec::new(), Vec::new());
        for row in self.rows {
            let row = row.into_inner().context("a PDB module has no stream")?;
            blocks.push(row.blocks);
            digests.extend(row.digests);
            streams.push(row.stream);
        }
        let batch = Batch::placed(self.block_size, self.hashed, blocks, state.block, digests, self.copied);
        Ok((batch, streams))
    }
}

impl<'o> State<'o> {
    fn place(&mut self, stream: Vec<u8>, changing: usize, block_size: usize) -> Result<Ready<'o>> {
        let whole = u32::try_from(stream.len().saturating_sub(changing) / block_size)?;
        let blocks = allocate_blocks(&mut self.block, whole, block_width(block_size)?)?;
        let mut out = None;
        if let (Some(rest), [first, .., last] | [first @ last]) = (&mut self.out, &blocks[..]) {
            let (start, end) = (*first as usize * block_size, (*last as usize + 1) * block_size);
            let span = rest.split_off_mut(..end - self.offset).context("PDB modules exceed the space for them")?;
            out = Some(&mut span[start - self.offset..]);
            self.offset = end;
        }
        // One without a block has nothing to copy, but counts as copied.
        if self.out.is_some() && blocks.is_empty() {
            out = Some(&mut []);
        }
        Ok(Ready { row: self.row, stream, blocks, out })
    }
}
