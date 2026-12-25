//! Modules' streams, given to the file as they are built.
//!
//! A module's stream is in its builder's caches when it is done. Kept in
//! memory until all are, Chromium's took 5 GB of fresh pages, which were read
//! twice more from there. The blocks must not depend on the workers' timing:
//! rows get theirs in order, each once those before it have. Builders take
//! modules in order too, so few streams wait.

use crate::prefix::{Batch, FIRST, file_parts};
use anyhow::{Context, Result};
use bald_pdb_model::{OutputBytes, OutputPiece, OutputStream};
use bald_pdb_msf_copy::{Digest, PART, digest};
use bald_pdb_msf_write::write::{allocate_blocks, block_width};

pub struct Placer<'o> {
    /// The first row's first block may be this.
    first: u32,
    block_size: usize,
    hashed: bool,
    /// The PDB's file, if it takes streams already.
    out: Option<&'o dyn OutputStream>,
    state: bald_par::Mutex<State>,
    rows: Vec<bald_par::Once<Row>>,
}

struct State {
    /// The first row without blocks, and the first block after those of the
    /// rows before it.
    row: usize,
    block: u32,
    /// Streams of later rows, and how many of their last bytes may change.
    waiting: Vec<Option<(Vec<u8>, usize)>>,
    ready: Vec<Ready>,
    failed: Option<anyhow::Error>,
}

/// A stream with its blocks, to be copied by any worker.
struct Ready {
    row: usize,
    stream: Vec<u8>,
    blocks: Vec<u32>,
}

struct Row {
    blocks: Vec<u32>,
    digests: Vec<Digest>,
    /// What is still in memory: the rest of a copied stream.
    stream: Vec<u8>,
}

impl<'o> Placer<'o> {
    /// For `rows` streams, the first of a PDB with blocks of `block_size`, that
    /// go to `out`; without that, each stream only gets its blocks and, if
    /// `hashed`, its digests, which are the same.
    pub fn new(rows: usize, block_size: usize, hashed: bool, out: Option<&'o dyn OutputStream>) -> Self {
        Self::at(FIRST, rows, block_size, hashed, out)
    }

    /// `new`, for the streams after `batch`'s.
    pub fn after(batch: &Batch, rows: usize, out: Option<&'o dyn OutputStream>) -> Self {
        Self::at(batch.next, rows, batch.block_size, batch.hashed, out)
    }

    fn at(first: u32, rows: usize, block_size: usize, hashed: bool, out: Option<&'o dyn OutputStream>) -> Self {
        Self {
            first,
            block_size,
            hashed,
            out,
            state: bald_par::Mutex::new(State {
                row: 0,
                block: first,
                waiting: (0..rows).map(|_| None).collect(),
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
        // Whoever has time hands over what now has blocks, its own or another's.
        while let Some(ready) = self.state.with(|state| state.ready.pop()) {
            let row = ready.row;
            let _ = self.rows[row].set(self.copy(ready));
        }
    }

    fn copy(&self, Ready { stream, blocks, .. }: Ready) -> Row {
        let whole = blocks.len() * self.block_size;
        let mut digests = Vec::with_capacity(if self.hashed { blocks.len().div_ceil(PART) } else { 0 });
        if self.hashed {
            digests.extend(stream[..whole].chunks(self.block_size * PART).map(digest));
        }
        let stream = match self.out {
            Some(out) => {
                let rest = stream[whole..].to_vec();
                if whole != 0 {
                    let parts = file_parts(&blocks, self.block_size, usize::MAX).collect();
                    out.write(OutputPiece { bytes: OutputBytes::Owned(stream), parts }, true);
                }
                rest
            }
            None => stream,
        };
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
        let batch =
            Batch::placed(self.block_size, self.hashed, (self.first, state.block), blocks, digests, self.out.is_some());
        Ok((batch, streams))
    }
}

impl State {
    fn place(&mut self, stream: Vec<u8>, changing: usize, block_size: usize) -> Result<Ready> {
        let whole = u32::try_from(stream.len().saturating_sub(changing) / block_size)?;
        let blocks = allocate_blocks(&mut self.block, whole, block_width(block_size)?)?;
        Ok(Ready { row: self.row, stream, blocks })
    }
}
