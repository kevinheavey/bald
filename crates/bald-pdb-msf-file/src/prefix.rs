//! Streams' whole blocks, placed and copied before the rest of a PDB is known.
//!
//! A PDB's streams may take any blocks. Its types, its modules and then its
//! symbol records are most of a large one, and are ready well before the
//! indexes over them are. Their whole blocks come first in the file, a
//! [`Batch`] at a time, so workers copy each batch while later streams are
//! still being built. What is left of each stream (its last bytes, and the
//! list of global symbols that ends a module's) takes blocks after those.
//! The layout, and so the file, does not depend on what was copied early.

use anyhow::{Context, Result};
use bald_pdb_model::{OutputBytes, OutputPiece, OutputStream, SharedBytes};
use bald_pdb_msf_copy::{Digest, PART, digest};
use bald_pdb_msf_write::write::{allocate_blocks, block_width, choose_block_size};
use rayon::prelude::*;

/// Below this many bytes, the copy is too short to share.
const MIN: usize = 64 << 20;
/// The superblock, two free-page-map blocks and the directory's block map
/// come before every stream.
pub(crate) const FIRST: u32 = 4;

pub struct Batch {
    pub(crate) block_size: usize,
    pub(crate) hashed: bool,
    first: u32,
    /// Each row's blocks here, whole ones.
    pub(crate) blocks: Vec<Vec<u32>>,
    /// The first block after them.
    pub(crate) next: u32,
    /// The digest of each part, once all are hashed.
    pub(crate) digests: Option<Vec<Digest>>,
    /// Whether the file has the blocks' bytes.
    copied: bool,
    /// Words of each copied row that became known later, by their offsets in
    /// it: the writer of the whole file fills them in.
    fills: Vec<Vec<(usize, u32)>>,
}

impl Batch {
    /// Place the first streams of a PDB: of each row, all but its last
    /// `changing` bytes are final. `None` for a small PDB. With `hashed`,
    /// the copy also hashes each part, for a GUID of the contents.
    pub fn first(
        rows: &[&[u8]],
        changing: impl Fn(usize) -> usize,
        page_size: Option<usize>,
        hashed: bool,
    ) -> Result<Option<Self>> {
        let sizes: Vec<usize> = rows.iter().map(|row| row.len()).collect();
        if sizes.iter().sum::<usize>() < MIN {
            return Ok(None);
        }
        let block_size = match page_size {
            Some(size) => size,
            None => choose_block_size(&sizes)?,
        };
        Self::place(&sizes, changing, block_size, hashed, FIRST).map(Some)
    }

    /// Place rows of `sizes`, all final, first in a PDB of blocks of
    /// `block_size`.
    pub fn leading(sizes: &[usize], block_size: usize, hashed: bool) -> Result<Self> {
        Self::place(sizes, |_| 0, block_size, hashed, FIRST)
    }

    /// Place a row of `size`, all final, after this batch.
    pub fn following(&self, size: usize) -> Result<Self> {
        Self::place(&[size], |_| 0, self.block_size, self.hashed, self.next)
    }

    fn place(
        sizes: &[usize],
        changing: impl Fn(usize) -> usize,
        block_size: usize,
        hashed: bool,
        first: u32,
    ) -> Result<Self> {
        let width = block_width(block_size)?;
        let mut next = first;
        let blocks = sizes
            .iter()
            .enumerate()
            .map(|(i, size)| {
                let whole = u32::try_from(size.saturating_sub(changing(i)) / block_size)?;
                allocate_blocks(&mut next, whole, width)
            })
            .collect::<Result<_>>()?;
        Ok(Self { block_size, hashed, first, blocks, next, digests: None, copied: false, fills: Vec::new() })
    }

    /// The batch of rows that a `Placer` gave `blocks`, from `first` on.
    pub(crate) fn placed(
        block_size: usize,
        hashed: bool,
        (first, next): (u32, u32),
        blocks: Vec<Vec<u32>>,
        digests: Vec<Digest>,
        copied: bool,
    ) -> Self {
        Self { block_size, hashed, first, blocks, next, digests: Some(digests), copied, fills: Vec::new() }
    }

    pub fn rows(&self) -> usize {
        self.blocks.len()
    }

    /// Whether the file has every row's blocks.
    pub fn is_copied(&self) -> bool {
        self.copied
    }

    /// Whether its digests are made: a copy now would make others, of words
    /// that `fill` has separately.
    pub fn is_digested(&self) -> bool {
        self.digests.is_some()
    }

    /// Words of each row that its digests do not cover, by their offsets in
    /// it; those in blocks the file has already are `in_file`.
    pub fn fill(&mut self, par: &bald_par::Par, words: &[Vec<u32>], in_file: Vec<Vec<(usize, u32)>>) {
        if let Some(digests) = self.digests.as_mut().filter(|_| self.hashed) {
            let hash = |words: &Vec<u32>| digest(&words.iter().flat_map(|word| word.to_le_bytes()).collect::<Vec<_>>());
            par.extend(digests, par.iter(words).map(hash));
        }
        self.fills = in_file;
    }

    /// Write the words `fill` had for the file, all of which is `out`.
    pub(crate) fn write_fills(&self, par: &bald_par::Par, out: &mut [u8]) {
        let mut rest = out;
        let mut offset = 0;
        let mut jobs = Vec::new();
        for (blocks, fills) in self.blocks.iter().zip(&self.fills) {
            let (Some(&first), Some(&last)) = (blocks.first(), blocks.last()) else { continue };
            let (start, end) = (first as usize * self.block_size, (last as usize + 1) * self.block_size);
            let span = rest.split_off_mut(..end - offset).expect("a row lies inside the file");
            jobs.push((blocks, fills, &mut span[start - offset..]));
            offset = end;
        }
        par.into_iter(jobs).for_each(|(blocks, fills, out)| {
            for &(at, word) in fills {
                for (at, byte) in (at..).zip(word.to_le_bytes()) {
                    let block = (blocks[at / self.block_size] - blocks[0]) as usize;
                    out[block * self.block_size + at % self.block_size] = byte;
                }
            }
        });
    }

    /// A row's bytes, back from the file.
    fn read_back(&self, row: usize, file: &[u8]) -> Vec<u8> {
        let block = |&block: &u32| &file[block as usize * self.block_size..][..self.block_size];
        self.blocks[row].iter().flat_map(block).copied().collect()
    }

    /// How many bytes of a row are placed here.
    pub fn head(&self, row: usize) -> usize {
        self.blocks[row].len() * self.block_size
    }

    /// Where the batch's blocks start and end in the file.
    pub fn file_range(&self) -> std::ops::Range<usize> {
        self.first as usize * self.block_size..self.next as usize * self.block_size
    }

    /// Have `out`, the file, take `row`'s blocks.
    pub fn stream(&self, row: usize, bytes: &SharedBytes, out: &dyn OutputStream) {
        // What is made meanwhile goes first: not after all of a large row.
        const AT_ONCE: usize = 4 << 20;
        for part in file_parts(&self.blocks[row], self.block_size, AT_ONCE) {
            out.write(OutputPiece { bytes: OutputBytes::Shared(bytes.clone()), parts: vec![part] }, false);
        }
    }

    /// Have `out` take part of a row, from its byte `at` on, as far as the
    /// row's blocks go: `range` of `bytes`.
    pub fn stream_part(
        &self,
        row: usize,
        at: usize,
        (bytes, range): (OutputBytes, std::ops::Range<usize>),
        out: &dyn OutputStream,
    ) {
        let blocks = &self.blocks[row];
        let end = (at + range.len()).min(self.head(row));
        if at < end {
            let (first, last) = (at / self.block_size, (end - 1) / self.block_size);
            let start = first * self.block_size;
            let parts = file_parts(&blocks[first..=last], self.block_size, usize::MAX);
            let parts = parts.map(|(whole, place)| {
                let (from, to) = ((start + whole.start).max(at), (start + whole.end).min(end));
                let part = range.start + from - at..range.start + to - at;
                (part, place + (from - start - whole.start) as u64)
            });
            out.write(OutputPiece { bytes, parts: parts.collect() }, false);
        }
    }

    /// What each part of `bytes` hashes to, if the rows are hashed.
    pub fn digests_of(&self, par: &bald_par::Par, bytes: &[u8]) -> Digests {
        if !self.hashed {
            return Digests(Vec::new());
        }
        Digests(par.chunks(bytes, self.block_size * PART).map(digest).collect())
    }

    /// How many of `size` bytes whole blocks take.
    pub fn whole_blocks(&self, size: usize) -> usize {
        size / self.block_size * self.block_size
    }

    /// Whether the PDB's GUID is a hash of its contents.
    pub fn is_hashed(&self) -> bool {
        self.hashed
    }

    /// The batch, not copied yet, once its rows were hashed to these.
    pub fn digested(&mut self, digests: Digests) {
        self.digests = Some(digests.0);
    }

    /// The batch, once the file took its rows, which hash to these.
    pub fn copied(&mut self, digests: Digests) {
        self.digests = Some(digests.0);
        self.copied = true;
    }

    /// Each part, a run of up to [`PART`] blocks of a row, in file order.
    pub(crate) fn parts<'a>(&'a self, rows: &'a [&'a [u8]]) -> impl Iterator<Item = (&'a [u8], &'a [u32])> {
        rows.iter().zip(&self.blocks).flat_map(|(row, blocks)| {
            row[..blocks.len() * self.block_size].chunks(self.block_size * PART).zip(blocks.chunks(PART))
        })
    }
}

/// What each part hashes to.
pub struct Digests(Vec<Digest>);

impl Digests {
    /// Those of a first row that hashes to `digest`, and then these.
    pub fn after(self, digest: Digest) -> Self {
        Self(vec![digest]).then(self)
    }

    /// These, and then `others`.
    pub fn then(self, others: Self) -> Self {
        Self([self.0, others.0].concat())
    }
}

/// The parts of a row that lie together in the file, of up to `at_once`
/// bytes, each with where it is there.
pub(crate) fn file_parts(
    blocks: &[u32],
    block_size: usize,
    at_once: usize,
) -> impl Iterator<Item = (std::ops::Range<usize>, u64)> {
    let runs = blocks.chunk_by(|&a, &b| a + 1 == b).flat_map(move |run| run.chunks((at_once / block_size).max(1)));
    runs.scan(0, move |at, run| {
        let start = *at;
        *at += run.len() * block_size;
        Some((start..*at, u64::from(run[0]) * block_size as u64))
    })
}

/// What batches placed of a file's streams, for the writer of the whole.
#[derive(Default)]
pub struct Placed<'a> {
    /// The batches in file order, and their rows; none for one that is in
    /// the file and no longer in memory.
    pub batches: Vec<(Batch, Vec<&'a [u8]>)>,
    /// Which stream starts with which batch's which row. The writer is
    /// given only the rest of such a stream.
    pub heads: Vec<Head>,
}

pub struct Head {
    pub stream: usize,
    pub batch: usize,
    pub row: usize,
}

impl Placed<'_> {
    pub(crate) fn blocks(&self, head: &Head) -> &[u32] {
        &self.batches[head.batch].0.blocks[head.row]
    }

    /// The file's streams whole, for one whose blocks have another size;
    /// `file` has what is not in memory.
    pub(crate) fn whole(&self, tails: &[impl AsRef<[u8]>], file: &[u8]) -> Result<Vec<Vec<u8>>> {
        let mut whole: Vec<Vec<u8>> = tails.iter().map(|tail| tail.as_ref().to_vec()).collect();
        for head in &self.heads {
            let (batch, rows) = &self.batches[head.batch];
            let slot = whole.get_mut(head.stream).context("a placed PDB stream is not in the file")?;
            *slot = match rows.get(head.row) {
                Some(row) => [&row[..batch.head(head.row)], slot].concat(),
                None => [&batch.read_back(head.row, file), &slot[..]].concat(),
            };
        }
        Ok(whole)
    }

    /// Whether `whole` needs the file, and where its part of that ends.
    pub(crate) fn in_file(&self) -> Option<usize> {
        let (last, _) = self.batches.last()?;
        let absent = |(batch, rows): &(Batch, Vec<&[u8]>)| rows.is_empty() && !batch.blocks.is_empty();
        self.batches.iter().any(absent).then_some(last.file_range().end)
    }
}
