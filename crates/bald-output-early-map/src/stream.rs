//! An output's bytes, written by a thread of its own while they are made.
//!
//! One file takes new pages from one thread at a time: on Linux 6.17 (ext4),
//! one thread writes 5.8 GiB/s to a fresh file, copying included, and more
//! of them less. Faulting the pages of a mapping in takes as long before a
//! byte is copied to them, and four threads that did so for Chromium's 6.4
//! GiB PDB spent 8 CPU seconds waiting for each other.

use bald_par::{Condvar, Mutex};
use bald_pdb_model::{OutputPiece, OutputStream};
use rayon::prelude::*;
use std::collections::VecDeque;
use std::os::unix::fs::FileExt as _;
use std::sync::Arc;

struct State {
    /// Pieces that would only wait in memory, and those that wait there anyway.
    made: VecDeque<OutputPiece>,
    kept: VecDeque<OutputPiece>,
    closed: bool,
    /// Blocks are to be allocated up to there, and are.
    reserve: u64,
    reserved: u64,
    /// Once closed, that much or more is not written.
    leave: usize,
    failed: Option<std::io::Error>,
}

impl Default for State {
    fn default() -> Self {
        Self {
            made: VecDeque::new(),
            kept: VecDeque::new(),
            closed: false,
            reserve: 0,
            reserved: 0,
            leave: usize::MAX,
            failed: None,
        }
    }
}

impl State {
    /// What to allocate now, before the first piece left is written: what is
    /// written has its blocks, or gets them with its pages.
    fn take_unallocated(&mut self) -> Option<(u64, u64)> {
        if self.reserve <= self.reserved {
            return None;
        }
        let left = self.made.iter().chain(&self.kept);
        let from = left.flat_map(|piece| &piece.parts).map(|&(_, at)| at).min()?.max(self.reserved);
        self.reserved = self.reserve;
        (from < self.reserved).then_some((from, self.reserved))
    }

    /// Whether to leave the rest, with `begun` bytes of a piece.
    fn leaves(&self, begun: usize) -> bool {
        let size = |piece: &OutputPiece| piece.parts.iter().map(|(range, _)| range.len()).sum::<usize>();
        self.closed
            && self.leave < usize::MAX
            && begun + self.made.iter().chain(&self.kept).map(size).sum::<usize>() >= self.leave
    }
}

#[derive(Default)]
struct Queue {
    state: Mutex<State>,
    changed: Condvar,
}

/// A file that a thread writes to.
pub struct FileStream {
    queue: Arc<Queue>,
    writer: Option<std::thread::JoinHandle<()>>,
}

impl FileStream {
    /// Write to `file` from now on; nothing if there is no thread for it.
    pub fn new(file: std::fs::File) -> Option<Self> {
        let queue = Arc::new(Queue::default());
        let shared = queue.clone();
        let writer = std::thread::Builder::new().spawn(move || shared.write_to(&file)).ok()?;
        Some(Self { queue, writer: Some(writer) })
    }

    /// Wait until all is written, or get what is left if that is `most`
    /// bytes or more.
    pub fn finish(mut self, most: usize) -> std::io::Result<Vec<OutputPiece>> {
        self.queue.state.with(|state| state.leave = most);
        self.close();
        self.queue.state.with(|state| {
            let left = state.made.drain(..).chain(state.kept.drain(..)).collect();
            state.failed.take().map_or(Ok(left), Err)
        })
    }

    fn close(&mut self) {
        self.queue.state.with(|state| state.closed = true);
        self.queue.changed.notify_all();
        if let Some(writer) = self.writer.take()
            && let Err(panic) = writer.join()
        {
            std::panic::resume_unwind(panic);
        }
    }
}

impl OutputStream for FileStream {
    fn write(&self, piece: OutputPiece, made: bool) {
        self.queue.state.with(|state| if made { &mut state.made } else { &mut state.kept }.push_back(piece));
        self.queue.changed.notify_one();
    }

    fn reserve(&self, size: u64) {
        self.queue.state.with(|state| state.reserve = state.reserve.max(size));
    }
}

impl Drop for FileStream {
    /// A failed link's output: leave out what is not written yet.
    fn drop(&mut self) {
        if self.writer.is_some() {
            self.queue.state.with(|state| {
                state.made.clear();
                state.kept.clear();
            });
            self.close();
        }
    }
}

impl Queue {
    fn write_to(&self, file: &std::fs::File) {
        loop {
            let next = self.changed.wait_while(
                &self.state,
                |state| state.made.is_empty() && state.kept.is_empty() && !state.closed,
                |state| {
                    if state.leaves(0) {
                        return None;
                    }
                    let wanted = state.take_unallocated();
                    state.made.pop_front().or_else(|| state.kept.pop_front()).map(|piece| (piece, wanted))
                },
            );
            let next = next.map(|(piece, wanted)| {
                // It only saves time: writing allocates what is left.
                if let Some((from, to)) = wanted
                    && bald_large_folio_output::large_folios(file)
                {
                    let _ = rustix::fs::fallocate(file, rustix::fs::FallocateFlags::KEEP_SIZE, from, to - from);
                }
                piece
            });
            let Some(OutputPiece { bytes, mut parts }) = next else { return };
            parts.reverse();
            let mut left: usize = parts.iter().map(|(range, _)| range.len()).sum();
            while let Some((range, at)) = parts.last_mut() {
                let step = range.start..range.end.min(range.start + STEP);
                if let Err(error) = file.write_all_at(&bytes.get()[step.clone()], *at) {
                    // The first error is the file's; what follows is dropped.
                    self.state.with(|state| state.failed = Some(error));
                    return;
                }
                left -= step.len();
                *at += step.len() as u64;
                range.start = step.end;
                if range.start == range.end {
                    parts.pop();
                }
                if left >= STEP && self.state.with(|state| state.leaves(left)) {
                    self.state.with(|state| state.kept.push_back(OutputPiece { bytes, parts }));
                    return;
                }
            }
        }
    }
}

/// Allocate the file's blocks for `pieces`, and from the last of those that
/// are near each other to its end at `size`, for `copy` and what is written
/// after it: on ext4 (Linux 6.17), eight threads fault 6 GiB/s of a file's
/// holes in, and 11 of its allocated blocks, which cost 25 ms a GiB.
pub fn allocate(file: &std::fs::File, pieces: &[OutputPiece], size: usize) -> std::io::Result<()> {
    for range in allocated(pieces, size as u64) {
        rustix::fs::fallocate(file, rustix::fs::FallocateFlags::empty(), range.start, range.end - range.start)?;
    }
    Ok(())
}

/// Blocks between pieces are allocated with them if there are fewer: a
/// piece's own may lie on both sides of others that are written.
const NEAR: u64 = 32 << 20;

fn allocated(pieces: &[OutputPiece], size: u64) -> Vec<std::ops::Range<u64>> {
    let parts = pieces.iter().flat_map(|piece| &piece.parts);
    let mut parts: Vec<_> = parts.map(|(range, at)| *at..*at + range.len() as u64).collect();
    parts.sort_unstable_by_key(|part| part.start);
    let mut ranges: Vec<std::ops::Range<u64>> = Vec::new();
    for part in parts {
        match ranges.last_mut().filter(|last| part.start < last.end + NEAR) {
            Some(last) => last.end = last.end.max(part.end),
            None => ranges.push(part),
        }
    }
    if let Some(last) = ranges.last_mut() {
        last.end = last.end.max(size);
    }
    ranges
}

pub fn write(file: &std::fs::File, pieces: Vec<OutputPiece>) -> std::io::Result<()> {
    for OutputPiece { bytes, parts } in pieces {
        for (range, at) in parts {
            file.write_all_at(&bytes.get()[range], at)?;
        }
    }
    Ok(())
}

/// Written at a time: what finishing may have to wait for.
const STEP: usize = 2 << 20;

/// What one job writes of the file: a large folio.
const JOB: usize = 2 << 20;

/// Copy `pieces`, which do not overlap, to the mapped file `out`.
///
/// Once nothing else is left to do, this is the faster way: eight threads
/// write 11 GiB/s through a mapping that takes large folios.
pub fn copy(par: &bald_par::Par, pieces: &[OutputPiece], out: &mut [u8]) {
    let mut parts: Vec<(usize, &[u8])> = (pieces.iter())
        .flat_map(|piece| piece.parts.iter().map(|(range, at)| (*at as usize, &piece.bytes.get()[range.clone()])))
        .collect();
    parts.sort_unstable_by_key(|&(at, _)| at);
    par.chunks_mut(out, JOB).enumerate().for_each(|(job, out)| {
        let start = job * JOB;
        let end = start + out.len();
        let first = parts.partition_point(|&(at, bytes)| at + bytes.len() <= start);
        for &(at, bytes) in parts[first..].iter().take_while(|&&(at, _)| at < end) {
            let (from, to) = (at.max(start), (at + bytes.len()).min(end));
            out[from - start..to - start].copy_from_slice(&bytes[from - at..to - at]);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::FileStream;
    use bald_pdb_model::{OutputBytes, OutputPiece, OutputStream as _};
    use std::sync::Arc;

    #[test]
    fn blocks_are_allocated_around_pieces() {
        let piece = |parts: &[(u64, usize)]| OutputPiece {
            bytes: OutputBytes::Owned(Vec::new()),
            parts: parts.iter().map(|&(at, len)| (0..len, at)).collect(),
        };
        let far = super::NEAR + 100;
        let pieces = [piece(&[(far, 10), (3 * far, 50)]), piece(&[(0, 56), (3 * far + 60, 5), (3 * far - 9, 2)])];
        let size = 4 * far;
        assert_eq!(super::allocated(&pieces, size), [0..56, far..far + 10, 3 * far - 9..size]);
        assert!(super::allocated(&[], size).is_empty());
    }

    #[test]
    fn what_a_thread_leaves_is_copied() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        let bytes: Arc<Vec<u8>> = Arc::new((0..40usize << 20).map(|at| (at / 4093 + at) as u8).collect());
        let size = bytes.len() + 5000;
        let output = tempfile::NamedTempFile::new().unwrap();
        let file = output.reopen().unwrap();
        let stream = FileStream::new(file.try_clone().unwrap()).unwrap();
        let step = 5_000_001;
        for from in (0..bytes.len()).step_by(step) {
            let to = (from + step).min(bytes.len());
            let parts = vec![(from + 99..to, from as u64 + 99), (from..from + 99, from as u64)];
            stream.write(OutputPiece { bytes: OutputBytes::Shared(bytes.clone()), parts }, from % 2 == 0);
        }
        stream.reserve(size as u64);
        stream.write(OutputPiece { bytes: OutputBytes::Owned(vec![0; 9]), parts: vec![(0..9, size as u64 - 9)] }, true);
        let left = stream.finish(1).unwrap();
        file.set_len(size as u64).unwrap();
        let mut out = std::fs::read(output.path()).unwrap();
        super::allocate(&file, &left, size).unwrap();
        bald_test_support_par::install(&pool, |par| super::copy(par, &left, &mut out));
        assert_eq!(out, [&bytes[..], &[0; 5000]].concat());
        super::write(&file, left).unwrap();
        assert_eq!(std::fs::read(output.path()).unwrap(), out);
    }
}
