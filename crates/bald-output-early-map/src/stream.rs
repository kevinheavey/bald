//! An output's bytes, written by a thread of its own while they are made.
//!
//! One file takes new pages from one thread at a time: on Linux 6.17 (ext4),
//! one thread writes 5.8 GiB/s to a fresh file, copying included, and more
//! of them less. Faulting the pages of a mapping in takes as long before a
//! byte is copied to them, and four threads that did so for Chromium's 6.4
//! GiB PDB spent 8 CPU seconds waiting for each other.

use bald_par::{Condvar, Mutex};
use bald_pdb_model::{OutputPiece, OutputStream};
use std::collections::VecDeque;
use std::os::unix::fs::FileExt as _;
use std::sync::Arc;

#[derive(Default)]
struct State {
    /// Pieces that would only wait in memory, and those that wait there anyway.
    made: VecDeque<OutputPiece>,
    kept: VecDeque<OutputPiece>,
    closed: bool,
    failed: Option<std::io::Error>,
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

    /// Wait until all is written.
    pub fn finish(mut self) -> std::io::Result<()> {
        self.close();
        self.queue.state.with(|state| state.failed.take()).map_or(Ok(()), Err)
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
                |state| state.made.pop_front().or_else(|| state.kept.pop_front()),
            );
            let Some(OutputPiece { bytes, parts }) = next else { return };
            for (range, at) in parts {
                if let Err(error) = file.write_all_at(&bytes.get()[range], at) {
                    // The first error is the file's; what follows is dropped.
                    self.state.with(|state| state.failed = Some(error));
                    return;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::FileStream;
    use bald_pdb_model::{OutputBytes, OutputPiece, OutputStream as _};
    use std::sync::Arc;

    #[test]
    fn a_file_gets_every_piece_and_the_first_error() {
        let output = tempfile::NamedTempFile::new().unwrap();
        let stream = FileStream::new(output.reopen().unwrap()).unwrap();
        let shared: Arc<Vec<u8>> = Arc::new((0..100).collect());
        stream.write(OutputPiece { bytes: OutputBytes::Shared(shared.clone()), parts: vec![(50..100, 0)] }, false);
        stream.write(OutputPiece { bytes: OutputBytes::Owned(vec![7; 9]), parts: vec![(0..4, 50), (4..9, 60)] }, true);
        stream.finish().unwrap();
        let expected = [&shared[50..], &[7; 4], &[0; 6], &[7; 5]].concat();
        assert_eq!(std::fs::read(output.path()).unwrap(), expected);

        let stream = FileStream::new(std::fs::File::open(output.path()).unwrap()).unwrap();
        for _ in 0..3 {
            stream.write(OutputPiece { bytes: OutputBytes::Owned(vec![1]), parts: vec![(0..1, 0)] }, true);
        }
        assert!(stream.finish().is_err());
    }
}
