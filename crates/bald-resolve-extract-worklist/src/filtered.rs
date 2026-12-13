//! Keep each file's entries and optional causes together through the ordered
//! merge. Both parallel copies iterate the same runs, with no intermediate unzip.
use bald_resolve_extract_queue::{Cause, QueueEntry, QueueWriter};

#[derive(Default)]
pub(super) struct Run<'link, 'table> {
    entries: Vec<QueueEntry<'table>>,
    causes: Vec<Cause<'link>>,
}

impl<'link, 'table> Run<'link, 'table> {
    pub(super) fn collect(trace: bool, write: impl FnOnce(&mut QueueWriter<'_, 'table, Cause<'link>>)) -> Self {
        let mut run = Self::default();
        write(&mut QueueWriter::new(&mut run.entries, trace.then_some(&mut run.causes)));
        run
    }

    pub(super) fn append(self, queue: &mut Vec<QueueEntry<'table>>, causes: &mut Vec<Cause<'link>>) {
        queue.extend(self.entries);
        causes.extend(self.causes);
    }

    pub(super) fn append_parallel(
        par: &bald_par::Par,
        runs: &[Self],
        queue: &mut Vec<QueueEntry<'table>>,
        causes: &mut Vec<Cause<'link>>,
    ) {
        bald_parallel_write::append_runs(par, None, queue, runs.iter().map(|run| run.entries.as_slice()));
        bald_parallel_write::append_runs(par, None, causes, runs.iter().map(|run| run.causes.as_slice()));
    }
}
