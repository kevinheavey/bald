//! Conditional edges until nothing changes: a few passes over all of them,
//! then those still waiting, looked up as their functions come alive.

use super::{ArmedFdeGroup, Fde, Marks, dependents};
use bald_input_types::InputSectionId;

/// Links whose conditional edges form longer chains than this, each edge
/// waiting for the one before, finish by [`chase_waiting`].
const SCANS: usize = 8;

/// The steps of [`settle`].
pub trait Rounds {
    /// Apply every conditional edge once. Returns whether that marked
    /// anything.
    fn pass(&mut self) -> bool;
    /// Follow the ordinary edges of what a pass has marked.
    fn drain(&mut self);
    /// Follow all remaining edges.
    fn finish(&mut self);
}

/// Apply the conditional edges and re-drain until nothing changes.
pub fn settle<R: Rounds>(rounds: &mut R) {
    let mut scans = 0;
    while scans < SCANS {
        if !rounds.pass() {
            return;
        }
        rounds.drain();
        scans += 1;
    }
    rounds.finish();
}

/// A conditional edge that waits for its function: the function, then the
/// group of its record and the record's index there.
pub type Waiting = (InputSectionId, u32, u32);

/// Follow the ordinary edges of the marked sections in `worklist`, and the
/// `waiting` edges of each, in the order of their functions. The groups from
/// `shared` on are the `__start_`/`__stop_` ones, where all referrers of a
/// marker name the same range: `done` says, by where a range starts, which
/// are marked.
pub fn chase_waiting<M: Marks>(
    groups: &[ArmedFdeGroup],
    shared: usize,
    waiting: &[Waiting],
    done: &mut [bool],
    worklist: &mut Vec<InputSectionId>,
    marks: &mut M,
) {
    while let Some(section) = worklist.pop() {
        marks.expand(section, worklist);
        let mut at = first_waiting(waiting, section);
        while at < waiting.len() && waiting[at].0 == section {
            let group = waiting[at].1 as usize;
            let index = waiting[at].2 as usize;
            follow(&groups[group], index, group >= shared, section, done, worklist, marks);
            at += 1;
        }
    }
}

/// The first edge in `waiting` whose function is not below `section`.
fn first_waiting(waiting: &[Waiting], section: InputSectionId) -> usize {
    let mut low = 0;
    let mut high = waiting.len();
    while low < high {
        let middle = low + (high - low) / 2;
        if waiting[middle].0 < section {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// Mark what one record keeps alive with `section`, its function.
fn follow<M: Marks>(
    group: &ArmedFdeGroup,
    index: usize,
    shared: bool,
    section: InputSectionId,
    done: &mut [bool],
    worklist: &mut Vec<InputSectionId>,
    marks: &mut M,
) {
    let record = &group.fdes[index];
    if !(shared && claimed(done, record)) {
        mark_all(section, dependents(group, record), worklist, marks);
    }
}

/// Whether the range of this record is marked already. Claims it if not.
fn claimed(done: &mut [bool], record: &Fde) -> bool {
    if record.lsda_len == 0 {
        return true;
    }
    let start = record.lsda_start as usize;
    let before = done[start];
    done[start] = true;
    before
}

fn mark_all<M: Marks>(
    section: InputSectionId,
    targets: &[InputSectionId],
    worklist: &mut Vec<InputSectionId>,
    marks: &mut M,
) {
    for &target in targets {
        if marks.mark(section, target) {
            worklist.push(target);
        }
    }
}

/// Mark what the live functions of a group keep alive, and list what is
/// newly marked.
pub fn follow_group<M: Marks>(group: &ArmedFdeGroup, worklist: &mut Vec<InputSectionId>, marks: &mut M) {
    for record in &group.fdes {
        if marks.live(record.func) {
            mark_all(record.func, dependents(group, record), worklist, marks);
        }
    }
}

/// As [`follow_group`], for the `__start_`/`__stop_` group: a marker's
/// sections only once. See [`chase_waiting`] for `done`.
pub fn follow_shared<M: Marks>(
    group: &ArmedFdeGroup,
    done: &mut [bool],
    worklist: &mut Vec<InputSectionId>,
    marks: &mut M,
) {
    for record in &group.fdes {
        let start = record.lsda_start as usize;
        if record.lsda_len != 0 && !done[start] && marks.live(record.func) {
            done[start] = true;
            mark_all(record.func, dependents(group, record), worklist, marks);
        }
    }
}

/// The records of group `at` whose functions are not live.
pub fn waiting_records<M: Marks>(group: &ArmedFdeGroup, at: u32, marks: &M) -> Vec<Waiting> {
    let mut waiting = Vec::new();
    let mut index = 0;
    while index < group.fdes.len() {
        let func = group.fdes[index].func;
        if !marks.live(func) {
            waiting.push((func, at, index as u32));
        }
        index += 1;
    }
    waiting
}
