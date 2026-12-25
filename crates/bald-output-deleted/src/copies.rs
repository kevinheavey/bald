//! Whether the copies kept of an output that its build deletes are of use.
//!
//! Keeping one means preparing a cache and writing the output twice, a
//! third more work than the link itself, though behind the build's back. A
//! link that is served from the copy does a fiftieth of the work. How many
//! are is the project's: of Oniguruma's optimized links two in three, of
//! tmux's none, as without room for patches only edits that keep every size
//! are patched. So after three links in a row that had a copy and linked in
//! full, the copy goes and the next four links are as if nothing had been
//! deleted; after one more such link the next eight, and so on to 64.

use std::path::{Path, PathBuf};

const PATIENCE: u8 = 3;
const LONGEST: u8 = 64;

/// What the note of a deleted output says, as two bytes. The empty note of a
/// rustc-driven output reads as none of either.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Record {
    /// Links in a row that had a copy and linked in full.
    misses: u8,
    /// The links still to pass without one.
    resting: u8,
}

impl Record {
    fn read(note: &Path) -> Self {
        match bald_input_cache_io::read_regular(note).as_deref() {
            Ok(&[misses, resting]) => Self { misses, resting: resting.min(LONGEST) },
            _ => Self::default(),
        }
    }

    fn after(self, served: bool) -> Self {
        if served {
            return Self::default();
        }
        let misses = self.misses.saturating_add(1);
        let resting = match misses.checked_sub(PATIENCE) {
            None => 0,
            Some(more) => 4u8.checked_shl(more.into()).filter(|&rest| rest != 0).unwrap_or(LONGEST).min(LONGEST),
        };
        Self { misses, resting }
    }
}

/// A link that keeps a copy, with what came of the last ones.
pub struct Copies {
    note: PathBuf,
    record: Record,
    /// Whether an earlier link left a copy for this one.
    had: bool,
}

impl Copies {
    /// `None` for a link that rests, which is counted.
    pub fn begin(note: PathBuf, cache: &Path) -> Option<Self> {
        let record = Record::read(&note);
        if record.resting != 0 {
            write(&note, Record { resting: record.resting - 1, ..record });
            return None;
        }
        Some(Self { note, record, had: bald_output_retain::path_beside(cache).exists() })
    }

    /// Note whether this link was `served` from the copy: whether to keep the next.
    pub fn linked(self, served: bool) -> bool {
        if !self.had {
            return true;
        }
        let record = self.record.after(served);
        if record != self.record {
            write(&self.note, record);
        }
        record.resting == 0
    }
}

fn write(note: &Path, record: Record) {
    let _ = bald_input_cache_io::write_regular(note, &[record.misses, record.resting]);
}

#[test]
fn misses_in_a_row_rest_for_longer_each_time() {
    let mut record = Record::default();
    let mut rests = Vec::new();
    for _ in 0..12 {
        record = record.after(false);
        rests.push(record.resting);
    }
    assert_eq!(rests, [0, 0, 4, 8, 16, 32, 64, 64, 64, 64, 64, 64]);
    assert_eq!(Record { misses: u8::MAX, resting: 0 }.after(false).resting, LONGEST);
    assert_eq!(record.after(true), Record::default());
    let note = tempfile::NamedTempFile::new().unwrap();
    assert_eq!(Record::read(note.path()), Record::default(), "rustc's empty note");
    write(note.path(), record);
    assert_eq!(Record::read(note.path()), record);
}
