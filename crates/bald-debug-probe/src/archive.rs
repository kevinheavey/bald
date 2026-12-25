//! The first object of an archive.
use super::{read_at, read_up_to};
use std::fs::File;
use std::io::{Read, Result, Seek, SeekFrom};
use std::path::Path;

/// The rest of a file from an offset.
pub(crate) struct Member(File, u64);

impl Read for Member {
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        self.0.read(buffer)
    }
}
impl Seek for Member {
    fn seek(&mut self, to: SeekFrom) -> Result<u64> {
        self.0.seek(match to {
            SeekFrom::Start(at) => SeekFrom::Start(at.saturating_add(self.1)),
            SeekFrom::End(_) | SeekFrom::Current(_) => to,
        })
    }
}

/// What the first object of the archive at `path` answers: `None` if `path` is no archive that holds its members.
pub(crate) fn member(path: &Path, question: fn(&mut Member, &[u8]) -> Option<bool>) -> Option<bool> {
    // (Opening a FIFO can take its only writer.)
    let mut file = path.is_file().then(|| File::open(path).ok()).flatten()?;
    let mut at = read_at(&mut file, 0, 8).filter(|magic| magic == b"!<arch>\n").map(|_| 8)?;
    loop {
        let header = read_at(&mut file, at, 60)?;
        at += 60;
        // The archive's tables are `/`, `//` and `/SYM64/`, and a member's long name is `/` and digits.
        if header[0] != b'/' || header[1].is_ascii_digit() {
            let mut member = Member(file, at);
            member.seek(SeekFrom::Start(0)).ok()?;
            let mut head = [0; 64];
            let read = read_up_to(&mut member, &mut head)?;
            return question(&mut member, &head[..read]);
        }
        let size: u64 = std::str::from_utf8(&header[48..58]).ok()?.trim().parse().ok()?;
        at = at.checked_add(size.checked_next_multiple_of(2)?)?;
    }
}
