use bald_failure::Failure;
use std::collections::HashSet;
use std::{fs, io::Read, path::Path};

// Both fields participate in PG0181 duplicate detection. The time is the
// embedded FILETIME, independent of the file name or filesystem timestamps.
pub type Run = ([u8; 8], [u8; 16]);

/// Outer None delegates to pgomgr, inner None identifies foreign counts.
pub fn count_run(entry: &fs::DirEntry, signature: &[u8], database: &Path) -> Option<Option<Run>> {
    if !entry.file_type().ok()?.is_file() {
        return None;
    }
    let mut file = fs::File::open(entry.path()).ok()?;
    let mut head = [0; 80];
    file.read_exact(&mut head).ok()?;
    let size = u32::from_le_bytes(head[12..16].try_into().ok()?);
    if &head[..8] != b"OGOP\x14\0\0\0" || u64::from(size) != file.metadata().ok()?.len() {
        return None;
    }
    let run: Run = (head[16..24].try_into().ok()?, head[64..80].try_into().ok()?);
    if run.0 == [0; 8] || run.1 == [0; 16] {
        return None;
    }
    if &head[8..12] == signature {
        return Some(Some(run));
    }
    // Ignore a foreign signature only for another program's numbered
    // counts. Delegate stale, renamed and ambiguous files to pgomgr.
    let name = entry.file_name();
    let (stem, number) = Path::new(&name).file_stem()?.to_str()?.rsplit_once('!')?;
    (!stem.is_empty()
        && !number.is_empty()
        && number.bytes().all(|c| c.is_ascii_digit())
        && !stem.eq_ignore_ascii_case(database.file_stem()?.to_str()?))
    .then_some(None)
}

/// Decode MSF extents without buffering a whole stream or description.
#[derive(Default)]
pub struct History {
    runs: HashSet<Run>,
    head: [u8; 32],
    operation: [u8; 4],
    used: usize,
    padding: usize,
}

impl History {
    pub fn feed(&mut self, mut bytes: &[u8]) -> Result<(), Failure> {
        while !bytes.is_empty() {
            if self.padding != 0 {
                let n = bytes.len().min(self.padding);
                self.padding -= n;
                bytes = &bytes[n..];
                continue;
            }
            if self.used < 36 {
                let target =
                    if self.used < 32 { &mut self.head[self.used..] } else { &mut self.operation[self.used - 32..] };
                let n = target.len().min(bytes.len());
                target[..n].copy_from_slice(&bytes[..n]);
                self.used += n;
                bytes = &bytes[n..];
                continue;
            }
            let Some(end) = bytes.iter().position(|&b| b == 0) else {
                self.used = self.used.checked_add(bytes.len()).ok_or(Failure::DoesNotFit)?;
                break;
            };
            self.padding = (self.used + end + 1).wrapping_neg() & 7;
            self.used = 0;
            bytes = &bytes[end + 1..];
            let head = self.head;
            match u32::from_le_bytes(self.operation) {
                0 => self.runs.clear(), // /clear retains the preceding history
                1 => {
                    self.runs.insert((
                        head[8..16].try_into().map_err(|_| Failure::DoesNotFit)?,
                        head[16..32].try_into().map_err(|_| Failure::DoesNotFit)?,
                    ));
                }
                // Input objects (3) and PGUPDATE optimization reports (4)
                // carry no run identity and leave previously merged counts intact.
                3 | 4 if head[8..32] == [0; 24] => {}
                _ => return Err(Failure::Malformed),
            }
        }
        Ok(())
    }

    pub fn finish(self) -> Option<HashSet<Run>> {
        (self.used == 0 && self.padding == 0).then_some(self.runs)
    }
}

pub fn merged_runs(bytes: &[u8]) -> Option<HashSet<Run>> {
    let mut history = History::default();
    history.feed(bytes).ok()?;
    history.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn record(kind: u32, run: Run, text: &str) -> Vec<u8> {
        let mut data = vec![0; (36 + text.len() + 1).next_multiple_of(8)];
        data[8..16].copy_from_slice(&run.0);
        data[16..32].copy_from_slice(&run.1);
        data[32..36].copy_from_slice(&kind.to_le_bytes());
        data[36..36 + text.len()].copy_from_slice(text.as_bytes());
        data
    }

    #[test]
    fn handles_large_and_fragmented_history() {
        let run = ([1; 8], [3; 16]);
        let mut bytes = record(4, Run::default(), &"x".repeat(1 << 20));
        bytes.extend(record(1, run, "app!1.pgc"));
        for size in [7, 513, 65536] {
            let mut history = History::default();
            for chunk in bytes.chunks(size) {
                history.feed(chunk).unwrap();
            }
            assert_eq!(history.finish(), Some(HashSet::from([run])));
        }
    }

    #[test]
    fn clear_invalidates_only_earlier_merges() {
        let first = ([1; 8], [2; 16]);
        let second = ([3; 8], [4; 16]);
        let mut bytes = record(3, Run::default(), "foo.obj");
        bytes.extend(record(1, first, "app!1.pgc /weight 3"));
        bytes.extend(record(0, Run::default(), ""));
        bytes.extend(record(1, second, "東京!2.pgc /weight 1"));
        bytes.extend(record(4, Run::default(), "2 of 2 functions optimized"));
        assert_eq!(merged_runs(&bytes), Some(HashSet::from([second])));
        bytes.extend(record(1, first, "renamed.pgc /weight 1"));
        assert_eq!(merged_runs(&bytes), Some(HashSet::from([first, second])));
        bytes.extend(record(9, Run::default(), ""));
        assert!(merged_runs(&bytes).is_none());
    }

    #[test]
    fn unknown_report_with_a_run_identity_requires_the_merger() {
        let bytes = record(4, ([1; 8], [2; 16]), "unexpected");
        assert!(merged_runs(&bytes).is_none());
    }

    #[test]
    fn incomplete_history_cannot_prove_a_duplicate() {
        let bytes = record(1, ([1; 8], [2; 16]), "a.pgc");
        for end in 1..bytes.len() {
            assert!(merged_runs(&bytes[..end]).is_none());
        }
        let mut unterminated = bytes;
        unterminated[36..].fill(1);
        assert!(merged_runs(&unterminated).is_none());
    }
}
