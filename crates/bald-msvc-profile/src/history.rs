use std::collections::HashSet;

// Both fields participate in PG0181 duplicate detection. The time is the
// embedded FILETIME, independent of the file name or filesystem timestamps.
pub type Run = ([u8; 8], [u8; 16]);

pub fn merged_runs(mut bytes: &[u8]) -> Option<HashSet<Run>> {
    let mut runs = HashSet::new();
    while !bytes.is_empty() {
        // Merge time, source time and GUID, operation, NUL-terminated
        // description. Each record starts on an eight-byte boundary.
        let (head, text) = bytes.split_at_checked(36)?;
        let end = text.iter().position(|&b| b == 0)?;
        let size = (36 + end + 1).next_multiple_of(8);
        bytes = bytes.get(size..)?;
        match u32::from_le_bytes(head[32..36].try_into().ok()?) {
            0 => runs.clear(), // /clear retains the preceding history
            1 => {
                runs.insert((head[8..16].try_into().ok()?, head[16..32].try_into().ok()?));
            }
            // Input objects (3) and PGUPDATE optimization reports (4)
            // carry no run identity and leave previously merged counts intact.
            3 | 4 if head[8..32] == [0; 24] => {}
            _ => return None,
        }
    }
    Some(runs)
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
