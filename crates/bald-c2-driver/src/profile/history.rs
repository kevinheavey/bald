//! pgomgr records training runs in PGD stream 12. Use it only to prove
//! a merge is redundant. Unknown layouts and I/O errors go to pgomgr.
use super::INFO_SIZE;
use bald_file_ranges::{FileRanges, Ranges};
use bald_pdb_msf::msf::Reader;
use std::collections::HashSet;
use std::fs;
use std::io::Read;
use std::path::Path;

// Both fields participate in PG0181 duplicate detection. The time is the
// embedded FILETIME, independent of the file name or filesystem timestamps.
type Run = ([u8; 8], [u8; 16]);

fn count_run(entry: &fs::DirEntry, signature: &[u8]) -> Option<Run> {
    if !entry.file_type().ok()?.is_file() {
        return None;
    }
    let mut file = fs::File::open(entry.path()).ok()?;
    let mut head = [0; 80];
    file.read_exact(&mut head).ok()?;
    let size = u32::from_le_bytes(head[12..16].try_into().ok()?);
    if &head[..8] != b"OGOP\x14\0\0\0" || &head[8..12] != signature || u64::from(size) != file.metadata().ok()?.len() {
        return None;
    }
    let run: Run = (head[16..24].try_into().ok()?, head[64..80].try_into().ok()?);
    (run.0 != [0; 8] && run.1 != [0; 16]).then_some(run)
}

fn merged_runs(mut bytes: &[u8]) -> Option<HashSet<Run>> {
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

fn history(file: &FileRanges, reader: &Reader<'_, FileRanges>) -> Option<HashSet<Run>> {
    let runs = reader.stream_runs(12)?;
    let size: usize = runs.iter().map(|&(_, len)| len).sum();
    if size > 1 << 20 || runs.len() > 64 {
        return None;
    }
    let mut bytes = Vec::with_capacity(size);
    for (offset, len) in runs {
        bytes.extend_from_slice(&file.range(offset, len)?);
    }
    merged_runs(&bytes)
}

/// Stream the directory and keep only one count file open at a time.
/// Load the bounded history lazily, only if there are counts to check.
pub(super) fn all_merged(
    dir: &Path,
    file: &FileRanges,
    reader: &Reader<'_, FileRanges>,
    info: &[u8; INFO_SIZE],
) -> Option<()> {
    let mut merged = None;
    for entry in fs::read_dir(dir).ok()? {
        let entry = entry.ok()?;
        if !Path::new(&entry.file_name()).extension().is_some_and(|e| e.eq_ignore_ascii_case("pgc")) {
            continue;
        }
        if info[19] & 0x10 != 0 {
            return None;
        }
        if merged.is_none() {
            merged = Some(history(file, reader)?);
        }
        if !merged.as_ref()?.contains(&count_run(&entry, &info[8..12])?) {
            return None;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_pdb_msf_file::write::build_msf_with_block_size;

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

    #[test]
    fn every_file_must_have_a_known_run_in_this_database() {
        let dir = tempfile::tempdir().unwrap();
        let pgd = dir.path().join("app.pgd");
        let mut streams = vec![Vec::new(); 13];
        streams[12] = record(1, ([1; 8], [2; 16]), "app!1.pgc /weight 1");
        let msf = bald_test_support_par::par(|par| build_msf_with_block_size(par, &streams, 512).unwrap());
        fs::write(&pgd, msf).unwrap();
        let file = FileRanges::open(&pgd).unwrap();
        let reader = Reader::from_ranges(&file).unwrap();
        let mut info = [0; INFO_SIZE];
        info[8..12].copy_from_slice(b"test");
        let confirmed = |info: &[u8; INFO_SIZE]| all_merged(dir.path(), &file, &reader, info).is_some();
        let mut pgc = [0; 128];
        pgc[..12].copy_from_slice(b"OGOP\x14\0\0\0test");
        pgc[12..16].copy_from_slice(&128u32.to_le_bytes());
        pgc[16..24].fill(1);
        pgc[64..80].fill(2);
        for i in 0..300 {
            fs::write(dir.path().join(format!("input{i}.obj")), []).unwrap();
        }
        assert!(confirmed(&info));
        for i in 0..70 {
            fs::write(dir.path().join(format!("old!{i}.PGC")), pgc).unwrap();
        }
        assert!(confirmed(&info));
        let other = dir.path().join("app!4.pgc");
        // Changing the embedded time alone or the GUID alone is a new run.
        // Bad magic, version, signature or length also require the tool.
        for offset in [16, 64, 0, 4, 8, 12] {
            let mut changed = pgc;
            changed[offset] ^= 1;
            fs::write(&other, changed).unwrap();
            assert!(!confirmed(&info));
        }
        fs::write(&other, &pgc[..79]).unwrap();
        assert!(!confirmed(&info));
        fs::write(&other, pgc).unwrap();
        assert!(confirmed(&info));
        info[19] = 0x10;
        assert!(!confirmed(&info));
    }
}
