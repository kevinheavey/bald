//! Logical MSVC profile identity for code generation.
use bald_file_ranges::FileRanges;
use bald_pdb_msf::msf::Reader;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::path::Path;
use twox_hash::XxHash3_128;

// Hash the logical streams, including external edits absent from merge
// history. C2 advances the MSF age and repacks pages even on a cache hit.
// Stream zero is the previous directory, not part of the current profile.
pub fn digest(database: &Path, base: Option<&Path>) -> Option<[u8; 16]> {
    let mut file = super::open(database)?;
    super::memo(&mut file, base, "c2pgd", streams)
}

fn streams(file: &mut File) -> Option<[u8; 16]> {
    let ranges = FileRanges::new(file.try_clone().ok()?).ok()?;
    let reader = Reader::from_ranges(&ranges).ok()?;
    let mut hash = XxHash3_128::new();
    let mut block = vec![0; 256 * 1024];
    for index in 1..reader.stream_count() {
        let Some(runs) = reader.stream_runs(index) else {
            hash.write(&u64::MAX.to_le_bytes());
            continue;
        };
        let size: usize = runs.iter().map(|&(_, len)| len).sum();
        hash.write(&(size as u64).to_le_bytes());
        let mut first = true;
        for (offset, mut len) in runs {
            file.seek(SeekFrom::Start(offset as u64)).ok()?;
            while len > 0 {
                let n = len.min(block.len());
                file.read_exact(&mut block[..n]).ok()?;
                if index == 1 && first && n >= 12 {
                    // The PDB info header stores its age after the version and signature.
                    block[8..12].fill(0);
                }
                hash.write(&block[..n]);
                len -= n;
                first = false;
            }
        }
    }
    Some(hash.finish_128().to_le_bytes())
}
