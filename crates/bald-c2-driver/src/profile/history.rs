//! pgomgr records training runs in PGD stream 12. Use it only to prove
//! a merge is redundant. Unknown layouts and I/O errors go to pgomgr.
use super::INFO_SIZE;
use bald_failure::Failure;
use bald_file_ranges::FileRanges;
use bald_msvc_profile::history::count_run;
use bald_pdb_msf::msf::Reader;

use std::fs;

use std::path::Path;

/// Stream the directory and keep only one count file open at a time.
/// Load history lazily, only if there are counts to check.
pub(super) fn all_merged(
    database: &Path,
    file: &FileRanges,
    reader: &Reader<'_, FileRanges>,
    info: &[u8; INFO_SIZE],
    base: Option<&Path>,
) -> Result<(), Failure> {
    let mut merged = None;
    for entry in fs::read_dir(database.parent().ok_or(Failure::Unproven)?).map_err(|_| Failure::Io)? {
        let entry = entry.map_err(|_| Failure::Io)?;
        if !Path::new(&entry.file_name()).extension().is_some_and(|e| e.eq_ignore_ascii_case("pgc")) {
            continue;
        }
        let Some(run) = count_run(&entry, &info[8..12], database).ok_or(Failure::Unproven)? else { continue };
        if info[19] & 0x10 != 0 {
            return Err(Failure::Unproven);
        }
        if merged.is_none() {
            merged = Some(bald_c2_artifacts::profile::history(file, reader, base, database).ok_or(Failure::Unproven)?);
        }
        if !merged.as_ref().ok_or(Failure::Unproven)?.contains(&run) {
            return Err(Failure::Unproven);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_pdb_msf_file::write::build_msf_with_block_size;

    #[test]
    fn every_file_must_have_a_known_run_in_this_database() {
        let dir = tempfile::tempdir().unwrap();
        let pgd = dir.path().join("app.pgd");
        let mut streams = vec![Vec::new(); 13];
        streams[12] = vec![0; 40];
        streams[12][8..16].fill(1);
        streams[12][16..32].fill(2);
        streams[12][32] = 1;
        let msf = bald_test_support_par::par(|par| build_msf_with_block_size(par, &streams, 512).unwrap());
        fs::write(&pgd, msf).unwrap();
        let file = FileRanges::open(&pgd).unwrap();
        let reader = Reader::from_ranges(&file).unwrap();
        let mut info = [0; INFO_SIZE];
        info[8..12].copy_from_slice(b"test");
        let confirmed = |info: &[u8; INFO_SIZE]| all_merged(&pgd, &file, &reader, info, None).is_ok();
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
        let mut foreign = pgc;
        foreign[8] ^= 1;
        fs::write(dir.path().join("another!2.pgc"), foreign).unwrap();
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
