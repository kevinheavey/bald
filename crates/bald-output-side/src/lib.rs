use bald_binary_read::endian::{ByteOrder, Le};
use bald_failure::Failure;
use bald_input_cache_io::stat_path;
use bald_input_name::MetadataIdentity;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};

/// Record published paths, including ctime so replacing or restoring a file
/// cannot make a different side output pass an old proof.
pub fn output_proof(paths: &[PathBuf]) -> Option<Vec<u8>> {
    Some(SideOutputs::read(paths)?.proof())
}

/// How many hard links each of `paths` has.
#[cfg(unix)]
fn links(paths: &[PathBuf]) -> Vec<Option<u64>> {
    use std::os::unix::fs::MetadataExt as _;
    paths.iter().map(|path| path.metadata().ok().map(|meta| meta.nlink())).collect()
}
/// Metadata has no change time here, so a hard link does not alter [`output_proof`].
#[cfg(not(unix))]
fn links(_paths: &[PathBuf]) -> Vec<Option<u64>> {
    Vec::new()
}

/// The proof of `paths`, the files a link wrote as `written`, and what
/// `capture` read of them. `None` if one changed meanwhile, but Cargo
/// hard-links the outputs as soon as the link releases it. That moves their
/// change times and no byte: then this starts again.
pub fn prove<T>(
    paths: &[PathBuf],
    written: &[Option<MetadataIdentity>],
    mut capture: impl FnMut() -> T,
) -> Option<(Vec<u8>, T)> {
    // Cargo makes one link of each output.
    for _ in 0..=paths.len() {
        let linked = links(paths);
        let proof = output_proof(paths)?;
        if !paths.iter().map(|path| stat_path(path).map(|(_, identity)| identity)).eq(written.iter().copied()) {
            return None;
        }
        let captured = capture();
        if output_proof(paths)? == proof {
            return Some((proof, captured));
        }
        if links(paths) == linked {
            return None;
        }
    }
    None
}

/// Identities a patch read and verified. Refresh only outputs it deliberately
/// wrote; an untouched artifact must never be certified after another writer
/// modified it while the patch was being prepared or committed.
pub struct SideOutputs {
    entries: Vec<SideOutput>,
}

struct SideOutput {
    path: PathBuf,
    record: Vec<u8>,
}
impl SideOutputs {
    pub fn read(paths: &[PathBuf]) -> Option<Self> {
        Some(Self {
            entries: paths
                .iter()
                .map(|p| Some(SideOutput { path: p.clone(), record: path_proof::<false>(p)? }))
                .collect::<Option<_>>()?,
        })
    }
    pub fn proof(&self) -> Vec<u8> {
        let mut bytes = b"BPEOUTSD".to_vec();
        for SideOutput { record, .. } in &self.entries {
            bytes.extend_from_slice(record);
        }
        bytes
    }
    /// An absence snapshot contains no artifact bytes that need a replay seal.
    pub fn all_missing(&self) -> bool {
        self.entries.iter().all(|SideOutput { record, .. }| {
            record.get(..4).is_some_and(|length| {
                let length = u32::from_le_bytes(length.try_into().unwrap()) as usize;
                length.checked_add(5) == Some(record.len()) && record.last() == Some(&0)
            })
        })
    }
    /// Compare the recorded identities, allowing only named outputs to differ.
    /// Parse the complete old record so malformed or reordered paths decline.
    pub fn matches_except(&self, old: &[u8], allowed: &[&Path]) -> bool {
        let parse = || -> Option<bool> {
            let mut bytes = old.strip_prefix(b"BPEOUTSD")?;
            for SideOutput { path, record: current } in &self.entries {
                let before = bytes;
                let len = Le::read::<u32>(bytes, 0)? as usize;
                let name = bytes.get(4..4usize.checked_add(len)?)?;
                if name != path.to_str()?.as_bytes() {
                    return None;
                }
                bytes = bytes.get(4 + len..)?;
                let size = match *bytes.first()? {
                    0 => 1,
                    1 => 41,
                    _ => return None,
                };
                bytes = bytes.get(size..)?;
                let record = before.get(..before.len() - bytes.len())?;
                if record != current && !allowed.contains(&path.as_path()) {
                    return Some(false);
                }
            }
            Some(bytes.is_empty())
        };
        parse() == Some(true)
    }
    /// The paths whose identity differs from `old`'s in their times alone:
    /// the same file and size, and the change time moved, or the
    /// modification time too where it is now `dated` (a build tool set its
    /// outputs' times; Siso gives every output of a step whose bytes came
    /// out unchanged one new time). `None` if anything else differs, or
    /// `old` does not parse.
    pub fn time_drift(&self, old: &[u8], dated: Option<u64>) -> Option<Vec<PathBuf>> {
        let mut bytes = old.strip_prefix(b"BPEOUTSD")?;
        let mut drifted = Vec::new();
        for SideOutput { path, record: current } in &self.entries {
            let len = Le::read::<u32>(bytes, 0)? as usize;
            let size = match *bytes.get(4 + len)? {
                0 => 1,
                1 => 41,
                _ => return None,
            };
            let record = bytes.get(..4 + len + size)?;
            bytes = &bytes[record.len()..];
            if record == current.as_slice() {
                continue;
            }
            // Name and presence, then size, modification time, file and
            // device; the change time is the last eight bytes.
            let (size_end, mtime_end, fixed) = (4 + len + 9, 4 + len + 17, 4 + len + 1 + 32);
            if size != 41 || current.len() != record.len() || record[..size_end] != current[..size_end] {
                return None;
            }
            let mtime = Le::read::<u64>(current, size_end)?;
            let mtime_held = record[size_end..mtime_end] == current[size_end..mtime_end] || dated == Some(mtime);
            if !mtime_held || record[mtime_end..fixed] != current[mtime_end..fixed] {
                return None;
            }
            drifted.push(path.clone());
        }
        bytes.is_empty().then_some(drifted)
    }
    /// Whether these are `old`'s outputs but for `paths`, now other files of
    /// the same sizes and modification times.
    pub fn copied(&self, old: &[u8], paths: &[&Path]) -> bool {
        let recorded = |path: &Path| {
            // The records before `path`'s have their recorded lengths, or
            // the prefix compared below differs.
            let mut at = b"BPEOUTSD".len();
            for entry in &self.entries {
                if entry.path == path {
                    // Name and presence, then size and modification time.
                    let same = 4 + path.to_str()?.len() + 17;
                    let (record, now) = (old.get(at..at + entry.record.len())?, &entry.record);
                    return Some(now.len() == same + 24 && record[..same] == now[..same]);
                }
                at += entry.record.len();
            }
            None
        };
        paths.iter().all(|path| recorded(path) == Some(true)) && self.matches_except(old, paths)
    }
    /// Refresh a small replayed artifact only when the published bytes are
    /// exactly the payload written, with a stable identity across the read.
    pub fn refresh_bytes(&mut self, path: &Path, expected: &[u8]) -> bool {
        let Some(entry) = self.entries.iter_mut().find(|entry| entry.path == path) else {
            return false;
        };
        let Some(record) = path_proof::<true>(path) else {
            return false;
        };
        let matches = || -> Option<bool> {
            let file = bald_input_cache_io::open_regular::<false>(path).ok()?;
            if file.metadata().ok()?.len() != expected.len() as u64 {
                return Some(false);
            }
            if expected.is_empty() {
                return Some(true);
            }
            // SAFETY: read-only mapping held only while verifying this artifact.
            let bytes = unsafe { memmap2::Mmap::map(&file).ok()? };
            Some(bytes.as_ref() == expected)
        };
        if matches() != Some(true) || path_proof::<true>(path).as_ref() != Some(&record) {
            return false;
        }
        entry.record = record;
        true
    }
    /// Give an output that this link kept a new time, if it is older than
    /// `image`: a build system compares each output with the inputs. Whether
    /// it did; `None` if the output is no longer the one verified.
    pub fn renew(&mut self, path: &Path, image: u64) -> Option<bool> {
        let entry = self.entries.iter_mut().find(|entry| entry.path == path)?;
        let current = path_proof::<false>(path)?;
        if current != entry.record {
            return None;
        }
        // Name and presence, then size, modification time, file and device.
        let modified = 4 + path.to_str()?.len() + 9;
        let Some(time) = current.get(modified..modified + 8) else { return Some(false) };
        if u64::from_le_bytes(time.try_into().ok()?) >= image || bald_input_cache_io::touch_modified(path).is_err() {
            return Some(false);
        }
        let renewed = path_proof::<true>(path)?;
        let file = modified + 8..modified + 24;
        if renewed[..modified] != current[..modified] || renewed[file.clone()] != current[file] {
            return None;
        }
        entry.record = renewed;
        Some(true)
    }
    pub fn refresh(&mut self, path: &Path) -> bool {
        let Some(entry) = self.entries.iter_mut().find(|entry| entry.path == path) else {
            return false;
        };
        let Some(record) = path_proof::<true>(path) else {
            return false;
        };
        entry.record = record;
        true
    }
}
fn path_proof<const REQUIRED: bool>(path: &Path) -> Option<Vec<u8>> {
    let name = path.to_str()?;
    let mut bytes = u32::try_from(name.len()).ok()?.to_le_bytes().to_vec();
    bytes.extend_from_slice(name.as_bytes());
    if let Some((metadata, id)) = stat_path(path) {
        if !metadata.is_file() {
            return None;
        }
        bytes.push(1);
        let ctime_ns = bald_input_name::change_time_ns(&metadata);
        for value in [id.size, id.mtime_ns, id.inode, id.device, ctime_ns] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    } else if !REQUIRED && !path.exists() {
        bytes.push(0);
    } else {
        return None;
    }
    Some(bytes)
}

pub fn save_bytes(path: &Path, bytes: &[u8]) -> Result<(), Failure> {
    save_with(path, |file| file.write_all(bytes))
}

/// Publish a streamed record atomically, leaving the previous file on error.
pub fn save_with(path: &Path, write: impl FnOnce(&mut std::fs::File) -> std::io::Result<()>) -> Result<(), Failure> {
    // Side caches must never make an invalid output path valid. Atomic
    // replacement already fails harmlessly when its parent does not exist.
    bald_atomic_write::replace_with(path, write).map_err(|_| Failure::Io)
}

pub fn read_bounded<const MAXIMUM: usize>(path: &Path) -> Option<Vec<u8>> {
    let file = bald_input_cache_io::open_regular::<false>(path).ok()?;
    if file.metadata().ok()?.len() > MAXIMUM as u64 {
        return None;
    }
    let mut bytes = Vec::new();
    file.take(MAXIMUM as u64 + 1).read_to_end(&mut bytes).ok()?;
    (bytes.len() <= MAXIMUM).then_some(bytes)
}

#[cfg(test)]
mod tests {
    use super::{SideOutputs, output_proof};
    #[test]
    fn missing_proofs_keep_their_path_order_after_one_refresh() {
        let directory = tempfile::tempdir().unwrap();
        let mut paths = [directory.path().join("a"), directory.path().join("b")];
        let mut held = SideOutputs::read(&paths).unwrap();
        assert!(held.all_missing());
        let old = held.proof();
        std::fs::write(&paths[1], b"updated").unwrap();
        assert!(held.refresh_bytes(&paths[1], b"updated"));
        assert!(!held.all_missing());
        assert!(held.matches_except(&old, &[&paths[1]]));
        assert!(!held.matches_except(&old, &[&paths[0]]));
        assert_eq!(Some(held.proof()), output_proof(&paths));
        paths.reverse();
        assert!(!held.matches_except(&output_proof(&paths).unwrap(), &[&paths[1], &paths[0]]));
    }

    /// A build tool setting an output's times moves its change time alone
    /// (Siso, for every output of a step): that, and nothing else, is drift.
    #[test]
    fn only_moved_times_are_drift() {
        let directory = tempfile::tempdir().unwrap();
        let paths = [directory.path().join("app.pdb"), directory.path().join("app.map")];
        std::fs::write(&paths[0], b"pdb").unwrap();
        let sides = SideOutputs::read(&paths).unwrap();
        let recorded = sides.proof();
        assert_eq!(sides.time_drift(&recorded, None), Some(Vec::new()));
        // The first record ends in its change time; then the map's absence.
        let first = 8 + 4 + paths[0].to_str().unwrap().len() + 41;
        let mut moved = recorded.clone();
        moved[first - 1] ^= 1;
        assert_eq!(sides.time_drift(&moved, None), Some(vec![paths[0].clone()]));
        // A moved modification time alone is no drift.
        let mut rewritten = recorded.clone();
        rewritten[first - 25] ^= 1;
        assert_eq!(sides.time_drift(&rewritten, None), None);
        assert_eq!(sides.time_drift(&recorded[..recorded.len() - 1], None), None);
        // A modification time moved to the one the image was dated is drift.
        let recorded_mtime = u64::from_le_bytes(recorded[first - 32..first - 24].try_into().unwrap());
        let mut dated = recorded.clone();
        dated[first - 32..first - 24].copy_from_slice(&(recorded_mtime ^ 1).to_le_bytes());
        assert_eq!(sides.time_drift(&dated, Some(recorded_mtime)), Some(vec![paths[0].clone()]));
        assert_eq!(sides.time_drift(&dated, Some(recorded_mtime ^ 2)), None);
        assert_eq!(sides.time_drift(&dated, None), None);
    }
    #[test]
    fn a_copy_stands_for_the_recorded_output_and_nothing_else_does() {
        let directory = tempfile::tempdir().unwrap();
        let paths = [directory.path().join("app.lib"), directory.path().join("app.pdb")];
        paths.iter().for_each(|path| std::fs::write(path, b"bytes").unwrap());
        let recorded = output_proof(&paths).unwrap();
        let time = std::fs::metadata(&paths[1]).unwrap().modified().unwrap();
        let replace = |bytes: &[u8], time| {
            let copy = directory.path().join("copy");
            std::fs::write(&copy, bytes).unwrap();
            std::fs::File::options().write(true).open(&copy).unwrap().set_modified(time).unwrap();
            std::fs::rename(&copy, &paths[1]).unwrap();
            SideOutputs::read(&paths).unwrap()
        };
        let copy = replace(b"bytes", time);
        assert_ne!(copy.proof(), recorded);
        assert!(copy.copied(&recorded, &[&paths[1]]));
        assert!(!copy.copied(&recorded, &[&paths[0]]));
        assert!(!copy.copied(&recorded[..recorded.len() - 1], &[&paths[1]]));
        assert!(!replace(b"longer bytes", time).copied(&recorded, &[&paths[1]]));
        let later = time + std::time::Duration::from_secs(1);
        assert!(!replace(b"bytes", later).copied(&recorded, &[&paths[1]]));
        replace(b"bytes", time);
        let both = paths.each_ref().map(std::path::PathBuf::as_path);
        let first = std::fs::metadata(&paths[0]).unwrap().modified().unwrap();
        let replace_first = |bytes: &[u8]| {
            let copy = directory.path().join("copy");
            std::fs::write(&copy, bytes).unwrap();
            std::fs::File::options().write(true).open(&copy).unwrap().set_modified(first).unwrap();
            std::fs::rename(&copy, &paths[0]).unwrap();
            SideOutputs::read(&paths).unwrap()
        };
        assert!(replace_first(b"bytes").copied(&recorded, &both));
        assert!(!replace_first(b"bytes").copied(&recorded, &[&paths[1]]));
        assert!(!replace_first(b"longer").copied(&recorded, &both));
        std::fs::write(&paths[0], b"other").unwrap();
        assert!(!SideOutputs::read(&paths).unwrap().copied(&recorded, &[&paths[1]]));
        std::fs::remove_file(&paths[1]).unwrap();
        assert!(!SideOutputs::read(&paths).unwrap().copied(&recorded, &[&paths[1]]));
    }
    #[test]
    fn only_a_verified_older_output_is_given_a_new_time() {
        let directory = tempfile::tempdir().unwrap();
        let paths = [directory.path().join("app.pdb"), directory.path().join("app.map")];
        std::fs::write(&paths[0], b"pdb").unwrap();
        let mut sides = SideOutputs::read(&paths).unwrap();
        let recorded = sides.proof();
        // Not older than the image, or not there.
        assert_eq!(sides.renew(&paths[0], 0), Some(false));
        assert_eq!(sides.renew(&paths[1], u64::MAX), Some(false));
        assert_eq!(sides.proof(), recorded);
        std::thread::sleep(std::time::Duration::from_millis(20));
        assert_eq!(sides.renew(&paths[0], u64::MAX), Some(true));
        assert_ne!(sides.proof(), recorded);
        assert_eq!(Some(sides.proof()), output_proof(&paths));
        // Someone else's bytes are not certified, nor touched.
        std::fs::write(&paths[0], b"another").unwrap();
        let theirs = output_proof(&paths);
        assert_eq!(sides.renew(&paths[0], u64::MAX), None);
        assert_eq!(output_proof(&paths), theirs);
    }
    #[test]
    fn absence_snapshots_distinguish_empty_files_and_nonregular_paths() {
        let directory = tempfile::tempdir().unwrap();
        let paths = [directory.path().join("manifest"), directory.path().join("map")];
        let missing = SideOutputs::read(&paths).unwrap();
        assert!(missing.all_missing());
        std::fs::write(&paths[0], b"").unwrap();
        let present = SideOutputs::read(&paths).unwrap();
        assert!(!present.all_missing());
        assert_ne!(present.proof(), missing.proof());
        std::fs::remove_file(&paths[0]).unwrap();
        assert_eq!(SideOutputs::read(&paths).unwrap().proof(), missing.proof());
        std::fs::create_dir(&paths[1]).unwrap();
        assert!(SideOutputs::read(&paths).is_none());
    }
    #[test]
    fn a_failed_stream_does_not_replace_the_previous_record() {
        use std::io::Write;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("record");
        std::fs::write(&path, b"previous").unwrap();
        assert!(
            super::save_with(&path, |file| {
                file.write_all(b"incomplete")?;
                Err(std::io::Error::other("interrupted record"))
            })
            .is_err()
        );
        assert_eq!(std::fs::read(&path).unwrap(), b"previous");
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
    }

    #[test]
    fn a_replayed_map_refresh_cannot_certify_someone_elses_bytes() {
        let directory = tempfile::tempdir().unwrap();
        let map = directory.path().join("map");
        let mut held = SideOutputs::read(std::slice::from_ref(&map)).unwrap();
        let missing = held.proof();
        std::fs::write(&map, b"external map").unwrap();
        assert!(!held.refresh_bytes(&map, b"replayed map"));
        assert_eq!(held.proof(), missing);
        std::fs::write(&map, b"replayed map").unwrap();
        assert!(held.refresh_bytes(&map, b"replayed map"));
        assert_eq!(Some(held.proof()), output_proof(std::slice::from_ref(&map)));
        std::fs::remove_file(&map).unwrap();
        assert!(!held.refresh_bytes(&map, b"replayed map"));
    }

    #[test]
    fn refreshing_a_deliberately_written_output_requires_it_to_exist() {
        let directory = tempfile::tempdir().unwrap();
        let map = directory.path().join("map");
        std::fs::write(&map, b"original map").unwrap();
        let mut held = SideOutputs::read(std::slice::from_ref(&map)).unwrap();
        let original = held.proof();
        std::fs::remove_file(&map).unwrap();
        assert!(!held.refresh(&map));
        assert_eq!(held.proof(), original);
    }

    #[test]
    fn allowing_map_replay_keeps_every_other_side_output_proven() {
        let directory = tempfile::tempdir().unwrap();
        let map = directory.path().join("map");
        let pdb = directory.path().join("pdb");
        std::fs::write(&map, b"original map").unwrap();
        std::fs::write(&pdb, b"original pdb").unwrap();
        let paths = vec![map.clone(), pdb.clone()];
        let original = SideOutputs::read(&paths).unwrap().proof();
        std::fs::remove_file(&map).unwrap();
        let now = SideOutputs::read(&paths).unwrap();
        assert!(now.matches_except(&original, &[&map]));
        assert!(!now.matches_except(&original, &[]));
        assert!(!now.matches_except(&original, &[&pdb]));
        assert!(!now.matches_except(&original[..original.len() - 1], &[&map]));
        let mut trailing = original.clone();
        trailing.push(0);
        assert!(!now.matches_except(&trailing, &[&map]));
        std::fs::write(&pdb, b"unrelated external edit").unwrap();
        assert!(!SideOutputs::read(&paths).unwrap().matches_except(&original, &[&map]));
    }

    #[test]
    fn refreshing_a_written_pdb_does_not_certify_a_concurrently_modified_map() {
        for initially_present in [false, true] {
            let directory = tempfile::tempdir().unwrap();
            let map = directory.path().join("map");
            let pdb = directory.path().join("pdb");
            if initially_present {
                std::fs::write(&map, b"original map").unwrap();
            }
            std::fs::write(&pdb, b"old pdb").unwrap();
            let paths = vec![map.clone(), pdb.clone()];
            let mut held = SideOutputs::read(&paths).unwrap();
            std::fs::write(&pdb, b"intentionally updated pdb").unwrap();
            assert!(held.refresh(&pdb));
            assert_eq!(Some(held.proof()), output_proof(&paths));
            std::fs::write(&map, b"written by someone else").unwrap();
            std::fs::write(&pdb, b"another intentional pdb update").unwrap();
            assert!(held.refresh(&pdb));
            assert_ne!(Some(held.proof()), output_proof(&paths));
        }
    }
}
