//! The patch snapshot, read and decoded on another thread while the link
//! proves its inputs.
//!
//! Every Mach-O patch decodes the snapshot first, the plain proof's and the
//! general placer's alike: rust-analyzer's is 15 MB, which took 6-8 ms on
//! one thread, after the input proof that leaves most cores idle (x3-6 of
//! twelve). Begun once the output is proven, the decode runs under the
//! proof's hashing.
use bald_macho_patch_snapshot::Snapshot;
use std::path::{Path, PathBuf};

type Pending = (PathBuf, std::thread::JoinHandle<Option<Snapshot>>);

static AHEAD: bald_par::Mutex<Option<Pending>> = bald_par::Mutex::new(None);

fn read_now(path: &Path) -> Option<Snapshot> {
    use std::io::Read as _;
    let mut file = bald_input_cache_io::open_regular::<false>(path).ok()?;
    // SAFETY: Snapshot::save publishes by atomic rename. On Unix a
    // replacement leaves the mapped inode intact for every atom run
    // that outlives the read, including while saving the new snapshot.
    #[cfg(unix)]
    if file.metadata().ok()?.len() >= 256 << 10
        && let Ok(bytes) = unsafe { memmap2::Mmap::map(&file) }
    {
        return Snapshot::mapped(bytes);
    }
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes).ok()?;
    Snapshot::decode(&bytes)
}

/// Begin reading and decoding the snapshot at `path` on another thread.
/// Only this link writes it, after its patch: what [`read`] takes is the
/// file as it was here.
pub fn decode_ahead(path: PathBuf) {
    let owned = path.clone();
    let Ok(handle) = std::thread::Builder::new().name("bald-snapshot-ahead".into()).spawn(move || read_now(&owned))
    else {
        return;
    };
    AHEAD.with(move |ahead| *ahead = Some((path, handle)));
}

/// The snapshot at `path`: the one decoded ahead, if that was of `path`,
/// else read now. `None` for a snapshot missing, damaged or of another
/// version.
pub fn read(path: &Path) -> Option<Snapshot> {
    let pending = AHEAD.with(|ahead| ahead.take_if(|(ahead, _)| ahead == path));
    match pending {
        Some((_, handle)) => handle.join().ok().flatten().or_else(|| read_now(path)),
        None => read_now(path),
    }
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    #[test]
    fn a_mapped_snapshot_keeps_its_atom_runs_across_replacement() {
        use bald_macho_incr_slots_state::atom_slots::{AtomRecord, Atoms};
        use bald_macho_patch_snapshot::{FileRecord, MemberKind, MemberRecord, ObjectRecord, SectionRecord, Snapshot};
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.macho-patch");
        let mut atoms = Atoms::default();
        for i in 0..15_000 {
            atoms.push(AtomRecord { start: 5 * i, size: 5, output: 100 + 5 * i });
        }
        let section = SectionRecord { content: 0, windows: 0, patchable: true, atoms };
        let member = MemberRecord {
            name: String::new(),
            content: 1,
            loading: bald_macho_patch_snapshot::loading::Loading::UNKNOWN,
            providers: Default::default(),
            kind: MemberKind::Linked(ObjectRecord { structure: None, sections: vec![section] }),
        };
        let file = FileRecord { path: "a.o".into(), archive: false, members: vec![member] };
        let snapshot = Snapshot { files: vec![file], ..Default::default() };
        snapshot.save(&path).unwrap();
        let earlier = super::read_now(&path).unwrap();
        Snapshot::default().save(&path).unwrap();
        assert!(super::read_now(&path).unwrap().files.is_empty());
        assert!(earlier.encode() == snapshot.encode());
    }

    #[test]
    fn a_snapshot_decoded_ahead_is_taken_once_and_only_for_its_path() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.macho-patch");
        let other = dir.path().join("other.macho-patch");
        let snapshot = bald_macho_patch_snapshot::Snapshot { uuid: [3; 16], ..Default::default() };
        snapshot.save(&path).unwrap();
        super::decode_ahead(path.clone());
        // Another path reads its own (none), and leaves the decode pending.
        assert!(super::read(&other).is_none());
        assert_eq!(super::read(&path).unwrap().uuid, [3; 16]);
        // Taken: the next read reads the file as it is now.
        std::fs::remove_file(&path).unwrap();
        assert!(super::read(&path).is_none());
    }
}
