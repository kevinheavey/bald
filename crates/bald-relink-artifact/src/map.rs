//! The link map of an ELF, Mach-O or WebAssembly link that reuses the last
//! one's output. (PE links prove all their side outputs together.)
//!
//! A record beside the cache ties the map to the recording (its generation,
//! new for each full link) and to the output's bytes. It holds a copy of the
//! map, so that a map a build deleted or edited comes back. A map too large
//! to copy is only named by its file's identity: it is reused where it is,
//! if nothing has written to it since, and otherwise the link is a full one.

use crate::{output_digest, record_path};
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_failure::Failure;
use bald_input_cache_format::Generation;
use bald_input_cache_state::CacheRead;
use bald_input_load::InputContext;
use bald_output_io::OutputTransaction;
use bald_par::Par;

use std::path::Path;

const MAGIC: &[u8; 8] = b"BRLMAPID";
/// Magic, checksum, generation, output digest and the map's identity.
const HEADER: usize = 8 + 8 + 16 + 20 + 40;
/// A larger map is not copied.
const COPY_LIMIT: u64 = 64 << 20;
/// Output and map bytes up to which a link writes the record before it
/// releases the build: about a millisecond's work, where a relink right after
/// it may not wait for what is left to do (`bald-teardown-marker`).
const AT_ONCE: u64 = 4 << 20;

type Digest = [u8; 20];
/// A file's size, modification time, inode, device and change time.
pub type Identity = [u64; 5];

/// The map of the last link, as its record has it.
pub enum Map {
    Copy(Vec<u8>),
    /// The file is as that link left it.
    InPlace {
        digest: Digest,
    },
}

/// Follows no link: one put in the map's place names another file. An edit
/// of the same size within a clock tick of the link shows in none of these,
/// but only maps that take longer than that to write are told by them alone.
pub fn identity(map: &Path) -> Option<Identity> {
    if !std::fs::symlink_metadata(map).ok()?.is_file() {
        return None;
    }
    let stat = bald_output_stat::stat_output(map)?;
    let file = stat.identity;
    Some([file.size, file.mtime_ns, file.inode, file.device, stat.change_ns])
}

/// The map of the link the cache describes, for an output the cache's own
/// proof found unchanged.
pub fn load(par: &Par, cache: CacheRead<'_>, map: &Path) -> Option<Map> {
    let generation = Generation(cache.loaded()?.generation);
    let path = record_path(cache.cache_path()?);
    if std::fs::metadata(&path).ok()?.len() > HEADER as u64 + COPY_LIMIT {
        return None;
    }
    let mut bytes = bald_input_cache_io::read_regular(&path).ok()?;
    if bytes.len() < HEADER
        || !bytes.starts_with(MAGIC)
        || Le::read::<u64>(&bytes, 8)? != bald_input_fingerprint::probe_hash(&bytes[16..])
        || generation == Generation::default()
        || bytes[16..32] != generation.0
    {
        return None;
    }
    let digest: Digest = bytes[32..52].try_into().ok()?;
    let mut recorded = Identity::default();
    for (index, word) in recorded.iter_mut().enumerate() {
        *word = Le::read::<u64>(&bytes, 52 + 8 * index)?;
    }
    let copied = (bytes.len() - HEADER) as u64 == recorded[0];
    if !copied && (bytes.len() > HEADER || identity(map) != Some(recorded)) {
        return None;
    }
    // Last, as it reads the whole output.
    if output_digest(par, cache.output_path()?)? != digest {
        return None;
    }
    if !copied {
        return Some(Map::InPlace { digest });
    }
    bytes.drain(..HEADER);
    Some(Map::Copy(bytes))
}

impl Map {
    /// The map's bytes, read from `map` if it was left there.
    pub fn into_bytes(self, map: &Path) -> Option<Vec<u8>> {
        match self {
            Map::Copy(bytes) => Some(bytes),
            Map::InPlace { .. } => {
                let before = identity(map)?;
                let bytes = bald_input_cache_io::read_regular(map).ok()?;
                (identity(map)? == before).then_some(bytes)
            }
        }
    }
}

/// Before the output is patched: the record describes what it was.
pub fn before_patch(cache: CacheRead<'_>) {
    if let Some(cache) = cache.cache_path() {
        let _ = std::fs::remove_file(record_path(cache));
    }
}

/// Publish the map of a link that reused the output `unchanged`, or patched
/// it after [`before_patch`]. `retained` is the map as it is to be.
pub fn replay(
    par: &Par,
    context: &InputContext<'_>,
    (output, map): (&Path, &Path),
    retained: Map,
    unchanged: bool,
    transaction: &OutputTransaction,
) -> Result<()> {
    let cache = context.cache_read();
    let Some(generation) = cache.loaded().map(|loaded| Generation(loaded.generation)) else {
        anyhow::bail!("the recorded map became unavailable");
    };
    match retained {
        Map::Copy(bytes) => {
            bald_output_io::write_artifact(par, map, &bytes, transaction)?;
            // The record of an unchanged link still holds.
            if !unchanged {
                keep(context, (output, map), generation, transaction);
            }
        }
        Map::InPlace { digest } => {
            transaction.check_artifact(par, map)?;
            // A build system compares its outputs' times with its inputs'.
            let touched = bald_input_cache_io::touch_modified(map).is_ok();
            if !unchanged {
                keep(context, (output, map), generation, transaction);
            } else if let Some(cache) = cache.cache_path().filter(|_| touched) {
                save(cache, generation, digest, map, COPY_LIMIT);
            }
        }
    }
    Ok(())
}

/// After a full link: record its map for the next one.
pub fn after_link(context: &InputContext<'_>, output: &Path, map: &Path, transaction: &OutputTransaction) {
    // A cache no later link may reuse has no use for the map.
    if bald_input_cache_state::null_allowed(context.cache_read()) {
        let generation = context.cache_recorder().next_generation();
        keep(context, (output, map), generation, transaction);
    }
}

/// Record a map now, for a caller that has published it and the output of
/// the recording `generation`, before it writes the cache.
pub fn record(par: &Par, cache: CacheRead<'_>, generation: Generation, output: &Path, map: &Path) {
    if bald_input_cache_state::null_allowed(cache)
        && let Some(path) = cache.cache_path()
        && let Some(digest) = output_digest(par, output)
    {
        save(path, generation, digest, map, COPY_LIMIT);
    }
}

/// [`record`] a small map before the build is released, as `keep` does: the
/// build may delete or edit it at once. Whether it was small.
pub fn record_at_once(par: &Par, cache: CacheRead<'_>, generation: Generation, output: &Path, map: &Path) -> bool {
    let size = |path: &Path| std::fs::metadata(path).map_or(u64::MAX, |metadata| metadata.len());
    let small = size(output).saturating_add(size(map)) <= AT_ONCE;
    if small {
        record(par, cache, generation, output, map);
    }
    small
}

/// [`record`] once the build is released. A map that is not the file it was
/// before the release, whose [`identity`] is `written`, is another tool's.
pub fn record_released(
    par: &Par,
    cache: CacheRead<'_>,
    generation: Generation,
    (output, map): (&Path, &Path),
    written: Option<Identity>,
) {
    record(par, cache, generation, output, map);
    if (written.is_none() || identity(map) != written)
        && let Some(cache) = cache.cache_path()
    {
        let _ = std::fs::remove_file(record_path(cache));
    }
}

/// Record the map once it and the output are published, or, if that takes
/// long, once the build is released. A map changed since the link wrote it
/// is not this link's, and is not recorded.
fn keep(
    context: &InputContext<'_>,
    (output, map): (&Path, &Path),
    generation: Generation,
    transaction: &OutputTransaction,
) {
    let Some(cache) = context.cache_read().cache_path().map(Path::to_path_buf) else { return };
    let size = |path: &Path| std::fs::metadata(transaction.resolve(path)).map_or(0, |metadata| metadata.len());
    // Publication renames the file, which moves its change time.
    let written =
        |path: &Path| identity(path).map(|[size, modified, inode, device, _]| [size, modified, inode, device]);
    let Some(before) = written(&transaction.resolve(map)) else { return };
    let at_once = size(output) + size(map) <= AT_ONCE;
    let (output, map) = (output.to_owned(), map.to_owned());
    let retract = record_path(&cache);
    let record = move |par: &Par| {
        if written(&map) == Some(before)
            && let Some(digest) = output_digest(par, &output)
        {
            save(&cache, generation, digest, &map, COPY_LIMIT);
        }
    };
    if at_once {
        transaction.after_publish(record, move || {
            let _ = std::fs::remove_file(retract);
        });
    } else {
        // Before the cache is written, so that a link which finds the cache
        // finds the map.
        context.defer_before_cache(move |par, _| record(par));
    }
}

/// Write the record of `map` as it is now, with a copy of up to `limit`
/// bytes. If that fails there is none.
fn save(cache: &Path, generation: Generation, digest: Digest, map: &Path, limit: u64) {
    let path = record_path(cache);
    let write = || -> Result<(), Failure> {
        let before = identity(map).ok_or(Failure::Malformed)?;
        let mut bytes = vec![0; 16];
        bytes[..8].copy_from_slice(MAGIC);
        bytes.extend_from_slice(&generation.0);
        bytes.extend_from_slice(&digest);
        bytes.extend(before.iter().flat_map(|word| word.to_le_bytes()));
        if before[0] <= limit {
            bytes.extend(bald_input_cache_io::read_regular(map).map_err(|_| Failure::Malformed)?);
            if (bytes.len() - HEADER) as u64 != before[0] || identity(map).ok_or(Failure::Malformed)? != before {
                return Err(Failure::Malformed);
            }
        }
        let checksum = bald_input_fingerprint::probe_hash(&bytes[16..]);
        bytes[8..16].copy_from_slice(&checksum.to_le_bytes());
        bald_atomic_write::replace(&path, &bytes).map_err(|_| Failure::Io)
    };
    if write().is_err() {
        let _ = std::fs::remove_file(&path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_env::CacheMode;
    use bald_input_cache_state::{CacheHandles, finish_recording, mark_cache_stale, note_input, open_for_output};
    use bald_input_name::NoteTime;
    use bald_input_storage::LinkStorage;
    use bald_test_support_par::par;

    const MAP: &[u8] = b"input.o:(.text)\n";

    fn with_cache<T>(root: &Path, run: impl FnOnce(CacheHandles<'_>) -> T) -> T {
        let storage = LinkStorage::new();
        let mode = CacheMode::Path(root.join("cache"));
        let session = open_for_output(&storage, &mode, &root.join("out"), 7, 8, 0, false);
        run(CacheHandles::new(session.as_ref()))
    }

    /// What a full link of `out` leaves: a cache, the map and its record.
    fn link(root: &Path, limit: u64) {
        std::fs::write(root.join("map"), MAP).unwrap();
        with_cache(root, |handles| {
            mark_cache_stale(handles.recorder());
            note_input::<false>(handles.recorder(), "input.o", b"data", NoteTime { mtime_ns: 10, stamp: 1 });
            let generation = handles.recorder().next_generation();
            par(|par| {
                let digest = output_digest(par, &root.join("out")).unwrap();
                save(&root.join("cache"), generation, digest, &root.join("map"), limit);
                let recording = finish_recording(handles.commit(), Vec::new()).unwrap();
                bald_input_cache_store::persist_best_effort(par, recording, true);
            });
        });
    }

    /// The map found: a copy's bytes, or none for one reused in place.
    fn found(root: &Path) -> Option<Option<Vec<u8>>> {
        let map = with_cache(root, |handles| par(|par| load(par, handles.recorder().read(), &root.join("map"))))?;
        Some(match map {
            Map::Copy(bytes) => Some(bytes),
            Map::InPlace { .. } => None,
        })
    }

    #[test]
    fn a_copied_map_outlives_its_file_but_not_its_link() {
        let root = tempfile::tempdir().unwrap();
        let root = root.path();
        std::fs::write(root.join("out"), b"image").unwrap();
        link(root, 1000);
        std::fs::remove_file(root.join("map")).unwrap();
        assert_eq!(found(root), Some(Some(MAP.to_vec())));
        // The output's bytes are part of what the record proves.
        std::fs::write(root.join("out"), b"another").unwrap();
        assert_eq!(found(root), None);
        std::fs::write(root.join("out"), b"image").unwrap();
        assert!(found(root).is_some());
        // So is the recording, where another link made the same bytes.
        let record = std::fs::read(record_path(&root.join("cache"))).unwrap();
        link(root, 1000);
        assert!(found(root).is_some());
        std::fs::write(record_path(&root.join("cache")), &record).unwrap();
        assert_eq!(found(root), None);
        for at in [0, 20, 40, 60, record.len() - 1] {
            link(root, 1000);
            let mut damaged = std::fs::read(record_path(&root.join("cache"))).unwrap();
            damaged[at] ^= 1;
            std::fs::write(record_path(&root.join("cache")), damaged).unwrap();
            assert_eq!(found(root), None, "byte {at}");
        }
    }

    #[test]
    fn a_large_map_is_reused_only_where_nothing_touched_it() {
        let root = tempfile::tempdir().unwrap();
        let root = root.path();
        let map = root.join("map");
        std::fs::write(root.join("out"), b"image").unwrap();
        let spoiled = |spoil: &dyn Fn()| {
            link(root, 4);
            assert_eq!(found(root), Some(None));
            assert_eq!(std::fs::metadata(record_path(&root.join("cache"))).unwrap().len(), HEADER as u64);
            // A kernel dates files by its clock tick.
            std::thread::sleep(std::time::Duration::from_millis(20));
            spoil();
            assert_eq!(found(root), None);
        };
        spoiled(&|| std::fs::remove_file(&map).unwrap());
        spoiled(&|| std::fs::write(&map, b"input.o:(.data)\n").unwrap());
        // Another file with the same bytes, name and time.
        spoiled(&|| {
            let modified = std::fs::metadata(&map).unwrap().modified().unwrap();
            std::fs::write(root.join("copy"), MAP).unwrap();
            let copy = std::fs::File::options().write(true).open(root.join("copy")).unwrap();
            copy.set_modified(modified).unwrap();
            std::fs::rename(root.join("copy"), &map).unwrap();
        });
        #[cfg(unix)]
        spoiled(&|| {
            std::fs::rename(&map, root.join("moved")).unwrap();
            std::os::unix::fs::symlink("moved", &map).unwrap();
        });
    }

    /// The build may change the map between its release and the record: that
    /// is not the map the link wrote.
    #[test]
    fn a_map_changed_since_the_release_is_not_recorded() {
        let root = tempfile::tempdir().unwrap();
        let root = root.path();
        let (out, map) = (root.join("out"), root.join("map"));
        std::fs::write(&out, b"image").unwrap();
        for change in [None, Some("another tool's map\n")] {
            link(root, 1000);
            let written = identity(&map);
            if let Some(change) = change {
                std::fs::write(&map, change).unwrap();
            }
            with_cache(root, |handles| {
                let cache = handles.recorder().read();
                let generation = Generation(cache.loaded().unwrap().generation);
                par(|par| record_released(par, cache, generation, (&out, &map), written));
            });
            assert_eq!(found(root).is_some(), change.is_none());
        }
    }

    /// A small record is written at publication, before the link has
    /// succeeded. A rollback after that restores the last image and map, so
    /// the record must go too: the restored image can have the same bytes.
    #[test]
    fn a_rolled_back_link_leaves_no_record() {
        let root = tempfile::tempdir().unwrap();
        let root = root.path();
        let (out, map) = (root.join("out"), root.join("map"));
        std::fs::write(&out, b"image").unwrap();
        link(root, 1000);
        let storage = LinkStorage::new();
        let mode = CacheMode::Path(root.join("cache"));
        let session = open_for_output(&storage, &mode, &out, 7, 8, 0, false);
        let handles = CacheHandles::new(session.as_ref());
        let context = InputContext::new(&storage, handles.recorder(), false, false, None);
        let transaction = OutputTransaction::default();
        par(|par| {
            bald_output_io::write_artifact(par, &out, b"image", &transaction).unwrap();
            bald_output_io::write_artifact(par, &map, b"abandoned", &transaction).unwrap();
            after_link(&context, &out, &map, &transaction);
            transaction.publish(par).unwrap();
        });
        let record = record_path(&root.join("cache"));
        assert!(std::fs::read(&record).unwrap().ends_with(b"abandoned"), "recorded at publication");
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(&map).unwrap(), MAP);
        assert!(!record.exists());
        assert_eq!(found(root), None);
    }
}
