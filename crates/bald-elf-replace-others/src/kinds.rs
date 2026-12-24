//! What each input of [`super::Others::all`] is, kept beside the relink
//! cache for the next patch.
//!
//! Telling a relocatable object from an archive, a library or a script
//! takes its header: Firedancer's tests have 371 `--start-lib` objects no
//! link loaded, and opening each again took 0.4-0.5 ms of every re-placing
//! patch. The relink proof has shown each of them as the manifest notes it
//! (its size and modification time), so what it was it still is: the kinds
//! are kept for the manifest's notes of them, and read again only when one
//! of them changed or the notes did.
use bald_input_cache_notes::CacheNoteView;
use std::hash::Hasher as _;
use std::path::Path;

const MAGIC: &[u8; 8] = b"BALDOTHK";

/// What an input is to [`super::Others::all`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    /// A relocatable object, mapped only when asked for.
    Loose,
    /// One to map: an archive, a shared library, a script.
    Mapped,
    /// Nothing to read: a thin archive, or a unit a patch added.
    Skipped,
}

/// A hash of the notes of `notes`, in order, and of `outright`'s names.
pub(crate) fn key<'a>(
    notes: impl Iterator<Item = &'a CacheNoteView<'a>>,
    outright: impl Iterator<Item = &'a str>,
) -> u64 {
    let mut hasher = rustc_hash::FxHasher::default();
    for note in notes {
        hasher.write(note.path.as_bytes());
        hasher.write_u8(0);
        hasher.write_u64(note.size);
        hasher.write_u64(note.mtime_ns);
        hasher.write_u64(note.content_hash);
    }
    // In no particular order.
    let names = outright.fold(0u64, |sum, name| {
        let mut one = rustc_hash::FxHasher::default();
        one.write(name.as_bytes());
        sum.wrapping_add(one.finish())
    });
    hasher.write_u64(names);
    hasher.finish()
}

fn path(cache: &Path) -> std::path::PathBuf {
    let mut path = cache.as_os_str().to_owned();
    path.push(".elf-others");
    path.into()
}

/// The kinds recorded for `count` inputs under `key`.
pub(crate) fn read(cache: &Path, key: u64, count: usize) -> Option<Vec<Kind>> {
    let bytes = bald_input_cache_io::read_regular(&path(cache)).ok()?;
    let (head, rest) = bytes.split_at_checked(24)?;
    let word = |at: usize| u64::from_le_bytes(head[at..at + 8].try_into().unwrap_or_default());
    if head[..8] != *MAGIC || word(8) != key || word(16) != count as u64 {
        return None;
    }
    let mut kinds = vec![Kind::Loose; count];
    for entry in rest.chunks(5) {
        let entry: &[u8; 5] = entry.try_into().ok()?;
        let at = usize::try_from(u32::from_le_bytes(entry[..4].try_into().ok()?)).ok()?;
        *kinds.get_mut(at)? = match entry[4] {
            1 => Kind::Mapped,
            2 => Kind::Skipped,
            _ => return None,
        };
    }
    Some(kinds)
}

/// Record `kinds` under `key`.
pub(crate) fn write(cache: &Path, key: u64, kinds: &[Kind]) {
    let mut bytes = MAGIC.to_vec();
    bytes.extend(key.to_le_bytes());
    bytes.extend((kinds.len() as u64).to_le_bytes());
    for (at, kind) in kinds.iter().enumerate() {
        let tag = match kind {
            Kind::Loose => continue,
            Kind::Mapped => 1u8,
            Kind::Skipped => 2,
        };
        let Ok(at) = u32::try_from(at) else { return };
        bytes.extend(at.to_le_bytes());
        bytes.push(tag);
    }
    let path = path(cache);
    let mut temporary = path.as_os_str().to_owned();
    temporary.push(".tmp");
    if std::fs::write(&temporary, bytes).is_err() || std::fs::rename(&temporary, &path).is_err() {
        let _ = std::fs::remove_file(&path);
    }
}

#[cfg(test)]
mod tests {
    use super::{Kind, read, write};

    #[test]
    fn kinds_are_read_for_the_key_and_count_they_were_kept_for() {
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        let kinds = [Kind::Loose, Kind::Mapped, Kind::Loose, Kind::Skipped];
        assert_eq!(read(&cache, 7, 4), None);
        write(&cache, 7, &kinds);
        assert_eq!(read(&cache, 7, 4).as_deref(), Some(&kinds[..]));
        assert_eq!(read(&cache, 8, 4), None);
        assert_eq!(read(&cache, 7, 5), None);
    }
}
