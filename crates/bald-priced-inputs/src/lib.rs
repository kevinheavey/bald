//! The total size of a link's command-line inputs, kept beside its relink
//! cache for the next link of the same inputs.
//!
//! A link of many inputs sizes its worker pool, its placement and its memory
//! advice by that total before anything else, and pricing it stats every
//! input: 2.4 ms of an 11 ms relink of Firedancer's 680 objects, before the
//! relink cache could answer. A relink of the same inputs changes a few of
//! them, by little; the total the full link that wrote the cache priced is
//! as good an answer for these performance policies. Each full link writes
//! its cache anew, so a total is taken for that cache file only (its inode
//! and creation time), and the first link after it prices again.
use bald_args_common::{Input, InputKind};
use std::hash::Hasher as _;
use std::path::Path;

const MAGIC: &[u8; 8] = b"BALDPRIC";
const LEN: usize = 8 + 4 * 8 + 16;

/// The total `price` gives for `inputs`, from the record beside the relink
/// cache `cache` when it was taken for these inputs and this cache file;
/// else priced, and recorded for the next link.
pub fn total(cache: Option<&Path>, inputs: &[Input<'_>], price: impl FnOnce() -> u64) -> u64 {
    let Some((cache, identity)) = cache.and_then(|cache| Some((cache, identity(cache)?))) else {
        return price();
    };
    let key = key(inputs);
    let path = bald_input_cache_io::side_file(cache, ".input-bytes");
    if let Some(total) = recorded(&path, identity, key) {
        return total;
    }
    let total = price();
    bald_input_cache_io::write_side_record(&path, record(identity, key, total).to_vec());
    total
}

/// The cache file's device, inode and creation time: a full link writes a
/// new file, which a later one may not reuse all of. On Windows the inode is
/// the handle's file index; creation time alone would not do there, as NTFS
/// tunnelling gives a file created at a just-freed name the old one's.
fn identity(cache: &Path) -> Option<[u64; 2]> {
    let (metadata, identity) = bald_input_cache_io::stat_path(cache)?;
    let born = metadata.created().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?.as_nanos();
    let device = identity.device ^ identity.inode.rotate_left(32);
    Some([device, u64::try_from(born).ok()?.wrapping_add(identity.inode)])
}

/// What pricing reads of the inputs: each one's kind and path or name.
fn key(inputs: &[Input<'_>]) -> u64 {
    let mut hasher = rustc_hash::FxHasher::default();
    hasher.write_usize(inputs.len());
    for input in inputs {
        let (kind, bytes): (u8, &[u8]) = match &input.kind {
            InputKind::File(path) => (0, path.as_bytes()),
            InputKind::NativeFile(path) => (1, path.as_os_str().as_encoded_bytes()),
            InputKind::ScriptFile(file) => (2, file.path.as_os_str().as_encoded_bytes()),
            InputKind::Lib(name) => (3, name.as_bytes()),
            InputKind::Framework(name) => (4, name.as_bytes()),
        };
        hasher.write_u8(kind);
        hasher.write_usize(bytes.len());
        hasher.write(bytes);
    }
    hasher.finish()
}

fn record(identity: [u64; 2], key: u64, total: u64) -> [u8; LEN] {
    let mut bytes = [0; LEN];
    bytes[..8].copy_from_slice(MAGIC);
    let words = [identity[0], identity[1], key, total];
    for (at, word) in words.iter().enumerate() {
        bytes[8 + 8 * at..16 + 8 * at].copy_from_slice(&word.to_le_bytes());
    }
    // A check of the rest: a torn or foreign record is no total.
    let check = words.iter().fold(0x9e37_79b9_7f4a_7c15u64, |hash, word| (hash ^ word).wrapping_mul(0x0100_0000_01b3));
    bytes[40..48].copy_from_slice(&check.to_le_bytes());
    bytes[48..].copy_from_slice(&(!check).to_le_bytes());
    bytes
}

fn recorded(path: &Path, identity: [u64; 2], key: u64) -> Option<u64> {
    let bytes = std::fs::read(path).ok()?;
    let total = u64::from_le_bytes(bytes.get(32..40)?.try_into().ok()?);
    (bytes == record(identity, key, total)).then_some(total)
}

#[cfg(test)]
mod tests {
    use super::total;
    use bald_args_common::{Input, InputKind};

    fn input(path: &str) -> Input<'static> {
        Input {
            kind: InputKind::File(path.to_owned().into()),
            direct: true,
            script_applied: false,
            as_needed: false,
            copy_needed: false,
            whole_archive: false,
            weak: false,
            lazy: false,
            binary: false,
            link_static: false,
            group: 0,
        }
    }

    #[test]
    fn a_total_is_kept_for_the_same_inputs_and_cache_file() {
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        let inputs = [input("a.o"), input("b.o")];
        // No cache yet: priced each time, and kept nowhere.
        assert_eq!(total(Some(&cache), &inputs, || 7), 7);
        assert_eq!(total(Some(&cache), &inputs, || 8), 8);
        std::fs::write(&cache, b"one").unwrap();
        // A file system that keeps no creation time keeps no totals.
        if std::fs::metadata(&cache).unwrap().created().is_err() {
            return;
        }
        assert_eq!(total(Some(&cache), &inputs, || 9), 9);
        assert_eq!(total(Some(&cache), &inputs, || unreachable!()), 9);
        // Other inputs, or another cache file, are priced again.
        assert_eq!(total(Some(&cache), &[input("a.o")], || 3), 3);
        assert_eq!(total(Some(&cache), &inputs, || 10), 10);
        let other = directory.path().join("other");
        std::fs::write(&other, b"two").unwrap();
        std::fs::rename(&other, &cache).unwrap();
        assert_eq!(total(Some(&cache), &inputs, || 11), 11);
        assert_eq!(total(None, &inputs, || 12), 12);
    }
}
