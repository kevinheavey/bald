//! The hash of each entry of a ThinLTO cache Bald chose, where LLVM's own code
//! reads and writes the cache and takes an entry as it finds it. After the
//! compilers ran, their objects tell whether a damaged entry was among them.
use bald_input_cache_check::{blob_check, blob_identity};
use rustc_hash::FxHashSet;
use std::collections::BTreeMap;
use std::num::NonZeroU128;
use std::path::{Path, PathBuf};

const FILE: &str = "bald-checks";
const MAGIC: &[u8; 8] = b"BLDTHCK1";

/// The size of a file or object, and its hash.
pub type Digest = (u64, NonZeroU128);

pub fn digest(bytes: &[u8]) -> Digest {
    (bytes.len() as u64, blob_identity(bytes).0)
}

fn entry_digest(path: &Path) -> Option<Digest> {
    Some(digest(&std::fs::read(path).ok()?))
}

/// The entries in `directory`, with their sizes.
fn entries(directory: &Path) -> impl Iterator<Item = (String, u64)> {
    std::fs::read_dir(directory).into_iter().flatten().filter_map(|entry| {
        let entry = entry.ok()?;
        let name = entry.file_name().into_string().ok().filter(|name| name.starts_with("llvmcache-"))?;
        Some((name, entry.metadata().ok()?.len()))
    })
}

pub struct Checks {
    directory: PathBuf,
    known: BTreeMap<String, Digest>,
}

impl Checks {
    /// Before the compilers run: read the record, and remove each entry that
    /// has none or another size than its record says.
    pub fn open(directory: &Path) -> Self {
        let recorded = std::fs::read(directory.join(FILE)).ok().and_then(|file| decode(&file)).unwrap_or_default();
        let known = entries(directory).filter_map(|(name, size)| {
            match recorded.get(&name) {
                Some(&known) if known.0 == size => return Some((name, known)),
                _ => drop(std::fs::remove_file(directory.join(name))),
            }
            None
        });
        Self { known: known.collect(), directory: directory.to_owned() }
    }

    /// After the compilers made `objects`: record the entries they added.
    /// False if an object may come from a damaged entry, which is gone then:
    /// the objects must not be used.
    pub fn settle(&mut self, objects: &[Digest]) -> bool {
        let present: BTreeMap<_, _> = entries(&self.directory).collect();
        let mut hashes: FxHashSet<_> = self.known.values().map(|known| known.1).collect();
        for name in present.keys() {
            if !self.known.contains_key(name)
                && let Some(new) = entry_digest(&self.directory.join(name))
            {
                hashes.insert(new.1);
                self.known.insert(name.clone(), new);
            }
        }
        // An object of no known hash is a module the cache does not hold, such
        // as the regular LTO one, or a damaged entry's. An entry pruned since
        // cannot tell.
        let unknown: FxHashSet<_> =
            objects.iter().filter(|object| !hashes.contains(&object.1)).map(|object| object.0).collect();
        let mut sound = true;
        self.known.retain(|name, known| {
            let path = self.directory.join(name);
            if unknown.contains(&known.0) && entry_digest(&path) != Some(*known) {
                let _ = std::fs::remove_file(path);
                sound = false;
                return false;
            }
            present.contains_key(name)
        });
        bald_input_cache_io::write_side_record(&self.directory.join(FILE), encode(&self.known));
        sound
    }
}

fn encode(known: &BTreeMap<String, Digest>) -> Vec<u8> {
    let mut file = MAGIC.to_vec();
    for (name, (size, hash)) in known {
        file.extend_from_slice(&(name.len() as u32).to_le_bytes());
        file.extend_from_slice(name.as_bytes());
        file.extend_from_slice(&size.to_le_bytes());
        file.extend_from_slice(&hash.get().to_le_bytes());
    }
    let check = blob_check(&file);
    file.extend_from_slice(&check.to_le_bytes());
    file
}

fn decode(file: &[u8]) -> Option<BTreeMap<String, Digest>> {
    let (file, check) = file.split_last_chunk::<4>()?;
    let mut rest = file.strip_prefix(MAGIC)?;
    if blob_check(file).to_le_bytes() != *check {
        return None;
    }
    let mut known = BTreeMap::new();
    while let Some((len, after)) = rest.split_first_chunk::<4>() {
        let (name, after) = after.split_at_checked(u32::from_le_bytes(*len) as usize)?;
        let (size, after) = after.split_first_chunk::<8>()?;
        let (hash, after) = after.split_first_chunk::<16>()?;
        let hash = NonZeroU128::new(u128::from_le_bytes(*hash))?;
        known.insert(std::str::from_utf8(name).ok()?.to_owned(), (u64::from_le_bytes(*size), hash));
        rest = after;
    }
    rest.is_empty().then_some(known)
}

#[cfg(test)]
mod tests {
    use super::{Checks, FILE, digest};

    #[test]
    fn an_object_of_a_damaged_entry_is_found_and_the_entry_removed() {
        let temp = tempfile::tempdir().unwrap();
        let path = |name: &str| temp.path().join(name);
        let (good, bad, regular) = (vec![1; 3000], vec![2; 3000], digest(b"never cached"));
        std::fs::write(path("llvmcache-old"), b"without a record").unwrap();
        let mut checks = Checks::open(temp.path());
        assert!(!path("llvmcache-old").exists());
        std::fs::write(path("llvmcache-a"), &good).unwrap();
        std::fs::write(path("llvmcache-b"), &bad).unwrap();
        assert!(checks.settle(&[digest(&good), digest(&bad), regular]));

        // Unchanged, both serve.
        assert!(Checks::open(temp.path()).settle(&[regular, digest(&good), digest(&bad)]));
        // The size alone tells of a cut entry before it is used.
        std::fs::write(path("llvmcache-a"), &good[..100]).unwrap();
        let mut checks = Checks::open(temp.path());
        assert!(!path("llvmcache-a").exists() && path("llvmcache-b").exists());
        std::fs::write(path("llvmcache-a"), &good).unwrap();
        assert!(checks.settle(&[digest(&good), digest(&bad)]));
        // Another content of the same size is found by its object.
        let mut zeros = bad.clone();
        zeros[1000..2000].fill(0);
        std::fs::write(path("llvmcache-b"), &zeros).unwrap();
        let mut checks = Checks::open(temp.path());
        assert!(checks.settle(&[digest(&good)]), "the entry served no object of this link");
        assert!(!checks.settle(&[digest(&good), digest(&zeros)]));
        assert!(path("llvmcache-a").exists() && !path("llvmcache-b").exists());
        assert!(Checks::open(temp.path()).settle(&[digest(&good), regular]));

        // A damaged record costs the entries, not more.
        let mut record = std::fs::read(path(FILE)).unwrap();
        record[20] ^= 1;
        std::fs::write(path(FILE), &record).unwrap();
        assert!(Checks::open(temp.path()).settle(&[digest(&good)]));
        assert!(!path("llvmcache-a").exists());
    }
}
