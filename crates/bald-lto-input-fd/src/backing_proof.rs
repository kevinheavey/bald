use std::cell::Cell;
use std::rc::Rc;

// A path can be rewritten, while a descriptor is inspected before
// the next write. All reads and staging succeed for these two-byte files.
type Path = Rc<Cell<File>>;
type PathBuf = Path;

#[derive(Clone, Copy)]
struct File {
    bytes: [u8; 2],
    change_time: u64,
}
struct Metadata;
impl Metadata {
    fn is_file(&self) -> bool {
        true
    }
    fn len(&self) -> u64 {
        2
    }
}
impl File {
    fn open(path: &Path) -> Result<Self, ()> {
        Ok(path.get())
    }
    fn metadata(&self) -> Result<Metadata, ()> {
        Ok(Metadata)
    }
}

struct OwnedFd {
    bytes: [u8; 2],
    staged: bool,
}
impl From<File> for OwnedFd {
    fn from(file: File) -> Self {
        Self { bytes: file.bytes, staged: false }
    }
}
fn stage(bytes: &[u8]) -> anyhow::Result<OwnedFd> {
    Ok(OwnedFd { bytes: bytes.try_into().unwrap(), staged: true })
}

mod module {
    use super::{File, Metadata, OwnedFd, Path, PathBuf};
    use bald_input_name::MetadataIdentity;

    fn generation(file: &File) -> Option<(MetadataIdentity, u64)> {
        Some((MetadataIdentity { size: 2, mtime_ns: 0, inode: 1, device: 1 }, file.change_time))
    }
    fn matches_bytes(file: &File, bytes: &[u8]) -> bool {
        bytes == file.bytes
    }

    include!("backing.rs");
}

#[kani::proof]
#[kani::unwind(4)]
fn claimed_and_reopened_descriptors_preserve_prepared_bytes() {
    let original: [u8; 2] = kani::any();
    let repaired: [u8; 2] = kani::any();
    let initial: [u8; 2] = kani::any();
    let later: [u8; 2] = kani::any();
    let repair: bool = kani::any();
    let rewrite: bool = kani::any();
    let path = Rc::new(Cell::new(File { bytes: initial, change_time: 0 }));
    let memory = module::Module::memory(&original);
    let mapped: bool = kani::any();
    let mapping = if initial == original { &original } else { &initial };
    let module = module::Module::direct(&path, memory.bytes(), |_| mapped.then_some(mapping));
    let prepared = if repair { &repaired } else { &original };
    let retain: bool = kani::any();
    let (claimed, source) = module.descriptor(prepared, retain).ok().unwrap();
    let reusable = original == initial && !repair;
    assert!(claimed.bytes == *prepared);
    assert!(claimed.staged != reusable);
    if rewrite {
        path.set(File { bytes: later, change_time: 1 });
    }
    let reopened = source.reopen(prepared).ok().unwrap();
    assert!(reopened.bytes == *prepared);
    assert!(reopened.staged == (!reusable || !retain || rewrite));

    // The retained source belongs to the original slice. Another module
    // can supply equally long data even when the file generation is stable.
    let other: [u8; 2] = kani::any();
    let different = source.reopen(&other).ok().unwrap();
    assert!(different.bytes == other && different.staged);
    kani::cover!(retain && reusable && !rewrite && other != original, "other slice cannot reuse the backing");
    kani::cover!(mapped && !repair && original != initial, "unrelated mapping still needs a byte comparison");
    kani::cover!(!reusable && initial != original && !repair, "unrelated same-sized file");
    kani::cover!(repair && original != repaired && original == initial, "metadata repair after opening");
    kani::cover!(retain && reusable && rewrite && later != original, "equal-length rewrite after claim");
    kani::cover!(retain && reusable && !rewrite, "unchanged file reused twice");
}
