// Map payload, manifest and digest are independent symbolic inputs. The
// fixture supplies file contents, identity lookups, a deterministic seal and
// an observable write sink. Production decides admission and payload bounds.
use super::{ByteOrder, Le, OUTPUT_DIGEST_LEN};
use ::std::cell::RefCell;
include!("retained.rs");

#[derive(Default)]
pub(super) struct Path {
    bytes: RefCell<Vec<u8>>,
    digest: [u8; OUTPUT_DIGEST_LEN],
}
fn path(cache: &Path) -> &Path {
    cache
}
#[derive(Clone, Copy)]
pub(super) struct CacheRead<'a> {
    cache: &'a Path,
    output: &'a Path,
    manifest: u64,
}
impl<'a> CacheRead<'a> {
    fn loaded(self) -> Option<()> {
        Some(())
    }
    fn cache_path(self) -> Option<&'a Path> {
        Some(self.cache)
    }
    fn output_path(self) -> Option<&'a Path> {
        Some(self.output)
    }
}
fn input_manifest(cache: CacheRead<'_>) -> Option<u64> {
    Some(cache.manifest)
}
fn output_digest(_: &bald_par::Par, output: &Path) -> Option<[u8; OUTPUT_DIGEST_LEN]> {
    Some(output.digest)
}
fn after_publish(_: CacheRead<'_>, _: &Path, _: &Path, _: &bald_output_io::OutputTransaction) {}

mod bald_par {
    pub(crate) struct Par;
}
mod anyhow {
    pub(crate) type Result<T> = core::result::Result<T, ()>;
}
mod std {
    pub(super) mod fs {
        use super::super::Path;
        pub(crate) struct Metadata(usize);
        impl Metadata {
            pub(crate) fn len(&self) -> u64 {
                self.0 as u64
            }
        }
        pub(crate) fn metadata(path: &Path) -> Result<Metadata, ()> {
            Ok(Metadata(path.bytes.borrow().len()))
        }
        pub(crate) fn remove_file(path: &Path) -> Result<(), ()> {
            path.bytes.borrow_mut().clear();
            Ok(())
        }
    }
}
mod bald_input_cache_io {
    use super::{OUTPUT_DIGEST_LEN, Path};
    pub(crate) fn read_regular(path: &Path) -> Result<Vec<u8>, ()> {
        Ok(path.bytes.borrow().clone())
    }
    pub(super) mod output_digest {
        use super::{OUTPUT_DIGEST_LEN, Path};
        pub(crate) struct Digest([u8; OUTPUT_DIGEST_LEN]);
        impl Digest {
            pub(crate) fn bytes(self) -> [u8; OUTPUT_DIGEST_LEN] {
                self.0
            }
        }
        pub(crate) fn take(
            _: &super::super::bald_par::Par,
            output: &Path,
            _: Option<()>,
            _: Option<()>,
        ) -> Option<Digest> {
            Some(Digest(output.digest))
        }
    }
}
mod bald_atomic_write {
    pub(crate) fn replace(path: &super::Path, bytes: &[u8]) -> Result<(), ()> {
        path.bytes.replace(bytes.to_vec());
        Ok(())
    }
}
mod bald_input_fingerprint {
    pub(crate) fn probe_hash(bytes: &[u8]) -> u64 {
        u64::from(bytes[0])
    }
}
mod bald_output_io {
    pub(crate) struct OutputTransaction;
    pub(crate) fn write_artifact(
        _: &super::bald_par::Par,
        map: &super::Path,
        bytes: &[u8],
        _: &OutputTransaction,
    ) -> Result<(), ()> {
        assert!(map.bytes.borrow().is_empty());
        map.bytes.replace(bytes.to_vec());
        Ok(())
    }
}

#[kani::proof]
#[kani::unwind(37)]
fn retained_map_requires_both_generation_identities() {
    let par = bald_par::Par;
    let old = Path { digest: kani::any(), ..Path::default() };
    let new = Path { digest: kani::any(), ..Path::default() };
    let (first, second): (u64, u64) = kani::any();
    let old_map: [u8; 4] = kani::any();
    let new_map: [u8; 4] = kani::any();
    let cache = Path::default();
    save_payload(&par, &cache, &old, &old_map, first).unwrap();
    // The first record can remain on disk or be replaced after the next
    // successful publication. Both are looked up against the new identity.
    let replaced: bool = kani::any();
    if replaced {
        save_payload(&par, &cache, &new, &new_map, second).unwrap();
    }
    let bad_seal: bool = kani::any();
    if bad_seal {
        cache.bytes.borrow_mut()[8] ^= 1;
    }
    let current = CacheRead { cache: &cache, output: &new, manifest: second };
    let map = Path::default();
    let admitted = load(&par, current);
    let same_image = old.digest == new.digest;
    let same_input = first == second;
    let expected = !bad_seal && (replaced || same_image && same_input);
    assert!(admitted.is_some() == expected);
    if let Some(bytes) = admitted {
        replay(&par, current, &new, &map, &bytes, &bald_output_io::OutputTransaction).unwrap();
    }
    let written = map.bytes.borrow();
    assert!(written.len() == if expected { 4 } else { 0 });
    if expected {
        let witness = kani::any_where(|i: &usize| *i < 4);
        assert!(written[witness] == if replaced { new_map[witness] } else { old_map[witness] });
    }
    kani::cover!(!bad_seal && !replaced && same_image && !same_input, "stripped image hides a changed input");
    kani::cover!(!bad_seal && !replaced && !same_image && same_input, "unchanged inputs with changed output");
    kani::cover!(expected && !replaced, "retained generation replays");
    kani::cover!(expected && replaced && old_map[0] != new_map[0], "new map supersedes the old one");
    kani::cover!(bad_seal && replaced, "new generation with corrupt seal");
}
