//! Two additional dependencies at the storage boundary: environment flags
//! checked at load, and the already-open descriptor checked before mutation.
use crate::MetadataIdentity;

mod std {
    pub(super) mod path {
        pub(crate) type Path = super::super::Path;
    }
    pub(super) mod fs {
        use crate::MetadataIdentity;
        pub(crate) struct OpenOptions(bool, bool);
        impl OpenOptions {
            pub(crate) fn new() -> Self {
                Self(false, false)
            }
            pub(crate) fn read(&mut self, v: bool) -> &mut Self {
                self.0 = v;
                self
            }
            pub(crate) fn write(&mut self, v: bool) -> &mut Self {
                self.1 = v;
                self
            }
            pub(crate) fn open(&self, path: &super::super::Path) -> Result<File, ()> {
                assert!(self.0 && self.1);
                path.as_ref().copied().ok_or(())
            }
        }
        #[derive(Clone, Copy, kani::Arbitrary)]
        pub(crate) struct File(pub Option<MetadataIdentity>);
    }
}
type Path = Option<std::fs::File>;
fn stat_file(file: &std::fs::File) -> Option<MetadataIdentity> {
    file.0
}
include!("open.rs");

#[kani::proof]
fn opened_cache_is_loaded_file() {
    let path: Path = kani::any();
    let loaded: MetadataIdentity = kani::any();
    let now = path.and_then(|file| file.0);
    let result = open_loaded_cache(&path, loaded);
    let same = now.is_some_and(|id| id.inode == loaded.inode && id.device == loaded.device);
    assert!(result.is_some() == same);
    if let Some(file) = result {
        assert!(file.0 == now);
    }
}

// Four symbolic bytes represent a decoded note stream. One ordinary file
// followed by two paths, each independently invalid, unrelated, or a probe.
mod bald_binary_read {
    pub(super) fn read_u32_le(data: &[u8], at: usize) -> Option<u32> {
        assert!(at == 12);
        Some(data[0] as u32)
    }
}
struct Counts {
    notes: usize,
    misses: usize,
}
struct Cursor<'a>(&'a [u8]);
struct Field {
    path: u8,
}
impl Cursor<'_> {
    fn next_note(&mut self) -> Option<()> {
        let (head, tail) = self.0.split_first()?;
        self.0 = tail;
        (*head != 0).then_some(())
    }
    fn next_path(&mut self) -> Option<Field> {
        let (head, tail) = self.0.split_first()?;
        self.0 = tail;
        (*head != 0).then_some(Field { path: *head })
    }
}
pub(crate) struct DecodedCacheNotes<'a> {
    counts: Counts,
    cursor: Cursor<'a>,
}
impl<'a> DecodedCacheNotes<'a> {
    fn decode(data: &'a [u8], start: usize) -> Option<Self> {
        assert!(start == 0);
        (data[0] < 128).then_some(Self { counts: Counts { notes: 1, misses: 2 }, cursor: Cursor(&data[1..]) })
    }
}
fn matches_probe(path: u8) -> Option<bool> {
    match path {
        1 => Some(true),
        2 => Some(false),
        _ => None,
    }
}
include!("env.rs");

#[kani::proof]
#[kani::unwind(3)]
fn recorded_environment_must_be_current() {
    let data: [u8; 4] = kani::any();
    let [flags, file, a, b] = data;
    let no_probes = flags & 1 == 0;
    let valid = flags < 128 && file != 0 && a != 0 && b != 0;
    let unchanged = (a == 1 || b == 1) && a != 2 && b != 2;
    assert!(valid_notes(&data) == (no_probes || (valid && unchanged)));
}
