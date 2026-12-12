//! Link-owned registration for cold native names. Keys are stable name addresses,
//! never diagnostic spelling: replacement-character decoys stay independent.
use bald_par::{Mutex, Once};
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LtoMember<'a> {
    pub archive: &'a str,
    pub member: &'a str,
    pub physical_offset: usize,
}

#[derive(Debug)]
pub struct NativeName {
    pub bytes: Vec<u8>,
    pub archive_len: usize,
    /// Display prefix length and physical member offset. Use lto_parts to validate the display boundary.
    pub lto_member: Option<(usize, usize)>,
    /// GNU names thin members by the opened member path, without the archive.
    pub(crate) gnu_thin_name: Option<Vec<u8>>,
}
impl NativeName {
    pub fn parts(&self) -> (&[u8], Option<&[u8]>) {
        match member_bytes(&self.bytes, self.archive_len) {
            Some(member) => (&self.bytes[..self.archive_len], Some(member)),
            None => (&self.bytes, None),
        }
    }

    /// The byte boundary in the displayed name can differ from the native one.
    pub fn lto_parts<'a>(&self, name: &'a str) -> Option<LtoMember<'a>> {
        let (display_len, physical_offset) = self.lto_member?;
        let (archive, tail) = name.split_at_checked(display_len)?;
        let member = tail.strip_prefix('(')?.strip_suffix(')')?;
        (!archive.is_empty()).then_some(LtoMember { archive, member, physical_offset })
    }
}
fn member_bytes(bytes: &[u8], archive_len: usize) -> Option<&[u8]> {
    if archive_len == 0 {
        return None;
    }
    bytes.get(archive_len..)?.strip_prefix(b"(")?.strip_suffix(b")")
}
type Names = Mutex<FxHashMap<(usize, usize), Arc<NativeName>>>;
fn table() -> &'static Names {
    static TABLE: Once<Names> = Once::new();
    TABLE.get_or_init(Default::default)
}
pub struct Registration((usize, usize), Arc<NativeName>);
pub fn register(name: &str, bytes: Vec<u8>, archive_len: usize) -> Registration {
    register_with_offset(name, bytes, archive_len, None, None)
}
pub fn register_lto_member(name: &str, archive_len: usize, offset: usize) -> Registration {
    let native = get(name);
    let bytes = native.as_ref().map_or_else(|| name.as_bytes().to_vec(), |value| value.bytes.clone());
    let native_archive_len = native.as_ref().map_or(archive_len, |value| value.archive_len);
    let gnu_thin_name = native.as_ref().and_then(|value| value.gnu_thin_name.clone());
    let member = member_bytes(name.as_bytes(), archive_len).map(|_| (archive_len, offset));
    register_with_offset(name, bytes, native_archive_len, member, gnu_thin_name)
}
pub fn register_thin_member(name: &str, bytes: Vec<u8>, archive_len: usize, path: Vec<u8>) -> Registration {
    register_with_offset(name, bytes, archive_len, None, Some(path))
}
fn register_with_offset(
    name: &str,
    bytes: Vec<u8>,
    archive_len: usize,
    lto_member: Option<(usize, usize)>,
    gnu_thin_name: Option<Vec<u8>>,
) -> Registration {
    let key = (name.as_ptr() as usize, name.len());
    // Preserve malformed names verbatim as ordinary inputs.
    let archive_len = if member_bytes(&bytes, archive_len).is_some() { archive_len } else { 0 };
    let value = Arc::new(NativeName { bytes, archive_len, lto_member, gnu_thin_name });
    table().with(|table| table.insert(key, value.clone()));
    Registration(key, value)
}
pub fn get(name: &str) -> Option<Arc<NativeName>> {
    let key = (name.as_ptr() as usize, name.len());
    table().with(|table| table.get(&key).cloned())
}
impl Drop for Registration {
    fn drop(&mut self) {
        table().with(|table| {
            if table.get(&self.0).is_some_and(|value| Arc::ptr_eq(value, &self.1)) {
                table.remove(&self.0);
            }
        });
    }
}
