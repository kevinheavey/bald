//! Link-owned registration for cold native names. Keys are stable name addresses,
//! never diagnostic spelling: replacement-character decoys stay independent.
use bald_par::{Mutex, Once};
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[derive(Debug)]
pub struct NativeName {
    pub bytes: Vec<u8>,
    pub archive_len: usize,
    pub lto_member: Option<(usize, usize)>,
    /// GNU names thin members by the opened member path, without the archive.
    pub(crate) gnu_thin_name: Option<Vec<u8>>,
}
impl NativeName {
    pub fn parts(&self) -> (&[u8], Option<&[u8]>) {
        if self.archive_len == 0 {
            return (&self.bytes, None);
        }
        (&self.bytes[..self.archive_len], Some(&self.bytes[self.archive_len + 1..self.bytes.len() - 1]))
    }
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
    register_with_offset(name, bytes, native_archive_len, Some((archive_len, offset)), gnu_thin_name)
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
