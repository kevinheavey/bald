//! What the pieces of import tables are sorted by.

/// The key of an object from an import library: its archive, its DLL and its `role`, which is 0 for the front, 1 for an
/// import and 2 for the end. Imports come in the order of their `member` names, as with `SORT(*)` of GNU ld.
pub fn import_key(archive: &[u8], dll: &[u8], role: u8, member: &[u8]) -> Vec<u8> {
    let mut key = Vec::with_capacity(archive.len() + dll.len() + member.len() + 3);
    key.extend_from_slice(archive);
    key.push(0);
    key.extend_from_slice(dll);
    key.push(0);
    key.push(role);
    if role == 1 {
        key.extend_from_slice(member);
    }
    key
}
