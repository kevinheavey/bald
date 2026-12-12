use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use hashbrown::HashTable;

/// One offset per distinct name in the string table.
#[derive(Default)]
pub struct InternedNames {
    // The caller already computed the name hash; use it directly for routing
    // and retain it beside the packed offset/length for table growth.
    primary: HashTable<(u64, Location)>,
    collisions: Vec<NameCollision>,
}

impl InternedNames {
    pub fn reserve(&mut self, count: usize) {
        self.primary.reserve(count, |&(hash, _)| hash);
    }

    /// The offset of `name`, if interned; `bytes(offset, len)` reads a
    /// candidate string.
    #[inline]
    fn find<'a>(&self, hash: u64, name: &[u8], bytes: impl Fn(usize, usize) -> &'a [u8]) -> Option<u32> {
        let &(_, Location { offset, len }) = self.primary.find(hash, |&(stored, _)| stored == hash)?;
        if bytes(offset as usize, len as usize) == name {
            return Some(offset);
        }
        (self.collisions.iter())
            .find(|collision| {
                collision.hash == hash && bytes(collision.offset as usize, collision.len as usize) == name
            })
            .map(|collision| collision.offset)
    }

    #[inline]
    fn insert(&mut self, hash: u64, offset: u32, len: u32) {
        self.primary
            .entry(hash, |&(stored, _)| stored == hash, |&(hash, _)| hash)
            .and_modify(|_| self.collisions.push(NameCollision { hash, offset, len }))
            .or_insert((hash, Location { offset, len }));
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Location {
    offset: u32,
    len: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct NameCollision {
    hash: u64,
    offset: u32,
    len: u32,
}

pub fn intern(strtab: &mut Vec<u8>, names: &mut InternedNames, name: &[u8]) -> Result<u32> {
    if name.is_empty() {
        return Ok(0);
    }
    intern_hashed(strtab, names, name, bald_name_table::hash_bytes(name))
}

pub fn intern_hashed(strtab: &mut Vec<u8>, names: &mut InternedNames, name: &[u8], hash: u64) -> Result<u32> {
    if let Some(offset) = names.find(hash, name, |start, len| &strtab[start..start + len]) {
        return Ok(offset);
    }
    let offset = u32::try_from(strtab.len()).map_err(|e| int_context(e, "Mach-O string table exceeds 4 GiB"))?;
    let name_len = u32::try_from(name.len()).map_err(|e| int_context(e, "Mach-O symbol name exceeds 4 GiB"))?;
    let new_size = strtab
        .len()
        .checked_add(name.len())
        .and_then(|size| size.checked_add(1))
        .context("Mach-O string-table size overflows usize")?;
    u32::try_from(new_size).map_err(|e| int_context(e, "Mach-O string table exceeds 4 GiB"))?;
    strtab.extend_from_slice(name);
    strtab.push(0);
    names.insert(hash, offset, name_len);
    Ok(offset)
}

/// Strings `emit` has placed but not yet copied: their offsets run on from
/// the committed table, in order, so a lookup is a binary search.
pub struct Pending<'s> {
    committed: usize,
    end: usize,
    strings: Vec<(u32, &'s [u8])>,
}

impl<'s> Pending<'s> {
    /// Nothing pending yet, after a table `committed` bytes long.
    pub fn new(committed: usize) -> Self {
        Self { committed, end: committed, strings: Vec::new() }
    }

    fn bytes<'t>(&'t self, strtab: &'t [u8], offset: usize, len: usize) -> &'t [u8] {
        if offset < self.committed {
            return &strtab[offset..offset + len];
        }
        let index = self
            .strings
            .binary_search_by_key(&(offset as u32), |&(start, _)| start)
            .expect("a pending offset names a pending string");
        self.strings[index].1
    }
}

/// `intern_hashed`, placing a new string after the pending ones instead of
/// copying it now: the same offsets, in the same order.
pub fn intern_deferred<'s, const RECORD: bool>(
    strtab: &[u8],
    names: &mut InternedNames,
    pending: &mut Pending<'s>,
    name: &'s [u8],
    hash: u64,
) -> Result<u32> {
    if let Some(offset) = names.find(hash, name, |start, len| pending.bytes(strtab, start, len)) {
        return Ok(offset);
    }
    let offset = u32::try_from(pending.end).map_err(|e| int_context(e, "Mach-O string table exceeds 4 GiB"))?;
    let name_len = u32::try_from(name.len()).map_err(|e| int_context(e, "Mach-O symbol name exceeds 4 GiB"))?;
    let end = (pending.end).checked_add(name.len() + 1).context("Mach-O string-table size overflows usize")?;
    u32::try_from(end).map_err(|e| int_context(e, "Mach-O string table exceeds 4 GiB"))?;
    pending.end = end;
    pending.strings.push((offset, name));
    if RECORD {
        names.insert(hash, offset, name_len);
    }
    Ok(offset)
}

include!("commit.rs");

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn location_keeps_both_fields_in_one_word() {
        assert_eq!(std::mem::size_of::<(u64, Location)>(), 16);
        let mut names = InternedNames::default();
        names.insert(42, 0x8000_0001, 3);
        assert_eq!(
            names.find(42, b"abc", |offset, len| {
                assert_eq!((offset, len), (0x8000_0001, 3));
                b"abc"
            }),
            Some(0x8000_0001)
        );
    }

    #[test]
    #[should_panic(expected = "pending strings must follow the committed prefix")]
    fn pending_rejects_a_changed_prefix_length() {
        let mut bytes = vec![0];
        let pending = Pending::new(bytes.len());
        bytes.push(0);
        bald_test_support_par::par(|par| commit_pending(par, &mut bytes, pending));
    }

    #[test]
    fn hits_do_not_grow_a_full_primary_table() {
        let mut bytes = vec![0];
        let mut names = InternedNames::default();
        names.reserve(3);
        let capacity = names.primary.capacity();
        for i in 0..capacity {
            intern_hashed(&mut bytes, &mut names, &[i as u8], i as u64).unwrap();
        }
        for _ in 0..10 {
            assert_eq!(intern_hashed(&mut bytes, &mut names, &[0], 0).unwrap(), 1);
            let mut pending = super::Pending::new(bytes.len());
            assert_eq!(super::intern_deferred::<true>(&bytes, &mut names, &mut pending, &[0], 0).unwrap(), 1);
        }
        assert_eq!(names.primary.capacity(), capacity);
    }

    #[test]
    fn symbol_name_interning_handles_hash_collisions() {
        let mut strtab = vec![0];
        let mut names = InternedNames::default();

        assert_eq!(intern_hashed(&mut strtab, &mut names, b"first", 7).unwrap(), 1);
        assert_eq!(intern_hashed(&mut strtab, &mut names, b"second", 7).unwrap(), 7);
        assert_eq!(intern_hashed(&mut strtab, &mut names, b"first", 7).unwrap(), 1);
        assert_eq!(intern_hashed(&mut strtab, &mut names, b"second", 7).unwrap(), 7);
        assert_eq!(strtab, b"\0first\0second\0");
    }
}
