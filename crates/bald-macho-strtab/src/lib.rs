use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use hashbrown::HashTable;

/// One offset per distinct name in the string table.
#[derive(Default)]
struct InternedNames {
    // The caller already computed the name hash; use it directly for routing
    // and retain it beside the packed offset/length for table growth.
    primary: HashTable<(u64, Location)>,
    collisions: Vec<NameCollision>,
}

impl InternedNames {
    fn reserve(&mut self, count: usize) {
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

/// Committed strings and the index whose offsets address them.
pub struct StringTable {
    bytes: Vec<u8>,
    names: InternedNames,
}

impl Default for StringTable {
    fn default() -> Self {
        Self { bytes: vec![0], names: InternedNames::default() }
    }
}

impl StringTable {
    pub fn reserve_names(&mut self, count: usize) {
        self.names.reserve(count);
    }

    pub fn reserve_bytes(&mut self, bound: usize) {
        if self.bytes.capacity() < bound {
            self.bytes.reserve(bound - self.bytes.len());
        }
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    pub fn intern(&mut self, name: &[u8]) -> Result<u32> {
        if name.is_empty() {
            return Ok(0);
        }
        self.intern_hashed(name, bald_name_table::hash_bytes(name))
    }

    pub fn intern_hashed(&mut self, name: &[u8], hash: u64) -> Result<u32> {
        if let Some(offset) = self.names.find(hash, name, |start, len| &self.bytes[start..start + len]) {
            return Ok(offset);
        }
        let len = u32::try_from(name.len()).map_err(|e| int_context(e, "Mach-O symbol name exceeds 4 GiB"))?;
        let offset = self.append(name)?;
        self.names.insert(hash, offset, len);
        Ok(offset)
    }

    /// Append without recording, used for the final import symbols.
    pub fn append(&mut self, name: &[u8]) -> Result<u32> {
        let strtab = &mut self.bytes;
        let offset = u32::try_from(strtab.len()).map_err(|e| int_context(e, "Mach-O string table exceeds 4 GiB"))?;
        let new_size = strtab
            .len()
            .checked_add(name.len())
            .and_then(|size| size.checked_add(1))
            .context("Mach-O string-table size overflows usize")?;
        u32::try_from(new_size).map_err(|e| int_context(e, "Mach-O string table exceeds 4 GiB"))?;
        strtab.extend_from_slice(name);
        strtab.push(0);
        Ok(offset)
    }

    /// Move the entire table into a batch. Cancellation drops both the
    /// strings and the index, including any uncommitted offsets.
    pub fn defer<'s>(self) -> Pending<'s> {
        let committed = self.bytes.len();
        Pending { table: self, batch: Batch { committed, end: committed, strings: Vec::new() } }
    }
}

/// A batch can only commit to the table it started with.
///
/// ```compile_fail,E0061
/// use bald_macho_strtab::{Pending, StringTable};
/// fn foreign(par: &bald_par::Par, batch: Pending<'_>, other: StringTable) {
///     batch.commit(par, other);
/// }
/// ```
///
/// ```compile_fail,E0382
/// let table = bald_macho_strtab::StringTable::default();
/// let batch = table.defer();
/// drop(batch);
/// let _ = table.into_bytes();
/// ```
pub struct Pending<'s> {
    table: StringTable,
    batch: Batch<'s>,
}

/// Strings `emit` has placed but not yet copied: their offsets run on from
/// the committed table, in order, so a lookup is a binary search.
struct Batch<'s> {
    committed: usize,
    end: usize,
    strings: Vec<(u32, &'s [u8])>,
}

impl Batch<'_> {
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

impl<'s> Pending<'s> {
    pub fn commit(mut self, par: &bald_par::Par) -> StringTable {
        commit_pending(par, &mut self.table.bytes, self.batch);
        self.table
    }

    /// Place the name after the pending ones, preserving insertion order.
    #[inline]
    pub fn intern<const RECORD: bool>(&mut self, name: &'s [u8], hash: u64) -> Result<u32> {
        let StringTable { bytes: strtab, names } = &mut self.table;
        let pending = &mut self.batch;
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
}

// Small batches cost less to copy directly than to distribute across workers.
const SERIAL_BYTES: usize = 16 << 10;
type Slot = std::mem::MaybeUninit<u8>;

/// Copy the pending strings, each NUL-terminated, onto the end of `strtab`
/// on several threads: they are contiguous, and on a debug link they are
/// most of a 76 MB table.
fn commit_pending(par: &bald_par::Par, strtab: &mut Vec<u8>, pending: Batch<'_>) {
    use rayon::prelude::*;
    assert_eq!(strtab.len(), pending.committed, "pending strings must follow the committed prefix");
    let added = pending.end - pending.committed;
    strtab.reserve(added);
    let mut spare = &mut strtab.spare_capacity_mut()[..added];
    let copy = |chunk: &[(u32, &[u8])], mut remaining: &mut [Slot]| {
        for &(_, bytes) in chunk {
            assert!(bytes.len() < remaining.len());
            remaining[..bytes.len()].write_copy_of_slice(bytes);
            remaining[bytes.len()].write(0);
            remaining = &mut remaining[bytes.len() + 1..];
        }
        assert!(remaining.is_empty());
    };
    if added <= SERIAL_BYTES || rayon::current_num_threads() == 1 {
        copy(&pending.strings, spare);
    } else {
        // Four writers: the table's pages are new, and more threads faulting
        // them in at once contend in the kernel.
        const WRITERS: usize = 4;
        let group = pending.strings.len().div_ceil(WRITERS).max(1);
        let chunks = pending.strings.chunks(group);
        let count = chunks.len();
        let mut jobs: [_; WRITERS] = Default::default();
        for (job, chunk) in jobs.iter_mut().zip(chunks) {
            let &(last, name) = chunk.last().unwrap();
            let len = (last - chunk[0].0) as usize + name.len() + 1;
            let (out, rest) = spare.split_at_mut(len);
            *job = (chunk, out);
            spare = rest;
        }
        assert!(spare.is_empty());
        par.iter_mut(&mut jobs[..count]).for_each(|(chunk, out)| copy(chunk, out));
    }
    // SAFETY: the workers consumed the entire reserved suffix, initializing
    // each name and its NUL before the new length is published.
    unsafe { strtab.set_len(pending.end) };
}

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
    fn rejected_insert_does_not_publish_a_name_or_move_the_pending_end() {
        fn check<const RECORD: bool>() {
            let mut table = StringTable::default();
            assert_eq!(table.intern_hashed(b"x", 7).unwrap(), 1);
            let mut batch = table.defer();
            batch.batch.end = u32::MAX as usize;
            for hash in [7, 42] {
                assert!(batch.intern::<RECORD>(b"y", hash).is_err());
            }
            assert_eq!(batch.batch.end, u32::MAX as usize);
            assert!(batch.batch.strings.is_empty());
            assert!(batch.table.names.collisions.is_empty());
            assert_eq!(batch.table.names.primary.len(), 1);
        }
        check::<true>();
        check::<false>();
    }

    #[test]
    fn hits_do_not_grow_a_full_primary_table() {
        let mut table = StringTable::default();
        table.reserve_names(3);
        let capacity = table.names.primary.capacity();
        for i in 0..capacity {
            table.intern_hashed(&[i as u8], i as u64).unwrap();
        }
        for _ in 0..10 {
            assert_eq!(table.intern_hashed(&[0], 0).unwrap(), 1);
            let mut pending = table.defer();
            assert_eq!(pending.intern::<true>(&[0], 0).unwrap(), 1);
            table = bald_test_support_par::par(|par| pending.commit(par));
        }
        assert_eq!(table.names.primary.capacity(), capacity);
    }

    #[test]
    fn symbol_name_interning_handles_hash_collisions() {
        let mut table = StringTable::default();

        assert_eq!(table.intern_hashed(b"first", 7).unwrap(), 1);
        assert_eq!(table.intern_hashed(b"second", 7).unwrap(), 7);
        assert_eq!(table.intern_hashed(b"first", 7).unwrap(), 1);
        assert_eq!(table.intern_hashed(b"second", 7).unwrap(), 7);
        assert_eq!(table.into_bytes(), b"\0first\0second\0");
    }
}
