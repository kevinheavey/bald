//! Interning for a relocatable Mach-O output's string table: each name is
//! written once, NUL-terminated, after the empty string at offset zero.
use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_name_table::{NameEntry, find, hash_slice};
use hashbrown::HashTable;

/// Interning for the output string table.
pub struct Strtab {
    bytes: Vec<u8>,
    map: HashTable<StringEntry>,
}

struct StringEntry {
    hash: u64,
    offset: u32,
    len: u32,
}

impl NameEntry<Vec<u8>> for StringEntry {
    type Id = u32;
    fn name<'a>(&'a self, storage: &'a Vec<u8>) -> &'a [u8] {
        let start = self.offset as usize;
        &storage[start..start + self.len as usize]
    }
    fn hash(&self, _: &Vec<u8>) -> u64 {
        self.hash
    }
    fn id(&self) -> u32 {
        self.offset
    }
}

impl Strtab {
    #[inline]
    pub fn new() -> Self {
        // Index 0 is the empty string, which is what `n_strx == 0` means.
        Strtab { bytes: vec![0], map: HashTable::new() }
    }
    #[inline]
    pub fn intern(&mut self, name: &[u8]) -> Result<u32> {
        if name.is_empty() {
            return Ok(0);
        }
        // With one nonempty name, the complete key follows byte zero.
        // Answer a repeated name without hashing or probing a bucket.
        if self.map.len() == 1 && self.bytes[1..self.bytes.len() - 1] == *name {
            return Ok(1);
        }
        self.intern_hashed(name, hash_slice(name))
    }
    /// The table as built: byte zero, then each name and its NUL.
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    #[inline]
    fn intern_hashed(&mut self, name: &[u8], hash: u64) -> Result<u32> {
        if let Some(off) = find(&self.map, &self.bytes, hash, name) {
            return Ok(off);
        }
        let off =
            u32::try_from(self.bytes.len()).map_err(|e| int_context(e, "Mach-O -r string table exceeds 4 GiB"))?;
        let new_len = self
            .bytes
            .len()
            .checked_add(name.len())
            .and_then(|size| size.checked_add(1))
            .context("Mach-O -r string-table size exceeds usize")?;
        u32::try_from(new_len).map_err(|e| int_context(e, "Mach-O -r string table exceeds 4 GiB"))?;
        self.bytes.extend_from_slice(name);
        self.bytes.push(0);
        self.map.insert_unique(hash, StringEntry { hash, offset: off, len: name.len() as u32 }, |entry| entry.hash);
        Ok(off)
    }
}

impl Default for Strtab {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relocatable_string_table_interns_without_duplicate_bytes() {
        let mut strings = Strtab::new();
        assert_eq!(strings.intern(b"alpha").unwrap(), 1);
        assert_eq!(strings.intern(b"beta").unwrap(), 7);
        assert_eq!(strings.intern(b"alpha").unwrap(), 1);
        assert_eq!(&strings.bytes, b"\0alpha\0beta\0");
    }

    #[test]
    fn colliding_string_spans_survive_growth_and_preserve_binary_names() {
        let mut strings = Strtab::new();
        let mut expected = vec![0];
        let mut names = Vec::new();
        let mut offsets = Vec::new();
        for i in 0..512u16 {
            let mut name = vec![0xff, 0];
            name.extend_from_slice(&i.to_le_bytes());
            name.resize(5 + usize::from(i % 61), b'x');
            let offset = expected.len() as u32;
            assert_eq!(strings.intern_hashed(&name, 7).unwrap(), offset);
            expected.extend_from_slice(&name);
            expected.push(0);
            names.push(name);
            offsets.push(offset);
        }
        for (name, &offset) in names.iter().zip(&offsets).rev() {
            assert_eq!(strings.intern_hashed(name, 7).unwrap(), offset);
        }
        assert_eq!(strings.bytes, expected);
        assert_eq!(strings.map.len(), names.len());
    }
}
