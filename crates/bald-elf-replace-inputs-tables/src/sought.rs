//! A few names, looked for among all that a link's objects have.
use bald_elf_replace_elf::string;
use rustc_hash::FxHashSet;

/// The bytes of a name that are looked at first, and those of them that tell most names apart: the start of a Rust
/// name says which crate it is of.
const HEAD: usize = 48;
const TELLING: std::ops::Range<usize> = 32..HEAD;

/// Names to look for in string tables. Finding where a name ends took most of a search among the millions of long
/// names a Rust program's objects have, so only one that starts as one of these does is read to its end.
pub struct Sought<'n> {
    names: FxHashSet<&'n [u8]>,
    /// A bit for the telling bytes of each name that is longer than `HEAD`. A power of two of words.
    heads: Vec<u64>,
}

/// The table's last byte ends no name: where one of its names ends is not told without reading it.
#[derive(Debug, PartialEq, Eq)]
pub struct Unterminated;

fn spread(telling: &[u8]) -> usize {
    let word = |at: usize| telling[at..at + 8].iter().rev().fold(0u64, |word, &byte| word << 8 | u64::from(byte));
    let mixed = (word(0).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ word(8)).wrapping_mul(0xff51_afd7_ed55_8ccd);
    (mixed >> 32) as usize
}

impl<'n> Sought<'n> {
    pub fn new(names: impl Iterator<Item = &'n [u8]>) -> Self {
        let names: FxHashSet<&[u8]> = names.collect();
        let mut heads = vec![0u64; (names.len() / 4 + 1).next_power_of_two()];
        let words = heads.len();
        for name in names.iter().filter(|name| name.len() >= HEAD) {
            let at = spread(&name[TELLING]);
            heads[at / 64 % words] |= 1 << (at % 64);
        }
        Self { names, heads }
    }

    /// The one of the names that `strtab` has at `at`, if it is one: as `string` reads it, whose `None` is an error here.
    #[inline]
    pub fn find(&self, strtab: &[u8], at: u32) -> Result<Option<&'n [u8]>, Unterminated> {
        // Each name of a table that ends in a terminator has one.
        if strtab.last() == Some(&0) {
            let tail = strtab.get(at as usize..).filter(|tail| !tail.is_empty()).ok_or(Unterminated)?;
            let head = &tail[..tail.len().min(HEAD)];
            if let Some(end) = memchr::memchr(0, head) {
                return Ok(self.names.get(&head[..end]).copied());
            }
            let at = spread(&head[TELLING]);
            if self.heads[at / 64 % self.heads.len()] >> (at % 64) & 1 == 0 {
                return Ok(None);
            }
        }
        string(strtab, at).map(|name| self.names.get(name).copied()).ok_or(Unterminated)
    }
}

#[cfg(test)]
mod tests {
    use super::{HEAD, Sought, Unterminated};
    use bald_elf_replace_elf::string;

    /// Every offset of tables of names about as long as a head, with and without a last terminator, is read as by
    /// `string` and a look in the set.
    #[test]
    fn a_name_is_found_exactly_where_reading_it_whole_finds_it() {
        let long = |n: usize, c: u8| [vec![b'x'; n], vec![c; 20]].concat();
        let all: Vec<Vec<u8>> = (0..=70).flat_map(|n| [long(n, b'a'), long(n, b'b'), vec![b'y'; n]]).collect();
        let table: Vec<u8> = all.iter().flat_map(|name| [name.as_slice(), b"\0"].concat()).collect();
        let cut = &table[..table.len() - 1];
        for wanted in [&all[..], &all[60..90], &all[..1], &[][..]] {
            let sought = Sought::new(wanted.iter().map(Vec::as_slice));
            for table in [&table[..], cut, &table[..HEAD], &[]] {
                for at in 0..=table.len() as u32 + 1 {
                    let read = string(table, at).map(|name| wanted.iter().map(Vec::as_slice).find(|w| *w == name));
                    assert_eq!(sought.find(table, at), read.ok_or(Unterminated), "{at} of {}", table.len());
                }
            }
        }
    }
}
