//! Which sections of an object have one of a set of names.

use bald_elf_abi::Shdr;
use bald_elf_types::{SHF_ALLOC, SHF_LINK_ORDER};
use bald_input_types::ObjectFile;

/// The names to find, each with a number.
pub trait Wanted {
    fn number(&self, name: &[u8]) -> Option<u32>;
    /// A hint that this header's name is about to be read.
    fn prefetch(&self, header: &Shdr);
}

/// Sparse candidates defeat the hardware prefetcher: each section's test runs
/// `AHEAD` sections early, prefetching a candidate's header, and its result
/// waits in a ring.
const AHEAD: usize = 8;

/// A walk over the allocated sections of one object with a wanted name.
/// `lengths` has the `length_bit` of each wanted name. Without `link_order`,
/// sections with `SHF_LINK_ORDER` do not count.
#[derive(Clone, Copy)]
pub struct Selection {
    lengths: u64,
    link_order: bool,
    next: usize,
    ring: [bool; AHEAD],
}

/// Names of 63 bytes and more share a bit.
#[inline]
pub fn length_bit(length: usize) -> u64 {
    1u64 << if length < 63 { length } else { 63 }
}

/// The length test, then `SHF_ALLOC` from the dense class table: the
/// unmeasured relocation and symbol tables pass the length test and are never
/// allocated. Cached lengths reject most sections without reading headers or
/// names.
#[inline]
fn candidate(object: &ObjectFile<'_>, lengths: u64, section: usize) -> bool {
    if section >= object.sections.len() {
        return false;
    }
    if section < object.sec_name_lens.len()
        && let Some(length) = object.sec_name_lens[section].get()
        && lengths & length_bit(length) == 0
    {
        return false;
    }
    if section < object.sec_class.len() {
        object.sec_class[section].alloc()
    } else {
        object.sections[section].sh_flags & SHF_ALLOC != 0
    }
}

#[inline]
fn wanted<N: Wanted>(object: &ObjectFile<'_>, names: &N, link_order: bool, section: usize) -> Option<u32> {
    if !link_order && object.sections[section].sh_flags & SHF_LINK_ORDER != 0 {
        return None;
    }
    names.number(object.section_name_at(section))
}

impl Selection {
    #[inline]
    pub fn start<N: Wanted>(object: &ObjectFile<'_>, names: &N, link_order: bool, lengths: u64) -> Self {
        let mut ring = [false; AHEAD];
        let mut section = 0;
        while section < AHEAD {
            if candidate(object, lengths, section) {
                names.prefetch(&object.sections[section]);
                ring[section] = true;
            }
            section += 1;
        }
        Self { lengths, link_order, next: 0, ring }
    }

    /// The next section with a wanted name, and the name's number.
    #[inline]
    pub fn advance<N: Wanted>(&mut self, object: &ObjectFile<'_>, names: &N) -> Option<(usize, u32)> {
        while self.next < object.sections.len() {
            let section = self.next;
            let slot = section % AHEAD;
            let here = self.ring[slot];
            let ahead = candidate(object, self.lengths, section + AHEAD);
            if ahead {
                names.prefetch(&object.sections[section + AHEAD]);
            }
            self.ring[slot] = ahead;
            self.next = section + 1;
            if here && let Some(number) = wanted(object, names, self.link_order, section) {
                return Some((section, number));
            }
        }
        None
    }
}
