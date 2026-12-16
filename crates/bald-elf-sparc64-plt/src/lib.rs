//! The geometry of SPARC V9's `.plt`: small entries up to the 1 MiB reach of
//! a branch to the loader's resolver, then blocks of large ones. Layout
//! sizes the section and finds entries with it, apart from the rest of
//! `bald_elf_sparc64`, so the crates that hold every target's PLT do not
//! rebuild for an edit to SPARC's relocations.

/// `.plt` opens with four 32-byte entries the loader fills with its lazy
/// resolver (`.PLT0`, `.PLT1`, ...): the linker leaves them zero.
pub const PLT_HEADER_SIZE: u64 = 128;
/// A small PLT entry: `sethi (. - .PLT0), %g1; ba,a %xcc, .PLT1` and six
/// `nop`s the loader overwrites with a jump to the bound target.
pub const PLT_ENTRY_SIZE: u64 = 32;
/// How many small entries fit before `.plt` passes the 1 MiB reach of their
/// branch to `.PLT1`; later ones are large.
pub const NUM_SMALL_PLT: u64 = (0x10_0000 - PLT_HEADER_SIZE) / PLT_ENTRY_SIZE;
/// Large entries come in blocks of this many 24-byte stubs followed by as
/// many 8-byte data words, so a stub reaches its word with a 13-bit `ldx`.
const LARGE_BLOCK: u64 = 160;

#[cfg(test)]
/// Bytes of `.plt` for `count` entries. A block of large entries takes 32
/// bytes per entry too, so the formula does not change past the split.
const fn plt_size(count: u64) -> u64 {
    PLT_HEADER_SIZE + count * PLT_ENTRY_SIZE
}

/// An entry in a complete PLT. Only large entries have a data word.
pub enum Entry {
    Small(u64),
    Large(LargeEntry),
}

// A large stub's position depends only on its index. The start of the
// data words additionally depends on the number of stubs in this block.
#[derive(Clone, Copy)]
struct LargeSlot(u64);

impl LargeSlot {
    const fn block(self) -> u64 {
        self.0 / LARGE_BLOCK
    }

    const fn within_block(self) -> u64 {
        self.0 % LARGE_BLOCK
    }

    const fn start(self) -> u64 {
        0x10_0000 + self.block() * LARGE_BLOCK * PLT_ENTRY_SIZE
    }

    const fn code_offset(self) -> u64 {
        self.start() + self.within_block() * 24
    }
}

pub struct LargeEntry {
    slot: LargeSlot,
    stubs: u64,
}

impl LargeEntry {
    pub const fn code_offset(&self) -> u64 {
        self.slot.code_offset()
    }
    pub const fn data_offset(&self) -> u64 {
        self.slot.start() + self.stubs * 24 + self.slot.within_block() * 8
    }
}

/// Enumerating the complete table gives the actual number of stubs in
/// the last block, which can be shorter than the preceding ones.
pub fn entries(count: usize) -> impl Iterator<Item = Entry> {
    (0..count as u64).map(move |index| {
        if index < NUM_SMALL_PLT {
            return Entry::Small(plt_entry_offset(index));
        }
        let slot = LargeSlot(index - NUM_SMALL_PLT);
        let stubs = (count as u64 - NUM_SMALL_PLT - slot.block() * LARGE_BLOCK).min(LARGE_BLOCK);
        Entry::Large(LargeEntry { slot, stubs })
    })
}

/// Code addresses are independent of the number of stubs in the last block.
pub const fn plt_entry_offset(index: u64) -> u64 {
    if index < NUM_SMALL_PLT {
        return PLT_HEADER_SIZE + index * PLT_ENTRY_SIZE;
    }
    LargeSlot(index - NUM_SMALL_PLT).code_offset()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plt_split_and_blocks() {
        assert_eq!(NUM_SMALL_PLT, 32764);
        assert_eq!(plt_entry_offset(0), 128);
        assert_eq!(plt_entry_offset(NUM_SMALL_PLT - 1), 0x10_0000 - 32);
        assert_eq!(plt_entry_offset(NUM_SMALL_PLT), 0x10_0000);
        assert_eq!(plt_entry_offset(NUM_SMALL_PLT + 161), 0x10_0000 + 5120 + 24);
        // A full block: 160 stubs, then their words.
        let count = NUM_SMALL_PLT + 200;
        let data = |index| {
            let Entry::Large(large) = entries(count as usize).nth(index as usize).unwrap() else { panic!() };
            assert_eq!(large.code_offset(), plt_entry_offset(index));
            large.data_offset()
        };
        assert_eq!(data(NUM_SMALL_PLT), 0x10_0000 + 160 * 24);
        // The short last block of 40.
        assert_eq!(data(NUM_SMALL_PLT + 161), 0x10_0000 + 5120 + 40 * 24 + 8);
        assert_eq!(plt_size(count), 0x10_0000 + 200 * 32);
        // The ldx reach: the first stub of a full block to its word.
        let reach = data(NUM_SMALL_PLT) - (0x10_0000 + 4);
        assert!(reach < 0x1000);
        for count in [NUM_SMALL_PLT, NUM_SMALL_PLT + 1, NUM_SMALL_PLT + 160, NUM_SMALL_PLT + 161] {
            for (i, entry) in entries(count as usize).enumerate() {
                let code = match entry {
                    Entry::Small(code) => code,
                    Entry::Large(large) => {
                        assert!(large.data_offset() + 8 <= plt_size(count));
                        large.code_offset()
                    }
                };
                assert_eq!(code, plt_entry_offset(i as u64));
            }
        }
    }
}
