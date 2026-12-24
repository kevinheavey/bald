//! The TOCs of a GNU ppc64 link whose small-model code needs several.
//!
//! `-mcmodel=small` code reaches 64 KiB around r2. When the objects compiled
//! that way need more together, GNU ld gives runs of them a TOC pointer each,
//! and a call between two of them goes through a thunk that moves r2
//! (`bald_elf_ppc64::toc_switch`). [`Plan`] is who shares which TOC, decided
//! on a layout with one; [`Tocs`] adds the addresses of the layout made for
//! it. A link that needs one TOC has neither.

pub mod folds;

use bald_got_key::GotEntry;
use bald_got_types::GotTable;
use bald_input_types::InputSectionId;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// Above every offset a GOT has: the offset of a copied slot until its TOC
/// has an address.
const UNPLACED: u64 = 1 << 62;
const GROUP_SHIFT: u32 = 40;

/// Where a TOC after the first starts in the output's TOC section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Start {
    /// Right before this input section.
    Input(InputSectionId),
    /// After the last one.
    End,
}

/// A TOC after the first: copies of the GOT slots its files use, then the
/// files' own `.toc` sections.
#[derive(Clone)]
pub struct Group {
    pub start: Start,
    pub entries: Vec<GotEntry>,
    /// The bytes of `entries`, rounded up to the alignment of what follows.
    pub bytes: u64,
}

#[derive(Default)]
pub struct Plan {
    /// The TOC of each file's code: 0 is the ordinary one.
    pub files: Vec<u16>,
    /// Sections whose TOC is not their file's: the pieces of `.init` and
    /// `.fini`, which run on into each other, and folded sections.
    pub sections: FxHashMap<InputSectionId, u16>,
    /// The code that needs r2 to hold its TOC pointer.
    pub users: FxHashSet<InputSectionId>,
    /// The TOCs after the first, by address.
    pub groups: Vec<Group>,
    /// The name of the output section holding the files' TOC entries.
    pub output: Vec<u8>,
}

impl Plan {
    pub fn group(&self, section: InputSectionId) -> usize {
        usize::from(match self.sections.get(&section) {
            Some(&group) => group,
            None => self.files.get(section.file().index()).copied().unwrap_or(0),
        })
    }

    /// Give `got` the slots the later TOCs copy, for the dynamic relocations
    /// and the GOT's writers to see. [`Self::place_slots`] places them.
    pub fn copy_slots(&self, got: &mut GotTable) {
        for (group, entries) in self.groups.iter().enumerate() {
            let mut offset = 0;
            for &entry in &entries.entries {
                got.push_copy(entry, UNPLACED | (group as u64) << GROUP_SHIFT | offset);
                offset += entry.size(got.word);
            }
        }
    }

    /// Move the copied slots of `got`, whose offsets are from `got_addr`, to
    /// `starts`, each later TOC's address.
    pub fn place_slots(got: &mut GotTable, got_addr: u64, starts: &[u64]) {
        for (_, offset) in got.entries.iter_mut().rev().take_while(|(_, offset)| *offset >= UNPLACED) {
            let group = (*offset - UNPLACED) >> GROUP_SHIFT;
            *offset = (starts[group as usize] + (*offset & ((1 << GROUP_SHIFT) - 1))).wrapping_sub(got_addr);
        }
    }
}

pub struct Tocs {
    pub plan: Arc<Plan>,
    /// r2 by TOC.
    pub pointers: Vec<u64>,
    /// The addresses of copied GOT slots, by TOC and first slot's offset.
    pub slots: FxHashMap<(usize, u64), u64>,
    /// The first slot the loader fills for a call stub, and the slots' size.
    pub plt: (u64, u64),
    /// The first IFUNC slot, and the slots' size.
    pub iplt: (u64, u64),
}

impl Tocs {
    /// The address of the GOT slot at `offset` that code using `toc` reads.
    pub fn slot(&self, toc: usize, got_addr: u64, offset: u64) -> u64 {
        self.slots.get(&(toc, offset)).copied().unwrap_or(got_addr.wrapping_add(offset))
    }
}

#[cfg(test)]
mod tests {
    use super::{Group, Plan, Start};
    use bald_got_key::{GotEntry, GotTarget};
    use bald_got_types::GotTable;
    use bald_input_types::{GlobalId, InputSectionId};

    #[test]
    fn copies_keep_the_first_slot_and_follow_their_toc() {
        let mut got = GotTable::default();
        got.word = 8;
        let global = GotTarget::Global(GlobalId::from_u32(3));
        got.add(GotEntry::Addr(global));
        got.add(GotEntry::TlsIndex(global));
        let size = got.size;
        let section = InputSectionId::from_u32(1, 2);
        let entries = vec![GotEntry::TlsIndex(global), GotEntry::Addr(global)];
        let plan = Plan {
            files: vec![0, 1],
            groups: vec![Group { start: Start::Input(section), entries, bytes: 24 }],
            ..Plan::default()
        };
        plan.copy_slots(&mut got);
        Plan::place_slots(&mut got, 0x1000, &[0x3000]);
        assert_eq!((got.size, got.offset_of(GotEntry::Addr(global)).unwrap()), (size, 0));
        assert_eq!(got.entries.iter().map(|entry| entry.1).collect::<Vec<_>>(), [0, 8, 0x2000, 0x2010]);
        assert!(got.address_entry(got.entries[3].0) == Some((global, 0)));
        assert_eq!((plan.group(section), plan.group(InputSectionId::from_u32(0, 0))), (1, 0));
    }
}
