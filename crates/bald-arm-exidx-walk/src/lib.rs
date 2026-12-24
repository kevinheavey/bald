//! GNU ld's walk over 32-bit ARM `.ARM.exidx` entries: which entries it
//! keeps, which input entries it drops, and the room a table needs for them.

use bald_elf_arm::EXIDX_CANTUNWIND;
use bald_par::Par;

/// What an entry's second word says, as ld's merging walk compares it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Description {
    CantUnwind,
    Inline(u32),
    Table,
}

#[inline]
pub fn unwind_kind(word: u32, table_reference: bool) -> Description {
    match word {
        _ if table_reference => Description::Table,
        EXIDX_CANTUNWIND => Description::CantUnwind,
        inline if inline & 0x8000_0000 != 0 => Description::Inline(inline),
        _ => Description::Table,
    }
}

/// GNU ld's elision (`elf32_arm_fix_exidx_coverage`), one entry at a time.
pub struct Walk {
    pub last: Option<Description>,
    pub merge: bool,
}

impl Walk {
    #[inline]
    pub fn keeps(&mut self, unwind: Description) -> bool {
        let elide = match unwind {
            Description::CantUnwind => self.last == Some(Description::CantUnwind),
            Description::Inline(_) => self.merge && self.last == Some(unwind),
            Description::Table => false,
        };
        self.last = Some(unwind);
        !elide
    }
}

/// Per table: (output section, offset, entry order, what it says, the
/// input (file, section) it comes from or [`NO_INPUT`]) for every entry
/// the table will hold, in no order. Synthetic coverage has order zero;
/// inputs and used thunks have one-based order.
pub type Entries = Vec<Entry>;
pub type Entry = (u32, u64, u32, Description, (u32, u32));
/// Input entries a walk drops, as (file, section, entry).
pub type Dropped = Vec<(usize, usize, usize)>;

pub const NO_INPUT: (u32, u32) = (u32::MAX, u32::MAX);

// Whether each entry's unwind word has an extab relocation. Offsets may be
// unsorted, duplicated, or refer to a different field.
pub fn table_references(count: usize, offsets: impl Iterator<Item = u64>) -> Vec<bool> {
    let mut references = vec![false; count];
    for offset in offsets {
        if offset % 8 == 4
            && let Ok(entry) = usize::try_from(offset / 8)
            && let Some(referenced) = references.get_mut(entry)
        {
            *referenced = true;
        }
    }
    references
}

/// The entries a table needs room for: those ld's walk keeps, and the
/// terminating CANTUNWIND in the table that takes it, but never less than
/// the inputs' own entries layout keeps (`copied`), which are placed in the
/// table at their offsets.
pub fn room(par: &Par, entries: &mut Entries, copied: u64, terminated: bool, merge: bool, order: Order<'_>) -> u64 {
    walk(par, entries, terminated, merge, false, order).0.0.max(copied)
}

/// Each output section's rank in address order, where that is known: a
/// linker script lists them. Without it any section may come first, so the
/// walk starts afresh in each and keeps at least what it would in any order.
pub type Order<'a> = Option<&'a [u32]>;

/// How many entries ld's walk over the code in `order` keeps, and, when `dropping`, the input
/// entries it drops, as (file, section, entry), for layout to delete those
/// it can. Before the first input or used thunk the unwinder already has
/// no program, so synthetic prefix coverage needs no room. Without an order
/// any output may come first, so that spares an entry only when each of them
/// starts with such coverage.
/// Also says whether the last entry (of every output section, without an
/// order) is a CANTUNWIND.
pub fn walk(
    par: &Par,
    entries: &mut Entries,
    terminated: bool,
    merge: bool,
    dropping: bool,
    order: Order<'_>,
) -> ((u64, bool), Dropped) {
    // Stable, so an entry listed first stays first at its offset.
    par.sort_by_key(entries, |&(output, offset, entry, ..)| {
        (order.map_or(output, |ranks| ranks[output as usize]), offset, entry)
    });
    let mut kept = u64::from(terminated);
    let mut dropped = Vec::new();
    let mut runs_end_unwinding = entries.is_empty();
    let mut spared = !entries.is_empty();
    for run in entries.chunk_by(|a, b| order.is_some() || a.0 == b.0) {
        let mut walk = Walk { last: None, merge };
        let prefix = run.iter().take_while(|entry| entry.2 == 0).count();
        // An input's own CANTUNWIND stands in for the coverage before it.
        let covered = prefix != 0 && run.get(prefix).is_none_or(|entry| entry.3 != Description::CantUnwind);
        kept += u64::from(covered);
        spared &= covered;
        for &(_, _, order, kind, input) in &run[prefix..] {
            if walk.keeps(kind) {
                kept += 1;
            } else if dropping && input != NO_INPUT {
                dropped.push((input.0 as usize, input.1 as usize, order as usize - 1));
            }
        }
        let last = walk.last.or((prefix != 0).then_some(Description::CantUnwind));
        runs_end_unwinding |= last != Some(Description::CantUnwind);
    }
    ((kept - u64::from(spared), !runs_end_unwinding), dropped)
}
