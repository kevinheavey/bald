//! Which sorted entries go into the slots of a table, and the bytes of each.

use bald_arm_exidx_elide::reach::in_prel31;
use bald_arm_exidx_walk::{Walk, unwind_kind};
use bald_elf_arm::EXIDX_CANTUNWIND;

/// (function, unwind word, extab address) and a mark: at first whether an
/// input or thunk describes the function, later whether the entry needs a slot.
pub(crate) type Entry = (u64, u32, Option<u64>, bool);
pub(crate) type Row = (u64, u32, Option<u64>);
/// (function, address, unwind word, extab address) of each row written.
pub(crate) type Written = Vec<(u64, u64, u32, Option<u64>)>;

/// Why the entries do not fit the slots that layout reserved.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Misfit {
    Outgrown,
    Unfilled,
}

/// Mark the entries that GNU ld's walk keeps, from the first described one
/// on. Returns that one's index and how many are marked.
fn mark(entries: &mut [Entry], merge: bool) -> (Option<usize>, usize) {
    let mut walk = Walk { last: None, merge };
    let mut first = None;
    let mut kept = 0;
    let mut previous = None;
    #[expect(clippy::needless_range_loop, reason = "Aeneas has no model of iter_mut().enumerate()")]
    for i in 0..entries.len() {
        let (function, unwind, extab, described) = entries[i];
        if described && first.is_none() {
            first = Some(i);
        }
        let unique = previous != Some(function);
        previous = Some(function);
        let required = first.is_some() && unique && walk.keeps(unwind_kind(unwind, extab.is_some()));
        entries[i].3 = required;
        kept += usize::from(required);
    }
    (first, kept)
}

/// The entries for `slots` rows: the marked ones, then others in order while
/// there is room.
fn select(entries: &[Entry], first: Option<usize>, slots: usize, kept: usize) -> Vec<Row> {
    let mut rows = Vec::with_capacity(slots);
    let mut spare = slots - kept;
    // Prefer actual later coverage boundaries over repeating the first
    // descriptor at an unused leading slot. Keep those leading slots only
    // when the inputs' physical storage cannot otherwise be filled.
    let leading = first.unwrap_or(0);
    let mut leading_spare = spare.saturating_sub(entries.len() - leading - kept);
    for i in 0..entries.len() {
        let (function, unwind, extab, required) = entries[i];
        if required {
            rows.push((function, unwind, extab));
        } else if i >= leading {
            if spare > 0 {
                spare -= 1;
                rows.push((function, unwind, extab));
            }
        } else if leading_spare > 0 {
            // No unwind program precedes the first input/used thunk. Spare
            // slots there repeat that real descriptor, as GNU does for
            // zero-length code.
            leading_spare -= 1;
            spare -= 1;
            let (function, unwind, extab, _) = entries[leading];
            rows.push((function, unwind, extab));
        }
    }
    rows
}

/// The rows of a table with `slots` slots. `entries` are sorted, and equal
/// at equal functions. LLD's `sentinel` is the function of the last one.
pub(crate) fn choose(
    entries: &mut [Entry],
    slots: usize,
    merge: bool,
    sentinel: Option<u64>,
) -> Result<Vec<Row>, Misfit> {
    let (first, mut kept) = mark(entries, merge);
    if kept > slots {
        return Err(Misfit::Outgrown);
    }
    if entries.len() < slots {
        return Err(Misfit::Unfilled);
    }
    // LLD reserves a terminal CANTUNWIND even if the previous description
    // is identical. Protect its slot before filling spare rows with
    // intermediate boundaries dropped by the merging walk.
    if kept < slots {
        let last = entries.len() - 1;
        let (function, unwind, extab, required) = entries[last];
        if sentinel == Some(function) && unwind == EXIDX_CANTUNWIND && extab.is_none() && !required {
            entries[last].3 = true;
            kept += 1;
        }
    }
    Ok(select(entries, first, slots, kept))
}

/// The offsets of the slots in the parts of the table that `ranges` (offset,
/// size) lists.
pub(crate) fn slots(ranges: &[(u64, u64)]) -> Vec<usize> {
    let mut offsets = Vec::new();
    for &(start, size) in ranges {
        for slot in 0..size as usize / 8 {
            offsets.push(start as usize + slot * 8);
        }
    }
    offsets
}

/// The function and the two words of a row at address `at`, unless a PREL31
/// field cannot reach what it names.
fn encode((function, unwind, extab): Row, at: u64) -> Option<(u64, u32, u32)> {
    // The row can be a little farther from its code than the table's start
    // is. Code before the lowest address it can name has no row then,
    // which also says that nothing unwinds through it.
    let function = if unwind == EXIDX_CANTUNWIND { bald_elf_arm::encode::in_reach(function, at) } else { function };
    if !in_prel31(function, at) {
        return None;
    }
    let first = (function.wrapping_sub(at) as u32) & 0x7fff_ffff;
    let second = match extab {
        Some(extab) => {
            if !in_prel31(extab, at + 4) {
                return None;
            }
            (extab.wrapping_sub(at + 4) as u32) & 0x7fff_ffff
        }
        None => unwind,
    };
    Some((function, first, second))
}

/// Write each row into its slot of the table at address `addr`. Returns what
/// was written, or the address of a row that is out of range.
pub(crate) fn fill(table: &mut [u8], addr: u64, slots: &[usize], rows: &[Row], big: bool) -> Result<Written, u64> {
    let mut written = Vec::with_capacity(rows.len());
    for i in 0..rows.len() {
        let (offset, row) = (slots[i], rows[i]);
        let at = addr + offset as u64;
        let Some((function, first, second)) = encode(row, at) else {
            return Err(at);
        };
        store(&mut table[offset..offset + 8], first, second, big);
        written.push((function, at, row.1, row.2));
    }
    Ok(written)
}

/// Write both words of a row into its slot.
fn store(slot: &mut [u8], first: u32, second: u32, big: bool) {
    let bytes = |word: u32| if big { word.to_be_bytes() } else { word.to_le_bytes() };
    let (function, unwind) = slot.split_at_mut(4);
    function.copy_from_slice(&bytes(first));
    unwind.copy_from_slice(&bytes(second));
}
