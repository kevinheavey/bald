//! Pointer slots an assembler fills through `.indirect_symbol`
//! (`__nl_symbol_ptr`, `__la_symbol_ptr`, `__thread_ptr`) are bound through
//! the LC_DYSYMTAB indirect table (section `reserved1` is the first slot's
//! index), with no relocation of their own. This synthesizes the
//! UNSIGNED/VANILLA relocations the rest of the pipeline expects.

use anyhow::{Context, Result, bail};
use bald_macho_read::read_at;
use bald_macho_types::{
    RelocationInfo, S_LAZY_SYMBOL_POINTERS, S_NON_LAZY_SYMBOL_POINTERS, S_THREAD_LOCAL_VARIABLE_POINTERS, SECTION_TYPE,
};

const INDIRECT_SYMBOL_LOCAL: u32 = 0x8000_0000;
const INDIRECT_SYMBOL_ABS: u32 = 0x4000_0000;

/// Whether a section's slots are named by the indirect symbol table.
pub fn has_indirect_slots(flags: u32) -> bool {
    matches!(
        flags & SECTION_TYPE,
        S_NON_LAZY_SYMBOL_POINTERS | S_LAZY_SYMBOL_POINTERS | S_THREAD_LOCAL_VARIABLE_POINTERS
    )
}

/// What is shared by an object's pointer sections.
pub struct Object<'a> {
    pub name: &'a str,
    pub data: &'a [u8],
    pub is32: bool,
    /// The indirect table's file offset and entry count, already bounds-checked.
    pub indirect: (u32, u32),
    pub symbol_count: usize,
    /// Every section's (address, size), for a local slot's target section.
    pub ranges: &'a [(u64, u64)],
}

/// One pointer section, its bytes already bounds-checked.
pub struct Section<'a> {
    pub name: &'a str,
    pub flags: u32,
    pub size: u64,
    pub offset: u32,
    pub reserved1: u32,
}

/// Add relocations for `section`'s slots that no explicit relocation covers.
///
/// A lazy pointer's own relocation, or its non-zero contents, only give its
/// initial value (the binding helper): the slot is bound to its indirect
/// symbol, so that relocation is dropped and the returned contents have the
/// slot zeroed (the initial value would read as the bind's addend).
/// `reloc_values`, if not empty, runs parallel to `relocs`.
pub fn synthesize(
    object: &Object<'_>,
    section: &Section<'_>,
    relocs: &mut Vec<RelocationInfo>,
    reloc_values: Option<&mut Vec<i32>>,
) -> Result<Option<Vec<u8>>> {
    let width = if object.is32 { 4 } else { 8 };
    if !section.size.is_multiple_of(width) {
        bail!("{}: pointer section {} is not a whole number of {width}-byte slots", object.name, section.name);
    }
    let Slots { mut added, superseded } = find_slots(object, section, width, relocs)?;
    if let Some(values) = reloc_values.filter(|values| !values.is_empty()) {
        let mut rows = relocs.iter();
        values.retain(|_| rows.next().is_none_or(|row| !superseded.contains(&row.r_address)));
        values.resize(values.len() + added.len(), 0);
    }
    if superseded.is_empty() {
        relocs.append(&mut added);
        return Ok(None);
    }
    relocs.retain(|row| !superseded.contains(&row.r_address));
    relocs.append(&mut added);
    let start = section.offset as usize;
    let mut bytes = object.data[start..start + section.size as usize].to_vec();
    for &offset in &superseded {
        bytes[offset as usize..][..width as usize].fill(0);
    }
    Ok(Some(bytes))
}

struct Slots {
    /// A relocation for each slot that needs one.
    added: Vec<RelocationInfo>,
    /// Where the lazy pointers are that have an initial value.
    superseded: Vec<i32>,
}

fn find_slots(object: &Object<'_>, section: &Section<'_>, width: u64, relocs: &[RelocationInfo]) -> Result<Slots> {
    let mut explicit: Vec<_> = relocs.iter().map(|r| r.r_address).collect();
    explicit.sort_unstable();
    let mut slots = Slots { added: Vec::new(), superseded: Vec::new() };
    for slot in 0..(section.size / width) as usize {
        let offset = i32::try_from(slot * width as usize).context("indirect pointer offset exceeds 2 GiB")?;
        let covered = explicit.binary_search(&offset).is_ok();
        let Some(info) = slot_relocation(object, section, width, slot, covered)? else { continue };
        slots.added.push(RelocationInfo { r_address: offset, r_info: info.0 });
        if info.1 {
            slots.superseded.push(offset);
        }
    }
    Ok(slots)
}

/// The second word of the relocation for a slot, if it needs one beside its
/// own (`covered`), and whether it replaces that or an initial value.
fn slot_relocation(
    object: &Object<'_>,
    section: &Section<'_>,
    width: u64,
    slot: usize,
    covered: bool,
) -> Result<Option<(u32, bool)>> {
    let lazy = section.flags & SECTION_TYPE == S_LAZY_SYMBOL_POINTERS;
    if covered && !lazy {
        return Ok(None);
    }
    let entry = listed_symbol(object, section, slot)?;
    let named = entry & (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS) == 0;
    if covered && !named {
        return Ok(None);
    }
    let at = section.offset as usize + slot * width as usize;
    let Some(info) = slot_target(object, entry, at)? else { return Ok(None) };
    let replaces = lazy && named && (covered || has_value(&object.data[at..], width as usize));
    Ok(Some((info, replaces)))
}

fn has_value(bytes: &[u8], width: usize) -> bool {
    bytes[..width].iter().any(|&byte| byte != 0)
}

/// The entry of the indirect symbol table for a slot of `section`.
fn listed_symbol(object: &Object<'_>, section: &Section<'_>, slot: usize) -> Result<u32> {
    let index = (section.reserved1 as usize).checked_add(slot).context("indirect symbol index overflows")?;
    if index >= object.indirect.1 as usize {
        return Err(out_of_range(object.name, "symbol index", index));
    }
    read_at::<u32>(object.data, object.indirect.0 as usize + index * 4, "indirect symbol")
}

/// The second word of the relocation for the slot at `at` in the file, if
/// it needs one.
fn slot_target(object: &Object<'_>, entry: u32, at: usize) -> Result<Option<u32>> {
    let length = if object.is32 { 2u32 } else { 3 };
    if entry & INDIRECT_SYMBOL_ABS != 0 {
        return Ok(None);
    }
    if entry & INDIRECT_SYMBOL_LOCAL == 0 {
        if entry as usize >= object.symbol_count || entry > 0x00ff_ffff {
            return Err(out_of_range(object.name, "symbol", entry as usize));
        }
        return Ok(Some((length << 25) | (1 << 27) | entry));
    }
    let value = if object.is32 {
        u64::from(read_at::<u32>(object.data, at, "indirect pointer")?)
    } else {
        read_at::<u64>(object.data, at, "indirect pointer")?
    };
    let section = object.ranges.iter().position(|&(start, size)| value >= start && value < start.saturating_add(size));
    let section = section
        .with_context(|| format!("{}: local indirect pointer {value:#x} is outside its sections", object.name))?;
    // The field for its number, which counts from one, has 24 bits.
    if section >= 0x00ff_ffff {
        return Err(out_of_range(object.name, "pointer to section", section));
    }
    Ok(Some((length << 25) | (section as u32 + 1)))
}

#[cold]
fn out_of_range(name: &str, what: &str, number: usize) -> anyhow::Error {
    anyhow::anyhow!("{name}: indirect {what} {number} out of range")
}
