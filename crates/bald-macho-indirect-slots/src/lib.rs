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
    let Object { name, data, is32, indirect: (indirect_off, indirect_count), symbol_count, ranges } = *object;
    let (width, length) = if is32 { (4u64, 2u32) } else { (8, 3) };
    if !section.size.is_multiple_of(width) {
        bail!("{name}: pointer section {} is not a whole number of {width}-byte slots", section.name);
    }
    let mut explicit: Vec<_> = relocs.iter().map(|r| r.r_address).collect();
    explicit.sort_unstable();
    let lazy = section.flags & SECTION_TYPE == S_LAZY_SYMBOL_POINTERS;
    let explicit_count = relocs.len();
    let mut superseded = Vec::new();
    for slot in 0..(section.size / width) as usize {
        let at = section.offset as usize + slot * width as usize;
        let offset = i32::try_from(slot * width as usize).context("indirect pointer offset exceeds 2 GiB")?;
        let covered = explicit.binary_search(&offset).is_ok();
        if covered && !lazy {
            continue;
        }
        let index = (section.reserved1 as usize).checked_add(slot).context("indirect symbol index overflows")?;
        if index >= indirect_count as usize {
            bail!("{name}: indirect symbol index {index} out of range");
        }
        let symbolnum = read_at::<u32>(data, indirect_off as usize + index * 4, "indirect symbol")?;
        let named = symbolnum & (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS) == 0;
        if covered && !named {
            continue;
        }
        if lazy && named && (covered || data[at..][..width as usize].iter().any(|&byte| byte != 0)) {
            superseded.push(offset);
        }
        let info = if symbolnum & INDIRECT_SYMBOL_ABS != 0 {
            continue;
        } else if symbolnum & INDIRECT_SYMBOL_LOCAL != 0 {
            let value = if is32 {
                u64::from(read_at::<u32>(data, at, "indirect pointer")?)
            } else {
                read_at::<u64>(data, at, "indirect pointer")?
            };
            let ordinal = ranges
                .iter()
                .position(|&(start, size)| value >= start && value < start.saturating_add(size))
                .with_context(|| format!("{name}: local indirect pointer {value:#x} is outside its sections"))?
                + 1;
            (length << 25) | u32::try_from(ordinal)?
        } else {
            if symbolnum as usize >= symbol_count || symbolnum > 0x00ff_ffff {
                bail!("{name}: indirect symbol {symbolnum} out of range");
            }
            (length << 25) | (1 << 27) | symbolnum
        };
        relocs.push(RelocationInfo { r_address: offset, r_info: info });
    }
    let values = reloc_values.filter(|values| !values.is_empty());
    if superseded.is_empty() {
        if let Some(values) = values {
            values.resize(relocs.len(), 0);
        }
        return Ok(None);
    }
    let keep: Vec<bool> =
        relocs.iter().enumerate().map(|(k, r)| k >= explicit_count || !superseded.contains(&r.r_address)).collect();
    if let Some(values) = values {
        values.resize(keep.len(), 0);
        let mut flags = keep.iter();
        values.retain(|_| *flags.next().unwrap());
    }
    let mut flags = keep.iter();
    relocs.retain(|_| *flags.next().unwrap());
    let start = section.offset as usize;
    let mut bytes = data[start..start + section.size as usize].to_vec();
    for &offset in &superseded {
        bytes[offset as usize..][..width as usize].fill(0);
    }
    Ok(Some(bytes))
}
