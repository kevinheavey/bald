//! What one object brings to `__unwind_info`, counted before any atom is
//! placed: upper bounds on its entries, and the personalities it names.
use bald_binary_read::endian::Endian;
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_core::Arch;
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_types::{
    RelocationInfo, S_ATTR_PURE_INSTRUCTIONS, S_ATTR_SOME_INSTRUCTIONS, SectionKind, UNWIND_ARM64_MODE_DWARF,
    UNWIND_MODE_MASK, UNWIND_X86_64_MODE_DWARF,
};

#[derive(Default)]
pub struct Scan {
    /// The most entries the object brings: one for each function, and one
    /// at its end.
    pub entries: usize,
    /// The most it brings where a function that fills its atom ends where
    /// the next atom starts, as an incremental image writes them. Such an
    /// end is an entry of its own only before an atom that does not start
    /// with a function, which counts it, or at the end of an output
    /// section, which the caller counts.
    pub slotted: usize,
    pub lsdas: usize,
    /// The personalities its live records name, first uses in order.
    pub personalities: Vec<(NameId, SymbolId)>,
}

/// Count object `object_id`, whose live atoms `live` has, all without it.
pub fn object(
    obj: &MachoObject<'_>,
    object_id: ObjectId,
    arch: Arch,
    live: Option<&bald_macho_live_state::LiveSections>,
    object_names: &ObjectNames,
) -> Scan {
    let mut scan = Scan::default();
    let is_live = |section| live.is_none_or(|live| live.get(AtomId::new(object_id, section)).unwrap_or(true));
    let (mut frames, mut dwarf, mut records, mut whole, mut atoms) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut pointer_symbols = bald_macho_input::PointerSymbols::default();
    for (index, sec) in obj.sections.iter().enumerate() {
        if sec.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS) != 0 {
            atoms += usize::from(is_live(InputSectionId::from_usize_unchecked(index)));
        }
        if sec.is_section(SectionKind::EhFrame) {
            frames += fde_count(obj.section_bytes(sec));
        }
        if !sec.is_section(SectionKind::CompactUnwind) {
            continue;
        }
        let bytes = obj.section_bytes(sec);
        let record_count = (sec.size / 32) as usize;
        // Each record's function relocation, the first in the list.
        let mut function = vec![None; record_count];
        for r in sec.relocs.iter().rev() {
            let at = r.r_address as u64;
            if at.is_multiple_of(32) && ((at / 32) as usize) < record_count {
                function[(at / 32) as usize] = Some(r);
            }
        }
        let mut live_records = vec![false; record_count];
        for (record, relocation) in function.into_iter().enumerate() {
            let at = record * 32;
            let target = relocation.and_then(|r| target(obj, r, read_u64_le(bytes, at).unwrap_or(0)));
            if target.is_some_and(|(section, _)| !is_live(section)) {
                continue;
            }
            live_records[record] = true;
            records += 1;
            let encoding = read_u32_le(bytes, at + 12).unwrap_or(0);
            dwarf += usize::from(is_dwarf(arch, encoding));
            let fills = |section: &MachoSection, address| {
                address == section.addr && read_u32_le(bytes, at + 8).map(u64::from) == Some(section.size)
            };
            whole += usize::from(target.is_some_and(|(section, address)| {
                obj.sections.get(section.index()).is_some_and(|section| fills(section, address))
            }));
        }
        for r in &sec.relocs {
            let within = (r.r_address as u64) % 32;
            let record = ((r.r_address as u64) / 32) as usize;
            if record >= record_count || !live_records[record] {
                continue;
            }
            if within == 24 {
                scan.lsdas += 1; // lsda field
            } else if within == 16
                && let Some(symbol_id) = pointer_symbols.find(obj, bytes, r)
            {
                // A personality defined in this object may be named
                // by section, by its address.
                let name = object_names.get(InputSymbolId::new(object_id, symbol_id));
                if !scan.personalities.iter().any(|&(known, _)| known == name) {
                    scan.personalities.push((name, symbol_id));
                }
            }
        }
    }
    // A function with only an FDE gets a DWARF-mode entry; each record in
    // that mode has an FDE of its own, which brings nothing more.
    let bare = 2 * frames.saturating_sub(dwarf);
    scan.entries = 2 * records + bare;
    scan.slotted = records + (records - whole) + atoms.saturating_sub(whole) + bare;
    scan
}

/// The atom a record's function field names, and the input address there.
fn target(obj: &MachoObject<'_>, r: &RelocationInfo, value: u64) -> Option<(InputSectionId, u64)> {
    if !r.is_extern() {
        return Some((InputSectionId::from_macho_ordinal(r.symbolnum())?, value));
    }
    let symbol = SymbolId::from_raw(r.symbolnum());
    let nlist = obj.symbols.get(symbol.index()).filter(|nlist| nlist.is_defined_sect())?;
    Some((*obj.sym_sect.get(symbol.index())?, nlist.n_value.wrapping_add(value)))
}

fn is_dwarf(arch: Arch, encoding: u32) -> bool {
    match arch {
        Arch::Arm64 => encoding & UNWIND_MODE_MASK == UNWIND_ARM64_MODE_DWARF,
        Arch::X86_64 => encoding & UNWIND_MODE_MASK == UNWIND_X86_64_MODE_DWARF,
        Arch::Arm => false,
    }
}

fn fde_count(bytes: &[u8]) -> usize {
    bald_eh_frame_read::records(bytes, Endian::Little)
        .map_while(Result::ok)
        .filter(|entry| matches!(entry, bald_eh_frame_read::Entry::Record(record) if record.is_fde()))
        .count()
}
