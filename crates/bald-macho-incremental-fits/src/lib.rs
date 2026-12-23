//! Whether a Mach-O link's objects leave room to lay out incrementally.

const IMAGE_BUDGET_MIB: u64 = 448;

/// Alignment, tables and the least room every section keeps.
const MARGIN: u64 = 64 << 20;

/// Estimate whether the image fits the incremental size budget with room
/// for incremental edits, and zero-filled data with its room stays within
/// reach of code. Arm64 branches can use caller-owned islands.
pub fn incremental_fits(objects: &[bald_macho_input::MachoObject<'_>], arm64: bool) -> bool {
    // Room for every function and the reserves past them, generously: the
    // ladder's, or on arm64 the tightest level's, which a layout falls back
    // to (each of an object's atoms, at most one per symbol and section,
    // keeps a sixteenth and 15 bytes more).
    let (mut ladder, mut tight, mut image) = (0u64, 0u64, 0u64);
    let mut zeros = 0u64;
    // The code reserve also keeps room for the largest function to move.
    let mut largest = 0u64;
    for object in objects {
        for common in object.symbols.iter().filter(|symbol| symbol.is_common()) {
            zeros = zeros.saturating_add(common.n_value);
        }
        let functions =
            (object.symbols.iter()).filter(|symbol| !symbol.is_stab() && symbol.is_defined_sect()).count() as u64;
        for (index, section) in object.sections.iter().enumerate() {
            // As `should_skip` in bald-macho-prepare: debug, bitcode and unwind input never reach the image.
            let dropped = (section.in_segment(bald_macho_types::Segment::Dwarf)
                || section.in_segment(bald_macho_types::Segment::Llvm)
                || section.in_segment(bald_macho_types::Segment::Ld))
                || section.is_section(bald_macho_types::SectionKind::CompactUnwind);
            let unwritten = dropped || matches!(section.flags & bald_macho_types::SECTION_TYPE, 0x1 | 0xc | 0x12);
            if section.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0 {
                ladder += bald_incremental_slots::incremental_slot_of(section.size);
                tight += section.size + section.size / 16 + 15;
                if arm64 {
                    let branches =
                        section.relocs.iter().filter(|r| r.r_type() == bald_macho_types::ARM64_RELOC_BRANCH26).count();
                    tight += branches as u64 * 12;
                }
                // Only a big section can hold a function that matters here.
                let atom = if section.size > 8 << 20 { largest_atom(object, index, section) } else { section.size };
                largest = largest.max(atom + atom / 16 + 15);
            } else if !unwritten {
                image += section.size + section.size / 8;
            } else if !dropped {
                zeros = zeros.saturating_add(section.size);
            }
        }
        (ladder, tight) = (ladder + functions * 48, tight + functions * 15);
    }
    let code = if arm64 { tight + (tight / 4).max(largest + largest / 8) + (1 << 20) } else { ladder + ladder / 8 };
    // An atom's slot adds an eighth, and the section keeps room for the
    // largest slot to move with an eighth more: at most 2.4 times the size.
    let zeros = zeros.saturating_add(zeros).saturating_add(zeros / 2);
    // RIP-relative references reach 2 GiB, ADRP's 4 GiB.
    let reach = if arm64 { 4u64 << 30 } else { 2 << 30 };
    code + image < IMAGE_BUDGET_MIB << 20 && zeros < reach - MARGIN - (code + image)
}

/// Whether an image of `sections` sections has room for the empty ones kept
/// for a patch's first static or constant, and for the stubs, pointers and
/// unwind sections to come: symbols can number 255.
pub fn empty_sections_fit(sections: usize) -> bool {
    sections + 20 <= usize::from(u8::MAX)
}

/// The largest atom of an object's code section: the whole section unless
/// symbols split it.
fn largest_atom(
    object: &bald_macho_input::MachoObject<'_>,
    index: usize,
    section: &bald_macho_input::MachoSection,
) -> u64 {
    if object.flags & bald_macho_types::MH_SUBSECTIONS_VIA_SYMBOLS == 0 {
        return section.size;
    }
    let mut starts: Vec<u64> = (object.symbols.iter())
        .filter(|symbol| {
            !symbol.is_stab()
                && symbol.is_defined_sect()
                && usize::from(symbol.n_sect) == index + 1
                && symbol.n_desc & bald_macho_types::N_ALT_ENTRY == 0
        })
        .map(|symbol| symbol.n_value.wrapping_sub(section.addr))
        .filter(|&offset| offset < section.size)
        .chain([0, section.size])
        .collect();
    starts.sort_unstable();
    starts.windows(2).map(|pair| pair[1] - pair[0]).max().unwrap_or(section.size)
}
