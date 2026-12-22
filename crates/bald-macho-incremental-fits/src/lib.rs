//! Whether a Mach-O link's objects leave room to lay out incrementally.

pub const IMAGE_BUDGET_MIB: u64 = 448;

/// Estimate whether the image fits the incremental size budget with room
/// for incremental edits. Arm64 branches can use caller-owned islands.
pub fn incremental_fits(objects: &[bald_macho_input::MachoObject<'_>], arm64: bool) -> bool {
    // Room for every function and the reserves past them, generously: the
    // ladder's, or on arm64 the tightest level's, which a layout falls back
    // to (each of an object's atoms, at most one per symbol and section,
    // keeps a sixteenth and 15 bytes more).
    let (mut ladder, mut tight, mut image) = (0u64, 0u64, 0u64);
    // The code reserve also keeps room for the largest function to move.
    let mut largest = 0u64;
    for object in objects {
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
            }
        }
        (ladder, tight) = (ladder + functions * 48, tight + functions * 15);
    }
    let code = if arm64 { tight + (tight / 4).max(largest + largest / 8) + (1 << 20) } else { ladder + ladder / 8 };
    code + image < IMAGE_BUDGET_MIB << 20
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
