//! What still changes in sections and segments that have addresses, and the check that no two sections share one.
//! An ordinary link changes nothing here.
use anyhow::Result;
use bald_address_domains::{FileOffset, Lma};
use bald_elf_types::{Arch, SHF_ALLOC};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;
use bald_script_sections::Sections;

/// `--execute-only` for an image with headers of `execute_only` bytes, and the room that an incremental link leaves
/// (see [`bald_layout_unloaded::add_room`]). Returns the new end of the file's section data, given the old one.
pub fn make_room(
    execute_only: Option<u64>,
    (slack, unwind): (bool, bool),
    segments: &mut [Segment],
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    end: u64,
) -> u64 {
    if let Some(headers_size) = execute_only {
        bald_layout_segments::execute_only(segments, headers_size);
    }
    if slack || unwind { bald_layout_unloaded::add_room(slack, unwind, outsecs, order, end) } else { end }
}

/// Whether the image keeps its PT_PHDR, and its number of headers, for a table of `phnum` rows that ends at `table_end`.
/// Only a mapped table gets a PT_PHDR, unless it is `required`.
pub fn header_table(
    segments: &[Segment],
    (header, table_end): (u64, u64),
    (phdr, required): (bool, bool),
    phnum: u64,
) -> (bool, u64) {
    if phdr && !required && bald_layout_placement::header_segment(segments, header, table_end).is_none() {
        return (false, phnum - 1);
    }
    (phdr, phnum)
}

/// Check that every section fits in the address space and that no two share addresses. Gives the second failure
/// as text where relaxation may still part the sections. A script's `NOINHIBIT_EXEC` makes it a warning.
pub fn check_sections(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    (check, arch): (bool, Arch),
    kind: (bool, bool, bool),
    script: Option<&Sections>,
) -> Result<Option<String>> {
    if arch.is_32bit() {
        settle_elf32(outsecs, kind.0, script)?;
    } else {
        check_ranges(outsecs, kind.0)?;
    }
    if !check {
        return Ok(None);
    }
    match bald_layout_segments::check_overlaps(outsecs, order, kind, script) {
        Ok(()) => Ok(None),
        Err(error) => overlapping(error, diagnostics, arch, script),
    }
}

fn overlapping(
    error: anyhow::Error,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    arch: Arch,
    script: Option<&Sections>,
) -> Result<Option<String>> {
    if arch.relaxes_code() {
        return Ok(Some(error.to_string()));
    }
    if script.is_none_or(|script| !script.noinhibit_exec) {
        return Err(error);
    }
    diagnostics.warn(format_args!("{error}"));
    Ok(None)
}

fn check_ranges(outsecs: &[OutputSection], lld: bool) -> Result<()> {
    outsecs.iter().try_for_each(|section| check_range(section, lld))
}

fn check_range(section: &OutputSection, lld: bool) -> Result<()> {
    // GNU lets a section's last byte be the top of the address space.
    let last = if lld { section.size } else { section.size.saturating_sub(1) };
    anyhow::ensure!(
        section.flags & SHF_ALLOC == 0
            || section.addr.checked_add(last).is_some()
                && section.lma.checked_add(section.size.saturating_sub(1)).is_some(),
        "section {} address range overflows u64",
        String::from_utf8_lossy(&section.name)
    );
    Ok(())
}

/// Check a 32-bit image's ranges. Also wraps an empty 32-bit section that landed exactly at the end of the
/// address space (an orphan after a reset vector at 0xfffffff0) to 0, as
/// lld writes it; GNU ld drops it, which `drop_empty_sections` does later.
fn settle_elf32(outsecs: &mut [OutputSection], lld: bool, script: Option<&Sections>) -> Result<()> {
    for section in outsecs.iter_mut() {
        let allocated = section.flags & SHF_ALLOC != 0;
        if allocated && let Some(script) = script {
            // Only sign-extended 32-bit addresses fit in ELF32 (GNU ld PR 25784).
            let representable = |address: u64| matches!(address >> 32, 0 | 0xffff_ffff);
            anyhow::ensure!(
                section.size == 0 || representable(section.addr) && representable(section.lma.get()),
                "section {} address {:#x} exceeds the ELF32 address space",
                String::from_utf8_lossy(&section.name),
                if representable(section.addr) { section.lma.get() } else { section.addr }
            );
            section.lma = Lma::new(section.lma.get() & u64::from(u32::MAX));
            if !script.lld {
                section.addr &= u64::from(u32::MAX);
            }
        }
        if allocated && section.size == 0 {
            if section.addr == 1 << 32 {
                section.addr = 0;
            }
            // Empty orphans can align past the last load byte. They have no
            // physical extent; retain the target-width load-address spelling.
            section.lma = Lma::new(section.lma.get() & u64::from(u32::MAX));
        }
        check_range(section, lld)?;
        let end = section.addr.checked_add(section.size);
        anyhow::ensure!(
            section.size <= u64::from(u32::MAX)
                && section.offset <= FileOffset::new(u64::from(u32::MAX))
                && (!allocated
                    || section.addr <= u64::from(u32::MAX)
                        && section.lma <= Lma::new(u64::from(u32::MAX))
                        && end.is_some_and(|end| end <= 1 << 32)
                        && section.lma + section.size <= Lma::new(1 << 32)),
            "section {} exceeds the ELF32 address space",
            String::from_utf8_lossy(&section.name)
        );
    }
    Ok(())
}
