#![forbid(clippy::pub_use)]
pub mod discarded;

use anyhow::{Context, Result};
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR64,
    IMAGE_REL_ARM64_ADDR64, IMAGE_REL_I386_DIR32, IMAGE_REL_I386_DIR32NB, IMAGE_REL_I386_REL32, IMAGE_REL_I386_SECREL,
    IMAGE_REL_I386_SECTION,
};
use bald_parallel_write::SharedMut;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_reloc::arm64_branch_bits;
use bald_pe_write_types::RelocationSite;

/// MSVC's 16-bit SECTION sentinel for absolute and synthetic header symbols.
pub fn absolute_section_number(count: usize, rtype: u16) -> Option<u16> {
    matches!(rtype, 10 | 13).then(|| (count as u16).wrapping_add(1))
}

pub fn target_section(
    target: bald_pe_write_plan::RelocTarget,
    prepared: &Prepared<'_>,
    machine: u16,
    rtype: u16,
) -> Result<(Option<u64>, Option<u16>)> {
    let synthetic = || {
        (!target.absolute() && bald_pe_write_reloc::section_relative(machine, rtype))
            .then(|| bald_pe_write_plan::section_at_rva(&prepared.outsecs, target.rva))
            .flatten()
    };
    // A definition at RVA 0 is a linker address with no chunk (ARM64EC's
    // `__arm64x_native_entrypoint`): lld-link takes it as absolute here.
    let Some(out) = target.out().filter(|_| target.rva != 0).or_else(synthetic) else {
        return Ok((None, absolute_section_number(prepared.order.len(), rtype)));
    };
    let out = prepared.canonical(out);
    // Code adds a thread-local's section offset to its thread's copy of the TLS
    // template, so it counts from the template even inside another section, as
    // with link.exe, which merges `.tls` into `.data` by itself. lld-link counts
    // from the merged section, and its code misses the variable.
    let tls = prepared.merged_tls.map(|tls| &prepared.outsecs[tls.index()]);
    let start = match tls.filter(|tls| target.rva.checked_sub(tls.rva).is_some_and(|offset| offset < tls.size)) {
        Some(tls) => tls.rva,
        None => prepared.outsecs[out.index()].rva,
    };
    // A script can name an address before the first section it places, such as
    // that of a section dropped as empty.
    if target.rva < start && !prepared.script_outputs.is_empty() {
        return Ok((None, absolute_section_number(prepared.order.len(), rtype)));
    }
    let offset = target.rva.checked_sub(start).context("relocation target precedes its PE section")?;
    let number = prepared.outsecs[out.index()].number();
    Ok((Some(offset), (number != 0).then_some(number)))
}

#[inline]
pub fn maybe_write_range_thunk(
    file: SharedMut<'_, u8>,
    prepared: &Prepared<'_>,
    location: RelocationSite,
    reloc_type: u16,
    site_rva: u64,
    target: bald_pe_write_plan::RelocTarget,
) -> Result<(u64, bool)> {
    // The relocation writer already checks direct branch ranges and applies
    // their addends. No routing work is needed when no veneers were reserved.
    let unrouted = Ok((target.rva, target.absolute()));
    let thunks = &prepared.arm64_range_thunks;
    // An ARM64EC image's x64 relocations share the branches' type numbers:
    // only a branch planning reserved a thunk for is routed there.
    if !prepared.arm64 && !(prepared.arm64ec && thunks.contains_key(&location)) || thunks.is_empty() {
        return unrouted;
    }
    match arm64_branch_bits(reloc_type) {
        // A thunk reserved for a branch to an absolute address (a symbol
        // /FORCE:UNRESOLVED leaves at zero) loads it whole.
        Some(_) if target.absolute() && thunks.contains_key(&location) => {
            let thunk = bald_pe_range_thunks::route_absolute(file, thunks, &prepared.outsecs, location, target.rva)?;
            Ok((thunk, false))
        }
        Some(_) if target.absolute() => unrouted,
        Some(bits) => {
            bald_pe_range_thunks::route(file, thunks, &prepared.outsecs, (location, bits), site_rva, target.rva)
                .map(|rva| (rva, false))
        }
        None => unrouted,
    }
}

/// The bytes a relocation can rewrite. Absolute 64-bit fields and i386
/// relocations can be protected exactly without freezing nearby bytes.
pub fn relocation_window(machine: u16, kind: u16, at: usize, len: usize) -> (usize, usize) {
    if matches!(
        (machine, kind),
        (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR64) | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR64)
    ) {
        return (at.min(len), at.saturating_add(8).min(len));
    }
    if machine == IMAGE_FILE_MACHINE_I386 {
        let width = match kind {
            IMAGE_REL_I386_DIR32 | IMAGE_REL_I386_DIR32NB | IMAGE_REL_I386_REL32 | IMAGE_REL_I386_SECREL => Some(4),
            IMAGE_REL_I386_SECTION => Some(2),
            _ => None,
        };
        if let Some(width) = width {
            return (at.min(len), at.saturating_add(width).min(len));
        }
    }
    (at.saturating_sub(8).min(len), at.saturating_add(16).min(len))
}
