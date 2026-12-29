//! GNU ld's PE header flags for a GNU-style (MinGW) link on x86, and the
//! compressed DWARF it reads.

use anyhow::{Context as _, Result};
use bald_args_pe::PeArgs;

/// Read the `.zdebug_*` sections gas and objcopy compress as the `.debug_*`
/// ones they hold, which relocations and other objects' sections apply to.
pub fn expand_dwarf<'link>(
    objects: &mut [bald_coff::CoffObject<'link>],
    storage: &'link bald_input_storage::LinkStorage,
) -> Result<()> {
    for object in objects {
        let (mut data, mut expanded) = (Vec::new(), Vec::new());
        for (index, section) in object.sections.iter().enumerate() {
            if section.characteristics & bald_coff_types::IMAGE_SCN_MEM_DISCARDABLE == 0 {
                continue;
            }
            let Some(name) = object.section_name_at(index).strip_prefix(b".zdebug_") else { continue };
            let compressed = object.section_data(section).strip_prefix(b"ZLIB").and_then(|raw| raw.split_first_chunk());
            let Some((&size, stream)) = compressed else { continue };
            let failed = || format!("{}: cannot decompress section {index}", object.name);
            let contents =
                bald_input_decompress::inflate(bald_elf_types::ELFCOMPRESS_ZLIB, u64::from_be_bytes(size), stream)
                    .with_context(failed)?;
            if data.is_empty() {
                data.extend_from_slice(object.data);
            }
            let start = data.len();
            data.extend_from_slice(b".debug_");
            data.extend_from_slice(name);
            let at = data.len();
            data.extend_from_slice(&contents);
            let contents = u32::try_from(at).with_context(failed)?..u32::try_from(data.len()).with_context(failed)?;
            expanded.push((index, start..at, contents));
        }
        if !expanded.is_empty() {
            object.replace_dwarf(storage.retain(data), expanded);
        }
    }
    Ok(())
}

/// The characteristics that GNU ld gives an x86 image: line numbers stripped, with the debug-stripped flag when the image
/// keeps no debug section (bfd's coffcode.h `!hasdebug`) and the local-symbols-stripped flag for `-s`. lld-link-style links
/// and ARM64, which only lld-based toolchains target, have none of them.
pub fn characteristics(
    pe_args: &PeArgs,
    machine: u16,
    objects: &[bald_coff::CoffObject<'_>],
    strip_all: bool,
    ld_lld: bool,
) -> u16 {
    use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_I386};
    if pe_args.lld_link || ld_lld || !matches!(machine, IMAGE_FILE_MACHINE_I386 | IMAGE_FILE_MACHINE_AMD64) {
        return 0;
    }
    let mut bits = 0x0004; // IMAGE_FILE_LINE_NUMS_STRIPPED
    if !has_debug_sections(objects) {
        bits |= 0x0200; // IMAGE_FILE_DEBUG_STRIPPED
    }
    if strip_all {
        bits |= 0x0008; // IMAGE_FILE_LOCAL_SYMS_STRIPPED
    }
    bits
}

/// Whether the image keeps a debug section, as bfd's SEC_DEBUGGING has it:
/// a nonempty `.debug*`, `.zdebug*` or `.stab*` section (stripping already
/// dropped the DWARF ones).
fn has_debug_sections(objects: &[bald_coff::CoffObject<'_>]) -> bool {
    objects.iter().any(|object| {
        object.sections.iter().enumerate().any(|(index, section)| {
            let name = object.section_name_at(index);
            section.size_of_raw_data != 0
                && if name.starts_with(b".debug") {
                    object.is_kept_dwarf(index)
                } else {
                    (name.starts_with(b".zdebug") || name.starts_with(b".stab")) && !object.is_droppable_section(index)
                }
        })
    })
}
