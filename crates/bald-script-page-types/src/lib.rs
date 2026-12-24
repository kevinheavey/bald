//! Resolve the page constants that depend on the target after inputs establish it.
use anyhow::Result;
use bald_args_elf::ElfArgs;
use bald_dynamic::SharedObject;
use bald_elf_types::Arch;
use bald_input_types::FileRef;

/// What the script was parsed with: every target but a few has these pages.
const PARSED_COMMON: u64 = 0x1000;

#[inline]
pub fn resolve(elf: &ElfArgs, files: &[FileRef<'_>], dsos: &[SharedObject<'_>]) -> Result<Option<Box<ElfArgs>>> {
    let Some(script) = &elf.script.script_sections else { return Ok(None) };
    let arch = files
        .iter()
        .find_map(|file| Arch::from_ident(file.e_machine, file.elf32, file.big_endian))
        .or_else(|| dsos.iter().find_map(|dso| Arch::from_ident(dso.e_machine, dso.elf32, dso.big_endian)))
        .or(elf.optimization.emulation)
        .unwrap_or(Arch::X86_64);
    // `-z common-page-size` and LLD's unpaged layouts have set their own.
    let common = Some(bald_layout_control::default_common_page_size(arch)).filter(|&common| {
        common != PARSED_COMMON
            && elf.linking.z_flags.common_page_size.is_none()
            && script.common_page_size() == PARSED_COMMON
    });
    if common.is_none() && !script.has_deferred_types() {
        return Ok(None);
    }
    resolve_inner(elf, arch, common).map(Some)
}

#[cold]
#[inline(never)]
fn resolve_inner(elf: &ElfArgs, arch: Arch, common: Option<u64>) -> Result<Box<ElfArgs>> {
    let pages =
        bald_script_fill_eval::Pages { max: elf.layout.max_page_size, common: elf.linking.z_flags.common_page_size }
            .resolve(arch.default_max_page_size(), bald_layout_control::default_common_page_size(arch))
            .map_err(anyhow::Error::msg)?;
    let mut resolved = Box::new(elf.clone());
    let sections = std::sync::Arc::make_mut(resolved.script.script_sections.as_mut().unwrap());
    if common.is_some() {
        sections.set_common_page_size(pages.common);
    }
    bald_script_fill_eval::resolve_types(sections, pages).map_err(|error| anyhow::anyhow!(error.to_string()))?;
    Ok(resolved)
}
