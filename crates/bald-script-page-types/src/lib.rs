//! Resolve GNU TYPE page constants after inputs establish the target.
use anyhow::Result;
use bald_args_elf::ElfArgs;
use bald_dynamic::SharedObject;
use bald_elf_types::Arch;
use bald_input_types::FileRef;

#[inline]
pub fn resolve(elf: &ElfArgs, files: &[FileRef<'_>], dsos: &[SharedObject<'_>]) -> Result<Option<Box<ElfArgs>>> {
    if !elf.script.script_sections.as_ref().is_some_and(|script| script.has_deferred_types()) {
        return Ok(None);
    }
    resolve_inner(elf, files, dsos).map(Some)
}

#[cold]
#[inline(never)]
fn resolve_inner(elf: &ElfArgs, files: &[FileRef<'_>], dsos: &[SharedObject<'_>]) -> Result<Box<ElfArgs>> {
    let arch = files
        .iter()
        .find_map(|file| Arch::from_ident(file.e_machine, file.elf32, file.big_endian))
        .or_else(|| dsos.iter().find_map(|dso| Arch::from_ident(dso.e_machine, dso.elf32, dso.big_endian)))
        .or(elf.optimization.emulation)
        .unwrap_or(Arch::X86_64);
    let pages =
        bald_script_fill_eval::Pages { max: elf.layout.max_page_size, common: elf.linking.z_flags.common_page_size }
            .resolve(arch.default_max_page_size())
            .map_err(anyhow::Error::msg)?;
    let mut resolved = Box::new(elf.clone());
    let sections = std::sync::Arc::make_mut(resolved.script.script_sections.as_mut().unwrap());
    bald_script_fill_eval::resolve_types(sections, pages).map_err(|error| anyhow::anyhow!(error.to_string()))?;
    Ok(resolved)
}
