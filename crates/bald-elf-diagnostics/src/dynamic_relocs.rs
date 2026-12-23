use anyhow::Result;
use bald_args_elf::ElfArgs;
use bald_elf_types::Arch;
use bald_layout_types::Layout;

/// Whether the places of dynamic relocations also hold their link-time values.
///
/// In an image with MTE-tagged globals Android's loader reads every RELATIVE
/// place as an offset to derive the pointer's tag from, so an address left
/// there would send it to unrelated or unmapped memory.
pub fn applied(elf: &ElfArgs, arch: Arch, layout: &Layout<'_>) -> Result<bool> {
    let requested = elf.layout.content.apply_dynamic_relocs;
    let tagged = layout.dynamic.info.as_ref().is_some_and(|info| info.layout.memtag_globals.is_some());
    if tagged && requested == Some(true) {
        return Err(bald_error::unsupported("--apply-dynamic-relocs cannot be used with MTE globals"));
    }
    let default = !matches!(arch, Arch::Riscv64 | Arch::Riscv64Be | Arch::Sparc64 | Arch::Amdgpu);
    Ok(!tagged && requested.unwrap_or(default))
}
