use bald_elf_types::Arch;
use bald_input_types::ObjectFile;
/// Build relocation errors out of line, only when the hot loop fails.
#[cold]
#[inline(never)]
pub fn reloc_err(obj: &ObjectFile, rtype: u32, sym_idx: usize, what: &str) -> anyhow::Error {
    let name = match Arch::from_machine(obj.e_machine) {
        Some(arch) => bald_elf_reloc_names::rtype_name(arch, rtype),
        None => format!("type {rtype}"),
    };
    anyhow::anyhow!("{}: relocation {} against `{}` {}", obj.name, name, obj.sym_display_name(sym_idx), what)
}

/// [`reloc_err`] about the relocation at `offset` in `section`.
#[cold]
#[inline(never)]
pub fn located_reloc_err(
    obj: &ObjectFile<'_>,
    (section, offset): (usize, u64),
    rtype: u32,
    sym_idx: usize,
    what: &str,
) -> anyhow::Error {
    bald_undefined_references::refused::Refused::at(obj, (section, offset), reloc_err(obj, rtype, sym_idx, what))
}

#[cold]
pub fn outside_section(obj: &ObjectFile<'_>, offset: u64, len: usize) -> anyhow::Error {
    anyhow::anyhow!("{}: relocation offset {offset:#x} is outside its {len}-byte section", obj.name)
}

#[cold]
pub fn bad_symbol(obj: &ObjectFile<'_>, symbol: usize) -> anyhow::Error {
    anyhow::anyhow!("{}: relocation references bad symbol index {symbol}", obj.name)
}
