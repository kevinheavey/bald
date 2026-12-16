//! Retained relocations describe the already-applied GNU GOT32X rewrite.
use anyhow::Result;
use bald_elf_abi::Rela;
use bald_elf_i386::got32_use;
use bald_elf_types::STT_GNU_IFUNC;
use bald_input_types::{ObjectFile, SectionId, SymbolId};
use bald_reloc_scan::{GF_BASE_REL, GF_DYNAMIC, GF_IFUNC, GF_INTERPOSABLE, GF_RELAXABLE};

pub fn retained(
    object: &ObjectFile<'_>,
    section: SectionId,
    symbol: SymbolId,
    relocation: &Rela,
    (kind, offset, addend): (u32, u64, i64),
    (pic, suffix): (bool, bool),
    global: Option<u8>,
) -> Result<(u32, u64, i64)> {
    if global.is_some_and(|flags| flags & (GF_INTERPOSABLE | GF_RELAXABLE) == GF_INTERPOSABLE || flags & GF_IFUNC != 0)
        || object.symbols[symbol.index()].sym_type() == STT_GNU_IFUNC
    {
        return Ok((kind, offset, addend));
    }
    let relative = global.map_or_else(
        || !object.symbols[symbol.index()].is_abs() && !object.symbols[symbol.index()].is_undef(),
        |flags| flags & (GF_BASE_REL | GF_DYNAMIC) != 0,
    );
    let form = got32_use(object.section_bytes(section.index())?, relocation.r_offset, (pic, relative), kind, addend);
    Ok(form.retained((kind, offset, addend), suffix))
}
