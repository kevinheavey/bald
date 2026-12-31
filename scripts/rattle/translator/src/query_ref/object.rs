//! Compare the two closed lookup operations inside the very same
//! relocatable object. Equality of the text alone would miss a different
//! hash function, pointer or constant supplied by a relocation.
use crate::reports::digest_bytes;
use ::object::{
    Architecture, BinaryFormat, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
    SectionFlags, SectionKind, SymbolKind, elf,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

pub(super) fn compare(bytes: &[u8]) -> Result<Value> {
    let file = object::File::parse(bytes)?;
    ensure!(
        file.format() == BinaryFormat::Elf
            && file.architecture() == Architecture::X86_64
            && file.kind() == ObjectKind::Relocatable
            && file.is_little_endian(),
        "unsupported lookup object"
    );
    let entry = |name: &str| -> Result<_> {
        let mut matches = file.symbols().filter(|s| s.name().ok() == Some(name));
        let f = matches.next().context("missing lookup control")?;
        ensure!(
            matches.next().is_none()
                && f.is_global()
                && !f.is_weak()
                && f.kind() == SymbolKind::Text
                && f.address() == 0
                && f.size() > 0,
            "unexpected lookup symbol"
        );
        let section = file.section_by_index(f.section_index().context("missing lookup section")?)?;
        ensure!(
            section.size() == f.size()
                && section.kind() == SectionKind::Text
                && matches!(section.name()?, ".text.__bald_original" | ".text.__bald_borrowed")
                && matches!(section.flags(),SectionFlags::Elf{sh_flags} if sh_flags==u64::from(elf::SHF_ALLOC|elf::SHF_EXECINSTR)),
            "unexpected lookup section"
        );
        let mut edges = Vec::new();
        for (offset, r) in section.relocations() {
            let RelocationFlags::Elf { r_type } = r.flags() else {
                bail!("non-ELF lookup relocation");
            };
            let RelocationTarget::Symbol(target) = r.target() else {
                bail!("unnamed lookup relocation");
            };
            ensure!(
                matches!(r_type, elf::R_X86_64_GOTPCREL | elf::R_X86_64_PLT32 | elf::R_X86_64_PC32)
                    && !r.has_implicit_addend()
                    && r.size() == 32
                    && offset.checked_add(4).is_some_and(|end| end <= f.size()),
                "unsupported lookup relocation"
            );
            file.symbol_by_index(target)?;
            edges.push((offset, r_type, target.0, r.addend()));
        }
        Ok((section.data()?, edges))
    };
    let a = entry("__bald_original")?;
    let b = entry("__bald_borrowed")?;
    ensure!(a == b, "concrete Rust lookup instructions or relocation targets differ");
    Ok(json!({"code_bytes":a.0.len(),"code_sha256":digest_bytes(a.0),"relocations":a.1}))
}
