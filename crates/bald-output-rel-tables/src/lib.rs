use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::{Rela, put_reloc32};
use bald_elf_types::SHT_LLVM_CALL_GRAPH_PROFILE;
use bald_layout_merge_types::OutputSection;
use bald_output_rel_copy::{bounds::output_range, image::Image};
/// The representation advertised by the name, ELF header and relocation bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Encoding<'a> {
    Crel(&'a [u8]),
    Rel,
    Rela,
}

impl<'a> Encoding<'a> {
    #[inline]
    pub fn for_section(crel: &'a [Vec<u8>], index: usize, native_rel: bool, section_type: u32) -> Self {
        if let Some(bytes) = crel.get(index).filter(|bytes| !bytes.is_empty()) {
            Self::Crel(bytes)
        } else if native_rel || section_type == SHT_LLVM_CALL_GRAPH_PROFILE {
            Self::Rel
        } else {
            Self::Rela
        }
    }

    fn prefix(self) -> &'static [u8] {
        match self {
            Self::Crel(_) => b".crel",
            Self::Rel => b".rel",
            Self::Rela => b".rela",
        }
    }

    #[inline]
    pub fn section_type(self) -> u32 {
        match self {
            Self::Crel(_) => bald_elf_types::SHT_CREL,
            Self::Rel => bald_elf_types::SHT_REL,
            Self::Rela => bald_elf_types::SHT_RELA,
        }
    }
}

#[inline]
pub fn is_rel(native: bool, section: &OutputSection) -> bool {
    matches!(Encoding::for_section(&[], 0, native, section.sh_type), Encoding::Rel)
}
#[inline]
pub fn entry_size(native: u64, class32: bool, section: &OutputSection) -> u64 {
    if section.sh_type == SHT_LLVM_CALL_GRAPH_PROFILE { if class32 { 8 } else { 16 } } else { native }
}
pub fn write_relocations(
    out: &mut Image,
    offset: u64,
    records: &[Rela],
    section: &OutputSection,
    class32: bool,
    native_rel: bool,
    native_size: u64,
) -> Result<()> {
    let rel = is_rel(native_rel, section);
    let width = entry_size(native_size, class32, section) as usize;
    if class32 || rel {
        let mut bytes = vec![0; records.len() * width];
        for (record, bytes) in records.iter().zip(bytes.chunks_exact_mut(width)) {
            if class32 {
                put_reloc32(bytes, record, !rel)?;
            } else {
                Le::put_at::<u64>(bytes, 0, record.r_offset);
                bytes[8..].copy_from_slice(&record.r_info.to_le_bytes());
            }
        }
        let range = output_range(out.len(), offset, bytes.len(), "relocation table")?;
        out.copy::<true>(range, &bytes);
    } else {
        let bytes = bytemuck::cast_slice(records);
        let range = output_range(out.len(), offset, bytes.len(), "relocation table")?;
        out.copy::<true>(range, bytes);
    }
    Ok(())
}

fn name_offset(table: &[u8], what: &str) -> Result<u32> {
    u32::try_from(table.len()).map_err(|error| {
        bald_error::implementation::integer_context_message(error, format!("{what} offset exceeds u32"))
    })
}
pub struct SectionNames {
    pub table: Vec<u8>,
    pub contents: Vec<u32>,
    pub relocations: Vec<u32>,
    pub stack_note: u32,
    pub group: u32,
    pub symbols: u32,
    pub strings: u32,
    pub section_names: u32,
    pub extended_indices: u32,
}
pub fn build_section_names(
    outsecs: &[OutputSection],
    relocations: &[Vec<Rela>],
    rel: bool,
    needs_extended_indices: bool,
    crel: &[Vec<u8>],
) -> Result<SectionNames> {
    if relocations.len() != outsecs.len() {
        return Err(bald_error::implementation::message(format!(
            "relocatable section-name plan has {} sections but {} relocation lists",
            outsecs.len(),
            relocations.len()
        )));
    }
    let mut table = vec![0];
    let mut contents = Vec::with_capacity(outsecs.len());
    for section in outsecs {
        contents.push(name_offset(&table, "relocatable section name")?);
        table.extend_from_slice(&section.name);
        table.push(0);
    }
    let stack_note = name_offset(&table, "GNU-stack section name")?;
    table.extend_from_slice(b".note.GNU-stack\0");
    let group = name_offset(&table, "COMDAT group section name")?;
    table.extend_from_slice(b".group\0");
    let mut relocation_names = Vec::with_capacity(outsecs.len());
    for (index, section) in outsecs.iter().enumerate() {
        if relocations[index].is_empty() {
            relocation_names.push(0);
            continue;
        }
        relocation_names.push(name_offset(&table, "relocation section name")?);
        table.extend_from_slice(Encoding::for_section(crel, index, rel, section.sh_type).prefix());
        table.extend_from_slice(&section.name);
        table.push(0);
    }
    let symbols = name_offset(&table, "symbol-table section name")?;
    table.extend_from_slice(b".symtab\0");
    let strings = name_offset(&table, "string-table section name")?;
    table.extend_from_slice(b".strtab\0");
    let section_names = name_offset(&table, "section-name table name")?;
    table.extend_from_slice(b".shstrtab\0");
    let extended_indices = name_offset(&table, "extended-index section name")?;
    if needs_extended_indices {
        table.extend_from_slice(b".symtab_shndx\0");
    }
    Ok(SectionNames {
        table,
        contents,
        relocations: relocation_names,
        stack_note,
        group,
        symbols,
        strings,
        section_names,
        extended_indices,
    })
}

/// Encode a CREL stream with explicit addends and byte-scaled offsets.
pub fn encode_crel(records: &[Rela]) -> Vec<u8> {
    fn uleb(out: &mut Vec<u8>, mut value: u64) {
        loop {
            let byte = (value & 127) as u8;
            value >>= 7;
            out.push(byte | if value != 0 { 128 } else { 0 });
            if value == 0 {
                break;
            }
        }
    }
    fn sleb(out: &mut Vec<u8>, mut value: i64) {
        loop {
            let byte = (value & 127) as u8;
            value >>= 7;
            let done = (value == 0 && byte & 64 == 0) || (value == -1 && byte & 64 != 0);
            out.push(byte | if done { 0 } else { 128 });
            if done {
                break;
            }
        }
    }
    let mut bytes = Vec::new();
    uleb(&mut bytes, (records.len() as u64) * 8 + 4);
    let (mut offset, mut symbol, mut kind, mut addend) = (0u64, 0u32, 0u32, 0i64);
    for record in records {
        let delta = record.r_offset.wrapping_sub(offset);
        let flags = u8::from(record.sym() != symbol)
            | (u8::from(record.rtype() != kind) << 1)
            | (u8::from(record.r_addend != addend) << 2);
        bytes.push((((delta & 15) as u8) * 8) | flags | if delta >= 16 { 128 } else { 0 });
        if delta >= 16 {
            uleb(&mut bytes, delta >> 4);
        }
        if flags & 1 != 0 {
            sleb(&mut bytes, i64::from(record.sym().wrapping_sub(symbol) as i32));
        }
        if flags & 2 != 0 {
            sleb(&mut bytes, i64::from(record.rtype().wrapping_sub(kind) as i32));
        }
        if flags & 4 != 0 {
            sleb(&mut bytes, record.r_addend.wrapping_sub(addend));
        }
        (offset, symbol, kind, addend) = (record.r_offset, record.sym(), record.rtype(), record.r_addend);
    }
    bytes
}

#[cfg(test)]
mod tests {
    #[test]
    fn crel_round_trip_preserves_deltas_and_signed_addends() {
        let records = [
            bald_elf_abi::Rela { r_offset: 3, r_info: (9 << 32) | 4, r_addend: -17 },
            bald_elf_abi::Rela { r_offset: 0x12345, r_info: (2 << 32) | 1, r_addend: i64::MAX },
            bald_elf_abi::Rela { r_offset: 0x12349, r_info: (2 << 32) | 1, r_addend: i64::MIN },
        ];
        let bytes = super::encode_crel(&records);
        let decoded = bald_elf_crel::decode(&bytes).unwrap();
        for (a, b) in records.iter().zip(decoded) {
            assert_eq!((a.r_offset, a.r_info, a.r_addend), (b.r_offset, b.r_info, b.r_addend));
        }
    }
}

#[test]
fn empty_crel_uses_the_targets_native_representation() {
    use bald_elf_types::{SHT_CREL, SHT_LLVM_CALL_GRAPH_PROFILE, SHT_PROGBITS, SHT_REL, SHT_RELA};
    let bytes = [vec![], vec![5, 6, 7]];
    for (index, rel, section, encoding, prefix, kind) in [
        (0, true, SHT_PROGBITS, Encoding::Rel, b".rel".as_slice(), SHT_REL),
        (0, false, SHT_PROGBITS, Encoding::Rela, b".rela", SHT_RELA),
        (1, false, SHT_PROGBITS, Encoding::Crel(&bytes[1]), b".crel", SHT_CREL),
        (2, false, SHT_LLVM_CALL_GRAPH_PROFILE, Encoding::Rel, b".rel", SHT_REL),
    ] {
        let selected = Encoding::for_section(&bytes, index, rel, section);
        assert_eq!(selected, encoding);
        assert_eq!(selected.prefix(), prefix);
        assert_eq!(selected.section_type(), kind);
    }
}
