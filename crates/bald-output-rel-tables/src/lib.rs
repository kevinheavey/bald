use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::{Rela, put_reloc32};
use bald_elf_types::{Arch, RelocFormat, SHT_LLVM_CALL_GRAPH_PROFILE};
use bald_layout_merge_types::OutputSection;
use bald_output_rel_copy::{bounds::output_range, image::Image};
/// The representation advertised by the name, ELF header and relocation bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Encoding<'a> {
    Crel(&'a [u8]),
    Fixed(RelocFormat),
}

impl<'a> Encoding<'a> {
    #[inline]
    pub fn for_section(crel: &'a [Vec<u8>], index: usize, arch: Arch, section_type: u32) -> Self {
        if let Some(bytes) = crel.get(index).filter(|bytes| !bytes.is_empty()) {
            Self::Crel(bytes)
        } else if section_type == SHT_LLVM_CALL_GRAPH_PROFILE {
            // LLVM names symbols with REL records even on RELA targets.
            Self::Fixed(if arch.is_32bit() { RelocFormat::Rel32 } else { RelocFormat::Rel64 })
        } else {
            Self::Fixed(arch.reloc_format())
        }
    }

    fn prefix(self) -> &'static [u8] {
        match self {
            Self::Crel(_) => b".crel",
            Self::Fixed(RelocFormat::Rel32 | RelocFormat::Rel64) => b".rel",
            Self::Fixed(RelocFormat::Rela32 | RelocFormat::Rela64) => b".rela",
        }
    }

    #[inline]
    pub fn section_type(self) -> u32 {
        match self {
            Self::Crel(_) => bald_elf_types::SHT_CREL,
            Self::Fixed(RelocFormat::Rel32 | RelocFormat::Rel64) => bald_elf_types::SHT_REL,
            Self::Fixed(RelocFormat::Rela32 | RelocFormat::Rela64) => bald_elf_types::SHT_RELA,
        }
    }
}

pub fn write_relocations(
    par: &bald_par::Par,
    out: &mut Image,
    offset: u64,
    records: &[Rela],
    format: RelocFormat,
) -> Result<()> {
    let mut encoded;
    let bytes: &[u8] = match format {
        RelocFormat::Rela64 => bytemuck::cast_slice(records),
        RelocFormat::Rel64 => {
            encoded = vec![0; records.len() * format as usize];
            for (record, row) in records.iter().zip(encoded.as_chunks_mut::<{ RelocFormat::Rel64 as usize }>().0) {
                Le::put_at::<u64>(row, 0, record.r_offset);
                row[8..].copy_from_slice(&record.r_info.to_le_bytes());
            }
            &encoded
        }
        RelocFormat::Rel32 | RelocFormat::Rela32 => {
            let width = format as usize;
            encoded = vec![0; records.len() * width];
            for (record, row) in records.iter().zip(encoded.chunks_exact_mut(width)) {
                put_reloc32(row, record, format == RelocFormat::Rela32)?;
            }
            &encoded
        }
    };
    let range = output_range(out.len(), offset, bytes.len(), "relocation table")?;
    out.copy_relocations(par, range, bytes);
    Ok(())
}

fn name_offset(table: &[u8], what: &str) -> Result<u32> {
    u32::try_from(table.len()).map_err(|error| {
        bald_error::implementation::integer_context_message(error, format!("{what} offset exceeds u32"))
    })
}

pub struct OptionalSections {
    pub stack_note: bool,
    pub groups: bool,
    pub extended_indices: bool,
}

pub struct NameOffsets {
    pub content: u32,
    pub relocation: u32,
}

pub struct SectionNames {
    pub table: Vec<u8>,
    pub offsets: Vec<NameOffsets>,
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
    arch: Arch,
    optional: OptionalSections,
    crel: &[Vec<u8>],
) -> Result<SectionNames> {
    if relocations.len() != outsecs.len() {
        return Err(bald_error::implementation::message(format!(
            "relocatable section-name plan has {} sections but {} relocation lists",
            outsecs.len(),
            relocations.len()
        )));
    }
    // A partial link of split sections has tens of megabytes of names.
    let names: usize = (outsecs.iter().zip(relocations))
        .map(|(section, records)| section.name.len() + 1 + if records.is_empty() { 0 } else { ".crel".len() })
        .sum();
    let mut table = Vec::with_capacity(128 + names);
    table.push(0);
    let mut offsets = Vec::with_capacity(outsecs.len());
    for (index, (section, records)) in outsecs.iter().zip(relocations).enumerate() {
        // ELF permits sh_name to point inside a string. Each relocation name
        // ends with its target's name, so emit that suffix just once.
        let relocation = if records.is_empty() {
            0
        } else {
            let start = name_offset(&table, "relocation section name")?;
            table.extend_from_slice(Encoding::for_section(crel, index, arch, section.sh_type).prefix());
            start
        };
        let content = name_offset(&table, "relocatable section name")?;
        table.extend_from_slice(&section.name);
        table.push(0);
        offsets.push(NameOffsets { content, relocation });
    }
    let stack_note = name_offset(&table, "GNU-stack section name")?;
    if optional.stack_note {
        table.extend_from_slice(b".note.GNU-stack\0");
    }
    let group = name_offset(&table, "COMDAT group section name")?;
    if optional.groups {
        table.extend_from_slice(b".group\0");
    }
    let symbols = name_offset(&table, "symbol-table section name")?;
    table.extend_from_slice(b".symtab\0");
    let strings = name_offset(&table, "string-table section name")?;
    table.extend_from_slice(b".strtab\0");
    let section_names = name_offset(&table, "section-name table name")?;
    table.extend_from_slice(b".shstrtab\0");
    let extended_indices = name_offset(&table, "extended-index section name")?;
    if optional.extended_indices {
        table.extend_from_slice(b".symtab_shndx\0");
    }
    Ok(SectionNames { table, offsets, stack_note, group, symbols, strings, section_names, extended_indices })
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
    for (index, arch, section, encoding, prefix, kind, width) in [
        (0, Arch::X86, SHT_PROGBITS, Encoding::Fixed(RelocFormat::Rel32), b".rel".as_slice(), SHT_REL, 8),
        (0, Arch::Riscv32, SHT_PROGBITS, Encoding::Fixed(RelocFormat::Rela32), b".rela", SHT_RELA, 12),
        (0, Arch::X86_64, SHT_PROGBITS, Encoding::Fixed(RelocFormat::Rela64), b".rela", SHT_RELA, 24),
        (1, Arch::X86_64, SHT_PROGBITS, Encoding::Crel(&bytes[1]), b".crel", SHT_CREL, 1),
        (2, Arch::Riscv32Be, SHT_LLVM_CALL_GRAPH_PROFILE, Encoding::Fixed(RelocFormat::Rel32), b".rel", SHT_REL, 8),
        (2, Arch::Aarch64Be, SHT_LLVM_CALL_GRAPH_PROFILE, Encoding::Fixed(RelocFormat::Rel64), b".rel", SHT_REL, 16),
    ] {
        let selected = Encoding::for_section(&bytes, index, arch, section);
        assert_eq!(selected, encoding);
        assert_eq!(selected.prefix(), prefix);
        assert_eq!(selected.section_type(), kind);
        if let Encoding::Fixed(format) = selected {
            assert_eq!(format as usize, width);
        }
    }
}
