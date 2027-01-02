//! Decode ELF relocation rows, retaining compact and full-width tables in link storage.
pub mod short;
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::Rela;
use bald_elf_crel::CrelTable;
use bald_input_storage::LinkStorage;
use bald_reloc_records::{CompactRela, Relocations};
use std::num::NonZeroU32;
/// Successful compact decode initialized every compact row. A non-fitting row
/// falls back to a COMPLETE original decode, including all trailing validation.
pub fn retained<'link>(storage: &'link LinkStorage, table: CrelTable<'_>) -> Result<(Relocations<'link>, u32, u64)> {
    let compact = storage.with_arena(|arena| arena.slice_uninit::<CompactRela>(table.count()));
    if let bald_elf_crel::CompactDecode::Complete(decoded) = table.compact(compact)? {
        return Ok((Relocations::Compact(decoded.rows), decoded.maximum, decoded.largest_offset));
    }
    let full = storage.with_arena(|arena| arena.slice_uninit::<Rela>(table.count()));
    let decoded = table.full(full)?;
    Ok((Relocations::Full(decoded.rows), decoded.maximum, decoded.largest_offset))
}
/// ELF32 deltas wrap at 32 bits before widening to the internal records.
pub fn retained32<'link>(storage: &'link LinkStorage, bytes: &[u8]) -> Result<(Relocations<'link>, u32)> {
    let mut rows = bald_elf_crel::decode(bytes)?;
    let mut maximum = 0;
    for row in &mut rows {
        row.r_offset = u64::from(row.r_offset as u32);
        row.r_addend = i64::from(row.r_addend as i32);
        maximum = maximum.max(row.sym());
    }
    Ok((Relocations::Full(storage.retain(rows).as_slice()), maximum))
}
/// Profiles use REL symbol pairs even on ELF64 RELA targets. Keep a checked
/// normalized view for partial links; final ordering still reads the wire table.
pub fn profile<'a>(storage: &'a LinkStorage, bytes: &[u8], symbols: NonZeroU32) -> Result<Relocations<'a>> {
    anyhow::ensure!(bytes.len().is_multiple_of(16), "truncated REL record");
    let records = storage.with_arena(|arena| arena.slice_zeroed::<Rela>(bytes.len() / 16));
    for (record, bytes) in records.iter_mut().zip(bytes.as_chunks::<16>().0) {
        *record = profile_row(bytes, symbols.get())?;
    }
    Ok(Relocations::Full(records))
}
pub fn profile_row(bytes: &[u8; 16], symbols: u32) -> Result<Rela> {
    let row = Rela {
        r_offset: Le::get_at::<u64>(bytes, 0),
        r_info: u64::from_le_bytes(bytes[8..].try_into().unwrap()),
        r_addend: 0,
    };
    anyhow::ensure!(row.sym() < symbols, "REL references symbol {} but table has {symbols}", row.sym());
    Ok(row)
}
pub fn implicit<'a>(
    storage: &'a LinkStorage,
    data: &[u8],
    table: &bald_elf_abi::Shdr,
    target: &bald_elf_abi::Shdr,
    symbols: u32,
    machine: u16,
) -> Result<Relocations<'a>> {
    anyhow::ensure!(table.sh_entsize == 16, "invalid REL entry size");
    let bytes = bald_binary_read::slice_u64(data, table.sh_offset, table.sh_size)
        .ok_or_else(|| anyhow::anyhow!("REL table outside file"))?;
    anyhow::ensure!(bytes.len().is_multiple_of(16), "truncated REL record");
    let rows = bytes.as_chunks::<16>().0.iter().map(|b| profile_row(b, symbols)).collect::<Result<_>>()?;
    addends(storage, data, target, machine, false, rows).map(|(rows, _)| rows)
}
/// Both REL and CREL without the addend bit store A in the target.
pub fn addends<'a>(
    storage: &'a LinkStorage,
    data: &[u8],
    target: &bald_elf_abi::Shdr,
    machine: u16,
    lld: bool,
    mut rows: Vec<Rela>,
) -> Result<(Relocations<'a>, u32)> {
    // Only a row with a field needs the target's bytes.
    let mut contents = bald_binary_read::slice_u64(data, target.sh_offset, target.sh_size);
    let mut size = target.sh_size;
    if target.sh_flags & bald_elf_types::SHF_COMPRESSED != 0 && !rows.is_empty() {
        // Offsets and addends are those of the section's expanded bytes.
        let raw = contents.ok_or_else(|| anyhow::anyhow!("REL target outside file"))?;
        let (expanded, _) = bald_input_decompress::decompress_section(storage, raw, target, false, false, lld)?;
        (contents, size) = (Some(expanded), expanded.len() as u64);
    }
    let maximum = read_addends(&mut rows, data, contents, size, target, machine)?;
    Ok((Relocations::Full(storage.retain(rows).as_slice()), maximum))
}
/// Read the addends from the fields in the target's `contents`, and return the highest symbol.
#[inline(always)]
fn read_addends(
    rows: &mut [Rela],
    data: &[u8],
    contents: Option<&[u8]>,
    size: u64,
    target: &bald_elf_abi::Shdr,
    machine: u16,
) -> Result<u32> {
    let mut maximum = 0;
    for row in rows {
        maximum = maximum.max(row.sym());
        let (width, skip) = bald_reloc_wire::implicit::field(machine, row.rtype())?;
        anyhow::ensure!(
            row.r_offset <= size && width + skip <= size - row.r_offset,
            "REL field outside target section"
        );
        if width != 0 && target.sh_type != bald_elf_types::SHT_NOBITS {
            let start = usize::try_from(row.r_offset + skip)?;
            let field = contents
                .ok_or_else(|| anyhow::anyhow!("REL target outside file"))?
                .get(start..start + width as usize)
                .ok_or_else(|| anyhow::anyhow!("REL field outside section"))?;
            let big = data.get(bald_elf_types::EI_TRANSCODED_MSB) == Some(&2) || data.get(5) == Some(&2);
            row.r_addend = bald_reloc_wire::implicit::addend(machine, row.rtype(), field, big);
        }
    }
    Ok(maximum)
}
