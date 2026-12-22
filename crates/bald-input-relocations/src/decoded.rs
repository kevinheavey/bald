use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::Rela;
use bald_input_storage::LinkStorage;
use bald_reloc_records::{CompactRela, Relocations};
use std::num::NonZeroU32;
/// Successful compact decode initialized every compact row. A non-fitting row
/// falls back to a COMPLETE original decode, including all trailing validation.
pub(crate) fn retained<'link>(
    storage: &'link LinkStorage,
    table: bald_elf_crel::CrelTable<'_>,
) -> Result<(Relocations<'link>, u32)> {
    let compact = storage.with_arena(|arena| arena.slice_uninit::<CompactRela>(table.count()));
    if let bald_elf_crel::CompactDecode::Complete(decoded) = table.compact(compact)? {
        return Ok((Relocations::Compact(decoded.rows), decoded.maximum));
    }
    let full = storage.with_arena(|arena| arena.slice_uninit::<Rela>(table.count()));
    let decoded = table.full(full)?;
    Ok((Relocations::Full(decoded.rows), decoded.maximum))
}
/// ELF32 deltas wrap at 32 bits before widening to the internal records.
pub(crate) fn retained32<'link>(storage: &'link LinkStorage, bytes: &[u8]) -> Result<(Relocations<'link>, u32)> {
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
pub(crate) fn profile<'a>(storage: &'a LinkStorage, bytes: &[u8], symbols: NonZeroU32) -> Result<Relocations<'a>> {
    anyhow::ensure!(bytes.len().is_multiple_of(16), "truncated REL record");
    let records = storage.with_arena(|arena| arena.slice_zeroed::<Rela>(bytes.len() / 16));
    for (record, bytes) in records.iter_mut().zip(bytes.as_chunks::<16>().0) {
        *record = profile_row(bytes, symbols.get())?;
    }
    Ok(Relocations::Full(records))
}
pub(crate) fn profile_row(bytes: &[u8; 16], symbols: u32) -> Result<Rela> {
    let row = Rela {
        r_offset: Le::get_at::<u64>(bytes, 0),
        r_info: u64::from_le_bytes(bytes[8..].try_into().unwrap()),
        r_addend: 0,
    };
    anyhow::ensure!(row.sym() < symbols, "REL references symbol {} but table has {symbols}", row.sym());
    Ok(row)
}
pub(crate) fn implicit<'a>(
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
pub(crate) fn addends<'a>(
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
    let mut maximum = 0;
    for row in &mut rows {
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
            let mut value = [0; 8];
            value[..field.len()].copy_from_slice(field);
            let big = data.get(bald_elf_types::EI_TRANSCODED_MSB) == Some(&2) || data.get(5) == Some(&2);
            let instruction = machine == 183 && (263..=299).contains(&row.rtype());
            let raw = if big && !instruction {
                value.rotate_right(8 - field.len());
                u64::from_be_bytes(value)
            } else {
                u64::from_le_bytes(value)
            };
            row.r_addend = if machine == 183 {
                bald_reloc_wire::implicit::aarch64(row.rtype(), raw)
            } else {
                let value = ((raw << (64 - width * 8)) as i64) >> (64 - width * 8);
                if machine == 22 && matches!(row.rtype(), 17 | 19) { value << 1 } else { value }
            };
        }
    }
    Ok((Relocations::Full(storage.retain(rows).as_slice()), maximum))
}
#[cfg(test)]
mod tests {
    use super::retained;
    use crate::lazy::{LazyEncoding, LazyRelocations, ScratchRelocations};
    use bald_elf_abi::Rela;
    use bald_input_storage::LinkStorage;
    fn leb(bytes: &mut Vec<u8>, mut value: u64, signed: bool) {
        loop {
            let byte = (value & 127) as u8;
            value = if signed { ((value as i64) >> 7) as u64 } else { value >> 7 };
            let done = if signed {
                (value == 0 && byte & 64 == 0) || (value == u64::MAX && byte & 64 != 0)
            } else {
                value == 0
            };
            bytes.push(byte | if done { 0 } else { 128 });
            if done {
                break;
            }
        }
    }
    fn table(row: Rela) -> Vec<u8> {
        let mut bytes = vec![12]; // One record, addends, no offset scale.
        let delta = row.r_offset;
        let first = delta.wrapping_shl(3) | 7;
        if delta < 16 {
            bytes.push(first as u8);
        } else {
            bytes.push(first as u8 | 128);
            leb(&mut bytes, delta >> 4, false);
        }
        leb(&mut bytes, row.sym() as i32 as i64 as u64, true);
        leb(&mut bytes, row.rtype() as i32 as i64 as u64, true);
        leb(&mut bytes, row.r_addend as u64, true);
        bytes
    }
    fn fields(row: Rela) -> (u64, u64, i64) {
        (row.r_offset, row.r_info, row.r_addend)
    }
    #[test]
    fn elf32_crel_wraps_deltas_before_widening() {
        let storage = LinkStorage::new();
        let mut bytes = table(Rela { r_offset: 0xffff_fffc, r_info: (1 << 32) | 1, r_addend: i32::MAX as i64 });
        bytes[0] = 20; // Two explicit-addend records.
        bytes.push((8 << 3) | 4); // Offset wraps to four; signed addend wraps to MIN.
        leb(&mut bytes, 1, true);
        let (rows, maximum) = super::retained32(&storage, &bytes).unwrap();
        assert_eq!(maximum, 1);
        assert_eq!(fields(rows.at(1)), (4, (1 << 32) | 1, i32::MIN as i64));
    }
    #[test]
    fn profile_pairs_validate_records_and_symbol_indices() {
        let storage = LinkStorage::new();
        assert!(super::profile(&storage, &[0; 15], std::num::NonZeroU32::MIN).is_err());
        let mut bytes = [0; 32];
        bytes[28] = 1;
        assert!(super::profile(&storage, &bytes, std::num::NonZeroU32::MIN).is_err());
        let records = super::profile(&storage, &bytes, std::num::NonZeroU32::new(2).unwrap()).unwrap();
        assert_eq!(records.iter().map(|row| row.sym()).collect::<Vec<_>>(), [0, 1]);
    }
    #[test]
    fn eager_retained_and_scratch_use_exact_compact_or_full_storage() {
        for row in [
            Rela { r_offset: (1 << 22) - 1, r_info: (u64::from(u32::MAX) << 32) | 1023, r_addend: i32::MIN as i64 },
            Rela { r_offset: 1 << 22, r_info: 1, r_addend: 0 },
            Rela { r_offset: u64::MAX, r_info: u64::MAX, r_addend: i64::MIN },
            Rela { r_offset: 0, r_info: 1024, r_addend: 0 },
            Rela { r_offset: 0, r_info: 0, r_addend: i64::MAX },
            Rela { r_offset: 0, r_info: 0, r_addend: i32::MIN as i64 - 1 },
        ] {
            let storage = LinkStorage::new();
            let bytes = table(row);
            let expected_compact = bald_reloc_records::CompactRela::encode(row).is_some();
            let (view, maximum) = retained(&storage, bald_elf_crel::CrelTable::parse(&bytes).unwrap()).unwrap();
            assert_eq!(maximum, row.sym());
            assert_eq!(view.is_compact(), expected_compact);
            assert_eq!(view.storage_bytes(), if expected_compact { 12 } else { 24 });
            assert_eq!(fields(view.at(0)), fields(row));
            let lazy =
                LazyRelocations::new(&storage, 1, LazyEncoding::Crel(bald_elf_crel::CrelTable::parse(&bytes).unwrap()));
            for _ in 0..2 {
                let scratch = lazy.scratch().unwrap();
                assert_eq!(scratch.view().is_compact(), expected_compact);
                assert_eq!(fields(scratch.view().at(0)), fields(row));
                assert!(matches!(scratch, ScratchRelocations::Compact(_) | ScratchRelocations::Scratch(_)));
            }
            let kept = lazy.decoded().unwrap();
            assert_eq!(kept.is_compact(), expected_compact);
            assert_eq!(fields(kept.at(0)), fields(row));
            assert!(matches!(lazy.scratch().unwrap(), ScratchRelocations::Kept(rows) if std::ptr::eq(rows, kept)));
        }
    }
    #[test]
    fn wide_record_does_not_bypass_trailing_or_later_malformed_data() {
        let row = Rela { r_offset: 1 << 32, r_info: 0, r_addend: 0 };
        let mut trailing = table(row);
        trailing.push(0);
        let mut later = table(row);
        later[0] = 20; // Two records; the later symbol delta is truncated.
        later.extend_from_slice(&[1, 128]);
        for bytes in [&trailing, &later] {
            let storage = LinkStorage::new();
            assert!(retained(&storage, bald_elf_crel::CrelTable::parse(bytes).unwrap()).is_err());
            let lazy =
                LazyRelocations::new(&storage, 1, LazyEncoding::Crel(bald_elf_crel::CrelTable::parse(bytes).unwrap()));
            assert!(lazy.scratch().is_err());
            assert!(lazy.decoded().is_err());
            assert!(lazy.scratch().is_err());
        }
    }
    #[test]
    fn concurrent_first_retained_users_publish_one_stable_arena_view() {
        let storage = LinkStorage::new();
        let bytes = table(Rela { r_offset: 123, r_info: 42, r_addend: -8 });
        let lazy =
            LazyRelocations::new(&storage, 1, LazyEncoding::Crel(bald_elf_crel::CrelTable::parse(&bytes).unwrap()));
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        let rows = lazy.decoded().unwrap();
                        assert_eq!(fields(rows.at(0)), (123, 42, -8));
                        std::ptr::from_ref(rows) as usize
                    })
                })
                .collect();
            let addresses: Vec<_> = handles.into_iter().map(|handle| handle.join().unwrap()).collect();
            assert!(addresses.iter().all(|address| *address == addresses[0]));
        });
    }
}
