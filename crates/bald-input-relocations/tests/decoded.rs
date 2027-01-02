use bald_elf_abi::Rela;
use bald_input_relocation_rows::retained;
use bald_input_relocations::lazy::{LazyEncoding, LazyRelocations, ScratchRelocations};
use bald_input_storage::LinkStorage;
fn leb(bytes: &mut Vec<u8>, mut value: u64, signed: bool) {
    loop {
        let byte = (value & 127) as u8;
        value = if signed { ((value as i64) >> 7) as u64 } else { value >> 7 };
        let done =
            if signed { (value == 0 && byte & 64 == 0) || (value == u64::MAX && byte & 64 != 0) } else { value == 0 };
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
    let (rows, maximum) = bald_input_relocation_rows::retained32(&storage, &bytes).unwrap();
    assert_eq!(maximum, 1);
    assert_eq!(fields(rows.at(1)), (4, (1 << 32) | 1, i32::MIN as i64));
}
#[test]
fn profile_pairs_validate_records_and_symbol_indices() {
    let storage = LinkStorage::new();
    assert!(bald_input_relocation_rows::profile(&storage, &[0; 15], std::num::NonZeroU32::MIN).is_err());
    let mut bytes = [0; 32];
    bytes[28] = 1;
    assert!(bald_input_relocation_rows::profile(&storage, &bytes, std::num::NonZeroU32::MIN).is_err());
    let records = bald_input_relocation_rows::profile(&storage, &bytes, std::num::NonZeroU32::new(2).unwrap()).unwrap();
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
        let (view, maximum, offset) = retained(&storage, bald_elf_crel::CrelTable::parse(&bytes).unwrap()).unwrap();
        assert_eq!((maximum, offset), (row.sym(), row.r_offset));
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
        assert!(matches!(lazy.scratch().unwrap(), ScratchRelocations::Kept(rows) if rows.same_storage(*kept)));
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
