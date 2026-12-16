#![forbid(unsafe_code)]

use bald_validate_elf::parse;

// Assemble raw records by hand so the fixtures share no code with the ELF reader.
fn header(kind: u8) -> [u8; 64] {
    let mut bytes = [0; 64];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    bytes[16] = kind;
    bytes[18] = 62;
    bytes[20] = 1;
    bytes[52] = 64;
    bytes
}

const TEXT: usize = 128;
const NAMES: usize = 192;
const SYMBOLS: usize = 256;
const RELA: usize = 320;
const STR: usize = 392;
const SYM: usize = 456;
const FIELD: usize = 480;

fn object() -> Vec<u8> {
    let mut bytes = vec![0; FIELD + 24];
    bytes[..64].copy_from_slice(&header(1));
    bytes[40] = 64;
    bytes[58] = 64;
    bytes[60] = 5;
    bytes[62] = 2;
    let names = b"\0.text\0.strtab\0.symtab\0.rela.text\0\xfe\0";
    for (at, name, kind, offset, size) in [
        (TEXT, 1, 1, 384u64, 5),
        (NAMES, 7, 3, STR as u64, names.len() as u8),
        (SYMBOLS, 15, 2, SYM as u64 - 24, 48),
        (RELA, 23, 4, FIELD as u64, 24),
    ] {
        bytes[at] = name;
        bytes[at + 4] = kind;
        bytes[at + 24..at + 32].copy_from_slice(&offset.to_le_bytes());
        bytes[at + 32] = size;
        bytes[at + 48] = 1;
    }
    bytes[TEXT + 8] = 6;
    bytes[384] = 0xe8;
    bytes[STR..STR + names.len()].copy_from_slice(names);
    bytes[SYMBOLS + 40] = 2;
    bytes[SYMBOLS + 44] = 1;
    bytes[SYMBOLS + 56] = 24;
    bytes[SYM] = 34;
    bytes[SYM + 4] = 0x12;
    bytes[RELA + 40] = 3;
    bytes[RELA + 44] = 1;
    bytes[RELA + 56] = 24;
    bytes[FIELD] = 1;
    bytes[FIELD + 8] = 4;
    bytes[FIELD + 12] = 1;
    bytes[FIELD + 16..].copy_from_slice(&(-4i64).to_le_bytes());
    bytes
}

#[test]
fn reads_ordered_records_and_raw_names_from_an_unaligned_slice() {
    let mut bytes = vec![0];
    bytes.extend(object());
    let elf = parse(&bytes[1..]).unwrap();
    assert_eq!(elf.sections.len(), 5);
    assert_eq!(elf.sections[1].name, b".text");
    assert_eq!(elf.sections[1].data, &[0xe8, 0, 0, 0, 0]);
    assert_eq!(elf.symbols.len(), 2);
    assert_eq!(elf.symbols[1].name, b"\xfe");
    assert_eq!((elf.symbols[1].kind, elf.symbols[1].bind), (2, 1));
    let [row] = elf.relas.as_slice() else { panic!("expected one relocation") };
    assert_eq!((row.section, row.offset, row.symbol, row.kind, row.addend), (1, 1, 1, 4, -4));
}

#[test]
fn rejects_every_truncation_and_inconsistent_record_metadata() {
    let bytes = object();
    for end in 0..bytes.len() {
        assert!(parse(&bytes[..end]).is_err(), "accepted length {end}");
    }
    for (offset, value) in [
        (5, 2),
        (18, 3),
        (40, 0),
        (58, 63),
        (60, 0),
        (62, 1),
        (TEXT, 99),
        (TEXT + 24, 136),
        (TEXT + 31, 255),
        (STR + 35, 1),
        (SYMBOLS + 32, 47),
        (SYMBOLS + 40, 1),
        (SYMBOLS + 44, 2),
        (SYMBOLS + 56, 20),
        (SYM, 36),
        (SYM + 6, 5),
        (RELA + 32, 23),
        (RELA + 40, 2),
        (RELA + 44, 5),
        (RELA + 56, 16),
        (FIELD + 12, 2),
    ] {
        let mut damaged = bytes.clone();
        damaged[offset] = value;
        assert!(parse(&damaged).is_err(), "accepted modification at {offset}");
    }
}

#[test]
fn reads_a_sectionless_image_and_checks_the_advertised_load() {
    let mut bytes = [0; 120];
    bytes[..64].copy_from_slice(&header(2));
    bytes[32] = 64;
    bytes[54] = 56;
    bytes[56] = 1;
    bytes[64] = 1;
    bytes[68] = 5;
    bytes[96] = 120;
    bytes[104] = 121;
    let elf = parse(&bytes).unwrap();
    assert!(elf.sections.is_empty());
    assert_eq!((elf.segments[0].filesz, elf.segments[0].memsz), (120, 121));
    for (at, value) in [(32, 0), (54, 48), (56, 2), (96, 121), (104, 119), (112, 3)] {
        let mut damaged = bytes;
        damaged[at] = value;
        assert!(parse(&damaged).is_err(), "accepted modification at {at}");
    }
}

#[test]
fn separate_pie_records_from_static_relocation_obligations() {
    use bald_validate_elf::parse_pie;
    let mut bytes = object();
    assert!(parse_pie(&bytes).is_err());
    assert_eq!(parse(&bytes).unwrap().sections[4].entsize, 24);
    bytes[16] = 3;
    assert!(parse(&bytes).is_err());
    for (kind, width) in [(4, 24), (11, 24), (19, 8)] {
        bytes[RELA + 4] = kind;
        bytes[RELA + 56] = width;
        let image = parse_pie(&bytes).unwrap();
        assert_eq!(image.sections[4].data, &bytes[FIELD..]);
        assert!(image.relas.is_empty());
        bytes[RELA + 56] -= 1;
        assert!(parse_pie(&bytes).is_err());
        bytes[RELA + 56] = width;
        bytes[RELA + 32] = 23;
        assert!(parse_pie(&bytes).is_err());
        bytes[RELA + 32] = 24;
    }
}

#[test]
fn static_cross_targets_require_their_machine_class_and_abi() {
    use bald_validate_elf::{parse_aarch64, parse_riscv64};
    use object::elf;
    for (machine, op, kind) in
        [(elf::EM_AARCH64, 0x9400_0000u32, elf::R_AARCH64_CALL26), (elf::EM_RISCV, 0x0000_00ef, elf::R_RISCV_JAL)]
    {
        let mut bytes = object();
        bytes[18..20].copy_from_slice(&machine.to_le_bytes());
        bytes[TEXT + 32] = 4;
        bytes[384..388].copy_from_slice(&op.to_le_bytes());
        bytes[FIELD] = 0;
        bytes[FIELD + 8..FIELD + 12].copy_from_slice(&kind.to_le_bytes());
        bytes[FIELD + 16..].fill(0);
        let riscv = machine == elf::EM_RISCV;
        let reader = if riscv { parse_riscv64 } else { parse_aarch64 };
        let parsed = reader(&bytes).unwrap();
        assert_eq!(parsed.relas[0].kind, kind);
        assert!(parse(&bytes).is_err());
        assert_eq!(parse_aarch64(&bytes).is_err(), riscv);
        assert_eq!(parse_riscv64(&bytes).is_ok(), riscv);
        for end in 0..bytes.len() {
            assert!(reader(&bytes[..end]).is_err(), "accepted {machine} prefix {end}");
        }
        for (offset, value) in [
            (4, 1),
            (5, 2),
            (7, 3),
            (8, 1),
            (48, 4),
            (51, 0x80),
            (TEXT + 31, 0xff),
            (RELA + 40, 2),
            (RELA + 44, 5),
            (SYM + 6, 5),
            (FIELD + 15, 0xff),
        ] {
            let mut bad = bytes.clone();
            bad[offset] = value;
            assert!(reader(&bad).is_err(), "{machine} at {offset}");
        }
        bytes[48] = 1;
        assert_eq!(reader(&bytes).is_ok(), riscv, "RVC flag");
    }
}

#[test]
fn load_congruence_and_exclusive_end_at_every_alignment() {
    let mut bytes = [0; 120];
    bytes[..64].copy_from_slice(&header(2));
    bytes[32] = 64;
    bytes[54] = 56;
    bytes[56] = 1;
    bytes[64] = 1;
    bytes[72] = 1;
    bytes[96] = 1;
    for align in [0, 3, u64::MAX].into_iter().chain((0..64).map(|bit| 1u64 << bit)) {
        bytes[112..].copy_from_slice(&align.to_le_bytes());
        for addr in [0, 1, 2, (1 << 63) + 1, u64::MAX - 1, u64::MAX] {
            bytes[80..88].copy_from_slice(&addr.to_le_bytes());
            for size in [1, 2, u64::MAX - 1, u64::MAX] {
                bytes[104..112].copy_from_slice(&size.to_le_bytes());
                let aligned = align == 0 || (align.count_ones() == 1 && (addr ^ 1) & (align - 1) == 0);
                let fits = u128::from(addr) + u128::from(size) <= u128::from(u64::MAX);
                assert_eq!(parse(&bytes).is_ok(), aligned && fits, "align={align} addr={addr} size={size}");
            }
        }
    }
}

#[test]
fn file_backed_table_lengths_are_bounded_before_allocation() {
    use bald_validate_elf::ReadError::Malformed;
    for at in [TEXT, SYMBOLS, RELA] {
        let mut bytes = object();
        bytes[at + 32..at + 40].copy_from_slice(&(u64::MAX - 15).to_le_bytes());
        assert!(matches!(parse(&bytes), Err(Malformed(e)) if e.contains("exceeds the file")));
    }
    // A NOBITS payload has no file cost. Only its address range must fit.
    let mut bytes = object();
    bytes[TEXT + 4] = 8;
    bytes[TEXT + 32..TEXT + 40].fill(0xff);
    assert!(parse(&bytes).unwrap().sections[1].data.is_empty());
    bytes[TEXT + 16] = 1;
    assert!(matches!(parse(&bytes), Err(Malformed(e)) if e == "invalid section 1 metadata"));
}

#[test]
fn rela_tables_cannot_reuse_any_part_of_a_record() {
    use bald_validate_elf::ReadError::Malformed;
    let mut bytes = object();
    bytes.extend_from_within(FIELD..);
    let table = bytes.len();
    bytes.extend_from_within(64..384);
    bytes.extend_from_within(RELA..RELA + 64);
    bytes[40..48].copy_from_slice(&(table as u64).to_le_bytes());
    bytes[60] = 6;
    let offset = table + 5 * 64 + 24;
    for overlap in 0..=24 {
        bytes[offset..offset + 8].copy_from_slice(&((FIELD + 24 - overlap) as u64).to_le_bytes());
        if overlap == 0 {
            assert_eq!(parse(&bytes).unwrap().relas.len(), 2);
        } else {
            assert!(matches!(parse(&bytes), Err(Malformed(e)) if e == "overlapping ELF file records"));
        }
    }
}

#[test]
fn extended_symbol_and_string_indices_require_their_escape_records() {
    // A real section can have the same numeric index as SHN_ABS.
    let mut bytes = object();
    const CODE: u32 = 0xfff1;
    const STRINGS: u32 = 0xffff;
    const COUNT: u64 = 0x10000;
    let side = bytes.len();
    bytes.extend_from_slice(&0u32.to_le_bytes());
    bytes.extend_from_slice(&CODE.to_le_bytes());
    let table = bytes.len();
    let at = |index: u32| table + index as usize * 64;
    bytes.resize(at(COUNT as u32), 0);
    bytes[40..48].copy_from_slice(&(table as u64).to_le_bytes());
    bytes[60..64].copy_from_slice(&[0, 0, 255, 255]);
    bytes[table + 32..table + 40].copy_from_slice(&COUNT.to_le_bytes());
    bytes[table + 40..table + 44].copy_from_slice(&STRINGS.to_le_bytes());
    bytes.copy_within(TEXT..TEXT + 64, at(CODE));
    bytes.copy_within(NAMES..NAMES + 64, at(STRINGS));
    bytes.copy_within(SYMBOLS..RELA + 64, at(3));
    bytes[at(3) + 40..at(3) + 44].copy_from_slice(&STRINGS.to_le_bytes());
    bytes[at(4) + 44..at(4) + 48].copy_from_slice(&CODE.to_le_bytes());
    bytes[SYM + 6..SYM + 8].fill(255);
    bytes[at(5) + 4] = 18;
    bytes[at(5) + 24..at(5) + 32].copy_from_slice(&(side as u64).to_le_bytes());
    for (field, value) in [(32, 8), (40, 3), (48, 4), (56, 4)] {
        bytes[at(5) + field] = value;
    }
    let parsed = parse(&bytes).unwrap();
    assert_eq!(parsed.sections.len(), COUNT as usize);
    assert_eq!(parsed.symbols[1].section, CODE as usize);
    assert_eq!(parsed.sections[CODE as usize].name, b".text");
    assert_eq!(parsed.relas[0].section, CODE as usize);
    assert!(parsed.sections[0].data.is_empty());
    assert_eq!((parsed.sections[0].size, parsed.sections[0].link), (0, 0));
    for (offset, value) in [
        (table + 4, 1),
        (table + 40, 0),
        (at(5) + 4, 0),
        (at(5) + 32, 4),
        (at(5) + 40, 4),
        (at(5) + 56, 8),
        (side, 1),
        (side + 6, 1),
        (side + 5, 0),
        (SYM + 6, 1),
        (SYM + 4, 4),
        (16, 2),
    ] {
        let previous = std::mem::replace(&mut bytes[offset], value);
        assert!(parse(&bytes).is_err(), "accepted mutation at {offset}");
        bytes[offset] = previous;
    }
    // Special definitions have no side entry. They are valid ELF but
    // outside the profile when ordinary section numbers can collide.
    bytes[side + 4..side + 8].fill(0);
    for special in [0xfff1u16, 0xfff2] {
        bytes[SYM + 6..SYM + 8].copy_from_slice(&special.to_le_bytes());
        assert!(matches!(parse(&bytes), Err(bald_validate_elf::ReadError::Unsupported(_))));
    }
    // An unreferenced local FILE label uses raw SHN_ABS. It must never
    // appear to define a symbol on the real section numbered 0xfff1.
    bytes[at(3) + 44] = 2;
    bytes[SYM + 4] = 4;
    bytes[SYM + 6..SYM + 8].copy_from_slice(&0xfff1u16.to_le_bytes());
    assert!(parse(&bytes).is_err(), "relocation targeting FILE");
    bytes[FIELD + 12] = 0;
    let parsed = parse(&bytes).unwrap();
    assert!(parsed.symbols[1].is_file());
    assert!(parsed.sections.get(parsed.symbols[1].section).is_none());
    bytes[at(3) + 44] = 1;
    bytes[SYM + 4] = 0x12;
    bytes[FIELD + 12] = 1;
    bytes[side + 4..side + 8].copy_from_slice(&CODE.to_le_bytes());
    bytes[SYM + 6..SYM + 8].fill(255);
    bytes.copy_within(at(5)..at(6), at(6));
    assert!(parse(&bytes).is_err());
}

#[test]
fn only_the_debug_companion_accepts_compressed_nonallocated_debug_sections() {
    let mut bytes = object();
    bytes[16] = 2;
    bytes[60] = 3;
    bytes[STR + 1..STR + 9].copy_from_slice(b".debug_x");
    bytes[STR + 9] = 0;
    bytes[TEXT + 8..TEXT + 16].copy_from_slice(&0x800u64.to_le_bytes());
    assert!(bald_validate_elf::parse_companion(&bytes).is_ok());
    assert!(parse(&bytes).is_err());
    assert!(bald_validate_elf::parse_dynamic_exec(&bytes).is_err());
    bytes[TEXT + 8] = 2;
    assert!(bald_validate_elf::parse_companion(&bytes).is_err());
}
