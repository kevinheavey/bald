#![forbid(unsafe_code)]

//! Small hand-encoded DWARF32 records, independent of the compiler and linker.
use bald_validate_elf::{Elf, Rela, Section, Symbol};
use bald_validate_frames::{Error, check};

// Each object contributes one 8-byte function after a two-byte prefix.
// The input PC field is relocated against the local section plus two.
const CIE: [u8; 24] = [20, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', 0, 1, 0x78, 16, 1, 0x1b, 0x0c, 7, 8, 0x90, 1, 0, 0];
const FDE: [u8; 20] = [16, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0x41, 0x0e, 0x10];

fn section<'a>(name: &'a [u8], addr: u64, data: &'a [u8]) -> Section<'a> {
    Section {
        name,
        kind: 1,
        flags: 2,
        addr,
        size: data.len() as u64,
        data,
        align: 4,
        entsize: 0,
        offset: 0,
        info: 0,
        link: 0,
    }
}

fn output<'a>(records: &'a [u8], header: Option<&'a [u8]>) -> Elf<'a> {
    let mut sections = vec![section(b".eh_frame", 0x2000, records)];
    if let Some(bytes) = header {
        sections.push(section(b".eh_frame_hdr", 0x1f00, bytes));
    }
    Elf { kind: 2, entry: 0, phoff: 0, sections, segments: vec![], relas: vec![], symbols: vec![] }
}

fn object(data: &[u8]) -> Elf<'_> {
    let mut obj = output(data, None);
    obj.kind = 1;
    obj.sections.push(Section { flags: 6, ..section(b".text.f", 0, &[0; 10]) });
    obj.relas.push(Rela { section: 0, offset: 32, kind: 2, symbol: 0, addend: 2 });
    obj.symbols.push(Symbol { name: b"", bind: 0, kind: 3, vis: 0, section: 1, value: 0, size: 0 });
    obj
}

fn records() -> Vec<u8> {
    // Two records sharing one CIE at 0x2000, describing code at 0x1002 and 0x1012.
    let mut bytes = [&CIE[..], &FDE, &FDE, &[0; 4]].concat();
    bytes[32..36].copy_from_slice(&(-0x101ei32).to_le_bytes());
    bytes[48] = 48;
    bytes[52..56].copy_from_slice(&(-0x1022i32).to_le_bytes());
    bytes
}

fn address(file: usize, section: usize) -> Option<u64> {
    assert_eq!(section, 1);
    Some(0x1000 + 16 * file as u64)
}

#[test]
fn shared_cie_preserves_every_field_and_instruction() {
    let input = [&CIE[..], &FDE].concat();
    let objects = [object(&input), object(&input)];
    let good = records();
    assert_eq!(check(&objects, &output(&good, None), address, false), Ok(2));
    for i in 0..good.len() {
        let mut changed = good.clone();
        changed[i] ^= 1;
        assert!(
            matches!(check(&objects, &output(&changed, None), address, false), Err(Error::Contradiction(_))),
            "byte {i}"
        );
    }
    for end in 0..64 {
        assert!(matches!(check(&objects, &output(&good[..end], None), address, false), Err(Error::Contradiction(_))));
    }
    let mut duplicate = good.clone();
    duplicate[52..56].copy_from_slice(&(-0x1032i32).to_le_bytes());
    assert!(matches!(check(&objects, &output(&duplicate, None), address, false), Err(Error::Contradiction(_))));
    let only_first = |file, idx| if file == 0 { address(file, idx) } else { None };
    assert_eq!(check(&objects, &output(&good[..44], None), only_first, false), Ok(1));
    assert!(matches!(check(&objects, &output(&good, None), only_first, false), Err(Error::Contradiction(_))));
}

#[test]
fn folded_sections_compare_frames_by_pc_and_reject_duplicate_pcs() {
    let mut input = [&CIE[..], &FDE, &FDE].concat();
    input[48] = 48; // The second FDE refers back to the same CIE.
    let mut objects = [object(&input), object(&input)];
    for obj in &mut objects {
        obj.sections[1] = Section { flags: 6, ..section(b".text.f", 0, &[0; 26]) };
        obj.relas.push(Rela { section: 0, offset: 52, kind: 2, symbol: 0, addend: 18 });
    }
    // The same two functions appear in opposite FDE order.
    objects[1].relas[0].addend = 18;
    objects[1].relas[1].addend = 2;
    let good = records();
    let image = output(&good, None);
    let shared = |_, idx| address(0, idx);
    assert_eq!(check(&objects, &image, shared, false), Ok(2));
    objects[1].relas[0].addend = 2;
    assert!(matches!(check(&objects, &image, shared, false), Err(Error::Unsupported(s)) if s.contains("duplicate PC")));
}

#[test]
fn a_fold_cannot_inherit_unwind_rules_from_only_one_member() {
    let input = [&CIE[..], &FDE].concat();
    let mut objects = [object(&input), object(&input)];
    let records = records();
    let image = output(&records[..44], None);
    let shared = |_, idx| address(0, idx);
    assert_eq!(check(&objects, &image, shared, false), Ok(1));
    objects[1].sections[0] = section(b".eh_frame", 0, &[]);
    objects[1].relas.clear();
    for _ in 0..2 {
        assert!(
            matches!(check(&objects,&image,shared,false),Err(Error::Contradiction(s)) if s.contains("folded functions disagree"))
        );
        objects.reverse();
    }
}

#[test]
fn retired_records_must_leave_the_search_table() {
    let input = [&CIE[..], &FDE].concat();
    let objects = [object(&input), object(&input)];
    let mut data = records();
    // First FDE retired, same code now described by a new FDE at 0x2040.
    data[36] = 0;
    data.truncate(64);
    data.extend(FDE);
    data.extend([0; 4]);
    data[68] = 68;
    data[72..76].copy_from_slice(&(-0x1046i32).to_le_bytes());
    let header = [0x3b031b01i32, 0xfc, 2, -0xefe, 0x140, -0xeee, 0x12c].map(i32::to_le_bytes).concat();
    let verify = |bytes: &[u8]| check(&objects, &output(&data, Some(bytes)), address, true);
    assert_eq!(verify(&header), Ok(2));
    let truncated = output(&data[..data.len() - 4], Some(&header));
    assert!(matches!(check(&objects, &truncated, address, true), Err(Error::Contradiction(_))));
    for i in 0..header.len() {
        let mut changed = header.clone();
        changed[i] ^= 1;
        assert!(matches!(verify(&changed), Err(Error::Contradiction(_))), "byte {i}");
    }
    let mut stale = header.clone();
    stale[16] = 0x18;
    assert!(matches!(verify(&stale), Err(Error::Contradiction(_))));
    let mut unsorted = header.clone();
    unsorted[12..].rotate_left(8);
    assert!(matches!(verify(&unsorted), Err(Error::Contradiction(_))));
    data[36] = 8;
    assert!(matches!(check(&objects, &output(&data, Some(&header)), address, true), Err(Error::Contradiction(_))));
}

#[test]
fn unsupported_or_unaccounted_input_relocations_never_pass() {
    let input = [&CIE[..], &FDE].concat();
    let data = records();
    let image = output(&data[..44], None);
    let verify = |obj| assert!(matches!(check(&[obj], &image, address, false), Err(Error::Unsupported(_))));
    for (kind, offset, addend) in [(1, 32, 2), (2, 33, 2), (2, 32, 3)] {
        let mut obj = object(&input);
        obj.relas[0] = Rela { kind, offset, addend, ..obj.relas[0] };
        verify(obj);
    }
    let mut extra = object(&input);
    extra.relas.push(Rela { offset: 40, ..extra.relas[0] });
    verify(extra);
    let mut unknown = input.clone();
    unknown[16] = 3;
    verify(object(&unknown));
}

#[test]
fn four_alignment_nops_can_be_trimmed_only_at_a_known_instruction_boundary() {
    let mut padded = [&CIE[..], &FDE, &[0; 4]].concat();
    padded[24] = 20;
    let mut compact = records()[..44].to_vec();
    let verify = |input: &[u8], image: &[u8]| check(&[object(input)], &output(image, None), address, false);
    assert_eq!(verify(&padded, &compact), Ok(1));

    // The full, non-padding bytes must still agree.
    compact[43] ^= 1;
    assert!(matches!(verify(&padded, &compact), Err(Error::Contradiction(_))));
    compact[43] ^= 1;
    padded[44] = 0x41;
    assert!(matches!(verify(&padded, &compact), Err(Error::Contradiction(_))));
    padded[44] = 0;

    // The first apparent padding byte is actually the operand of
    // DW_CFA_def_cfa_offset. Trimming all trailing zeros would lose it.
    padded[41..44].copy_from_slice(&[0, 0x41, 0x0e]);
    compact[41..44].copy_from_slice(&padded[41..44]);
    assert!(matches!(verify(&padded, &compact), Err(Error::Contradiction(_))));
}

#[test]
fn llvm_unwind_sections_require_the_same_fde_provenance() {
    let input = [&CIE[..], &FDE].concat();
    let mut objects = [object(&input), object(&input)];
    objects[0].sections[0].kind = 0x7000_0001;
    let mut good = records();
    assert_eq!(check(&objects, &output(&good, None), address, false), Ok(2));
    good[36] ^= 1;
    assert!(matches!(check(&objects, &output(&good, None), address, false), Err(Error::Contradiction(_))));
    objects[0].sections[0].kind += 1;
    assert!(matches!(check(&objects, &output(&records(), None), address, false), Err(Error::Unsupported(_))));
}

#[test]
fn the_signal_trampoline_marker_survives_translation() {
    let signal = [20, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', b'S', 0, 1, 0x78, 16, 1, 0x1b, 0, 0, 0, 0, 0, 0];
    let input = [&signal[..], &FDE].concat();
    let mut image = records()[..44].to_vec();
    let check_one = |out: &[u8]| check(&[object(&input)], &output(out, None), address, false);
    assert!(matches!(check_one(&image), Err(Error::Contradiction(_))));
    image[..24].copy_from_slice(&signal);
    assert_eq!(check_one(&image), Ok(1));
}

#[test]
fn edited_exception_tables_are_anchored_by_live_pcs_and_input_addends() {
    // Two Rust cleanup records in one table. The first FDE is retired
    // and still points at the previous table. Only its successor counts.
    let cie =
        [24, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'P', b'L', b'R', 0, 1, 0x78, 16, 7, 0x9b, 0, 0, 0, 0, 0x1b, 0x1b, 0, 0, 0];
    let fde = |pos: u8| [20, 0, 0, 0, pos + 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0];
    let input = [&cie[..], &fde(28), &fde(52)].concat();
    let mut obj = object(&input);
    let table = [0xff, 0xff, 1, 4, 0, 1, 3, 0].repeat(2);
    obj.sections.extend([
        section(b".gcc_except_table.f", 0, &table),
        Section { flags: 3, ..section(b".data.DW.ref.rust_eh_personality", 0, &[0; 8]) },
    ]);
    let local = obj.symbols[0];
    obj.symbols.extend([
        Symbol { section: 2, ..local },
        Symbol { name: b"DW.ref.rust_eh_personality", section: 3, bind: 2, kind: 1, vis: 2, size: 8, value: 0 },
        Symbol { name: b"rust_eh_personality", section: 0, bind: 1, kind: 0, ..local },
    ]);
    let rela = obj.relas[0];
    obj.relas = vec![
        Rela { offset: 19, symbol: 2, addend: 0, ..rela },
        Rela { offset: 36, ..rela },
        Rela { offset: 45, symbol: 1, addend: 0, ..rela },
        Rela { offset: 60, addend: 6, ..rela },
        Rela { offset: 69, symbol: 1, addend: 8, ..rela },
        Rela { section: 3, offset: 0, kind: 1, symbol: 3, addend: 0 },
    ];
    let mut data = [&cie[..], &fde(28), &fde(52), &fde(76), &[0; 4]].concat();
    data[40] = 0;
    for (field, addr) in
        [(19, 0x4000), (36, 0x1002), (45, 0x3800), (60, 0x1002), (69, 0x3000), (84, 0x1006), (93, 0x3008)]
    {
        data[field..field + 4].copy_from_slice(&(addr - 0x2000 - field as i32).to_le_bytes());
    }
    let hdr = [0x3b031b01i32, 0xfc, 2, -0xefe, 0x134, -0xefa, 0x14c].map(i32::to_le_bytes).concat();
    let anchors = |bytes: &[u8]| {
        bald_validate_frames::lsda_anchors(&obj, &output(bytes, Some(&hdr)), |i| (i == 1).then_some(0x1000))
    };
    let bases = anchors(&data).unwrap();
    assert_eq!(bases, std::collections::BTreeMap::from([(2, 0x3000)]));
    let verify = |bytes: &[u8]| {
        bald_validate_frames::check_resolved(
            std::slice::from_ref(&obj),
            &output(bytes, Some(&hdr)),
            |_, i| if i == 1 { Some(0x1000) } else { bases.get(&i).copied() },
            |_, _| Ok(0x4000),
            true,
            true,
        )
    };
    assert_eq!(verify(&data), Ok(2));
    for field in [40, 60, 64, 69, 93] {
        let mut bad = data.clone();
        bad[field] ^= 4;
        assert!(matches!(anchors(&bad), Err(Error::Contradiction(_))), "{field}");
    }
    // Both records agree on a base, but that base violates alignment.
    data[69] ^= 1;
    data[93] ^= 1;
    assert!(matches!(anchors(&data), Err(Error::Contradiction(_))));
}
