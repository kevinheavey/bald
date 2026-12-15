#![forbid(unsafe_code)]

use bald_validate_build_id::BuildId;
use bald_validate_elf::{Elf, ReadError, Section, Segment};

// Handwritten note surrounded by unrelated bytes in the file. The
// independently computed descriptors below include both sentinel regions.
fn image(hex: &str) -> Vec<u8> {
    let mut bytes = vec![0x55; 64];
    bytes.extend([4, 0, 0, 0, (hex.len() / 2) as u8, 0, 0, 0, 3, 0, 0, 0]);
    bytes.extend(b"GNU\0");
    bytes.extend((0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()));
    bytes.extend([0x3c; 70]);
    bytes
}

fn elf(bytes: &[u8]) -> Elf<'_> {
    let data = &bytes[64..bytes.len() - 70];
    let size = data.len() as u64;
    let section = Section {
        name: b".note.gnu.build-id",
        kind: 7,
        flags: 2,
        addr: 0x400040,
        offset: 64,
        size,
        align: 4,
        entsize: 0,
        link: 0,
        info: 0,
        data,
    };
    let segment = Segment { kind: 4, flags: 4, vaddr: 0x400040, offset: 64, filesz: size, memsz: size, align: 4 };
    Elf {
        kind: 2,
        entry: 0,
        phoff: 0,
        sections: vec![section],
        segments: vec![segment],
        symbols: vec![],
        relas: vec![],
    }
}

#[test]
fn known_descriptors_and_single_byte_mutations() {
    for (style, hex) in [
        ("sha1", "d70c07e5e43923194add3df59e018d374c1681ca"),
        ("tree", "d70c07e5e43923194add3df59e018d374c1681ca"),
        ("md5", "d1e86e90abda7e2a7a30ae1b4fb8cd09"),
        ("fast", "f585af809d2cb8d4"),
        ("sha256", "3871e2fdbd0ef9bd5dee48f84c0f55f9528f14d5f629e97b3196c1c07f39d7f8"),
        ("0xD70c07e5", "d70c07e5"),
    ] {
        let id = style.parse::<BuildId>().unwrap();
        let mut bytes = image(hex);
        id.check(&elf(&bytes), &bytes).unwrap();
        for index in 0..bytes.len() {
            // The eight-byte prefix can be unchanged after a payload
            // mutation. See the executable regression in bald-validate.
            if style == "fast" && !(64..bytes.len() - 70).contains(&index) {
                continue;
            }
            bytes[index] ^= 1;
            let result = id.check(&elf(&bytes), &bytes);
            if style.starts_with("0x") && !(64..bytes.len() - 70).contains(&index) {
                result.unwrap();
            } else {
                assert!(matches!(result, Err(ReadError::Malformed(_))), "{style} byte {index}");
            }
            bytes[index] ^= 1;
        }
    }
}

#[test]
fn omitted_duplicate_or_misaddressed_notes() {
    let bytes = image("11223344");
    let id = "0x11223344".parse::<BuildId>().unwrap();
    let mut absent = elf(&bytes);
    absent.sections.clear();
    absent.segments.clear();
    BuildId::default().check(&absent, &bytes).unwrap();
    assert!(BuildId::default().check(&elf(&bytes), &bytes).is_err());
    assert!(id.check(&absent, &bytes).is_err());
    for field in 0..17 {
        let mut file = elf(&bytes);
        let s = &mut file.sections[0];
        let p = &mut file.segments[0];
        match field {
            0 => s.kind = 1,
            1 => s.flags |= 1,
            2 => s.align = 1,
            3 => s.entsize = 1,
            4 => s.size += 4,
            5 => s.offset = u64::MAX - 3,
            6 => s.addr += 4,
            7 => p.kind = 0,
            8 => p.flags |= 2,
            9 => p.vaddr += 4,
            10 => p.offset += 4,
            11 => p.filesz -= 1,
            12 => p.memsz += 1,
            13 => p.align = 8,
            14 => file.segments.push(file.segments[0]),
            15 => file.sections.push(file.sections[0]),
            _ => file.sections.clear(),
        }
        assert!(id.check(&file, &bytes).is_err(), "mutation {field}");
    }
    for end in 0..84 {
        assert!(id.check(&elf(&bytes), &bytes[..end]).is_err());
    }
}

#[test]
fn unknown_or_ambiguous_styles_stay_out_of_scope() {
    for style in ["unknown", "0x", "0xab", "0x12:345678", "0x1234567", "0x123456+8", "0x123456é"] {
        assert!(style.parse::<BuildId>().is_err(), "{style}");
    }
}

#[test]
fn uuid_is_a_single_opaque_sixteen_byte_note() {
    let id = "uuid".parse::<BuildId>().unwrap();
    assert!(id.is_uuid());
    let mut bytes = image("123456789abcdef0123456789abcdef0");
    id.check(&elf(&bytes), &bytes).unwrap();
    bytes[80] ^= 1;
    id.check(&elf(&bytes), &bytes).unwrap();
    let mut duplicate = elf(&bytes);
    duplicate.sections.push(duplicate.sections[0]);
    assert!(id.check(&duplicate, &bytes).is_err());
    for n in [12, 20] {
        let bad = image(&"aa".repeat(n));
        assert!(id.check(&elf(&bad), &bad).is_err());
    }
    bytes[72] ^= 1;
    assert!(id.check(&elf(&bytes), &bytes).is_err());
}

#[test]
fn toolkit_timestamp_must_tightly_precede_the_build_id_in_a_shared_note() {
    let id = "0x11223344".parse::<BuildId>().unwrap();
    for mutation in 0..7 {
        let mut bytes = image("11223344");
        bytes[28..64].copy_from_slice(b"\x08\0\0\0\x0f\0\0\0\x01\0\0\0mzbldid\x0020260810081701\0\0");
        if mutation == 1 {
            bytes[50] = b'x';
        }
        if mutation == 2 {
            bytes[63] = 1;
        }
        let mut file = elf(&bytes);
        file.kind = 3;
        let p = &mut file.segments[0];
        p.offset -= 36;
        p.vaddr -= 36;
        p.memsz += 36;
        p.filesz += 36;
        file.sections.push(Section {
            name: b".note.moz.toolkit-build-id",
            offset: p.offset,
            addr: p.vaddr,
            size: 36,
            data: &bytes[28..64],
            ..file.sections[0]
        });
        match mutation {
            3 => p.filesz -= 1,
            4 => file.sections[1].addr -= 4,
            5 => file.sections.push(file.sections[1]),
            6 => file.kind = 2,
            _ => {}
        }
        let mut input = elf(&bytes);
        input.kind = 1;
        input.sections = vec![Section { addr: 0, ..file.sections[1] }];
        let check = |input: &Elf<'_>| id.check_link(std::slice::from_ref(input), &file, &bytes);
        assert_eq!(check(&input).is_ok(), mutation == 0);
        if mutation == 0 {
            assert!(id.check_link(&[], &file, &bytes).is_err());
            let mut other = bytes[28..64].to_vec();
            other[33] = b'2';
            input.sections[0].data = &other;
            assert!(check(&input).is_err());
            input.sections[0].data = &bytes[28..64];
            input.relas.push(bald_validate_elf::Rela { section: 0, offset: 20, kind: 1, symbol: 0, addend: 0 });
            assert!(check(&input).is_err());
        }
    }
}

#[test]
fn crashpad_note_requires_one_pc64_descriptor_between_abi_and_build_id() {
    use bald_validate_elf::{Rela, properties};
    let id = "0x11223344".parse::<BuildId>().unwrap();
    for mutation in 0..11 {
        let mut bytes = image("11223344");
        bytes[..32].fill(0);
        bytes[..16].copy_from_slice(b"\x04\0\0\0\x10\0\0\0\x01\0\0\0GNU\0");
        bytes[32..56].copy_from_slice(b"\x09\0\0\0\x08\0\0\0INFOCrashpad\0\0\0\0");
        bytes[56..64].fill(0);
        if mutation == 1 {
            bytes[47] ^= 1;
        }
        let mut file = elf(&bytes);
        file.kind = 3;
        let p = &mut file.segments[0];
        p.offset = 0;
        p.vaddr -= 64;
        p.memsz += 64;
        p.filesz += 64;
        let abi = Section {
            name: b".note.ABI-tag",
            offset: 0,
            addr: p.vaddr,
            size: 32,
            data: &bytes[..32],
            ..file.sections[0]
        };
        let crash = Section { name: properties::CRASHPAD, offset: 32, addr: p.vaddr + 32, data: &bytes[32..64], ..abi };
        file.sections.extend([abi, crash]);
        let note = *p;
        file.segments.extend([Segment { kind: 2, ..note }, Segment { kind: 3, ..note }]);
        let mut input = elf(&bytes);
        input.kind = 1;
        input.segments.clear();
        input.sections = vec![abi, crash];
        input.relas.push(Rela { section: 1, offset: 24, kind: 24, symbol: 1, addend: 0 });
        match mutation {
            2 => file.segments[0].memsz += 4,
            3 => file.sections[2].addr -= 4,
            4 => file.sections.push(crash),
            5 => file.sections[2].offset += 4,
            6 => input.relas[0].offset -= 1,
            7 => input.relas[0].kind = 1,
            8 => input.relas.clear(),
            9 => input.sections.push(crash),
            10 => file.sections[2].flags |= 1,
            _ => {}
        }
        let objects = [input];
        assert_eq!(id.check_link(&objects, &file, &bytes).is_ok(), mutation == 0, "mutation {mutation}");
        if mutation == 0 {
            properties::check_with_driver(&objects, &file, true).unwrap();
            assert!(properties::check_with_driver(&objects, &file, false).is_err());
            assert!(id.check_link(&[], &file, &bytes).is_err());
            assert!(BuildId::default().check(&file, &bytes).is_err());
        }
    }
}
