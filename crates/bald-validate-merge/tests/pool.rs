#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, Rela, Section, Symbol};
use bald_validate_merge::{Error, Pool, check};
use std::collections::BTreeSet;

const BASE: u64 = 0x402000;

fn input(data: &[u8]) -> Elf<'_> {
    let strings = Section {
        name: b".rodata.str1.1",
        kind: 1,
        flags: 0x32,
        addr: 0,
        offset: 0,
        size: data.len() as u64,
        align: 1,
        entsize: 1,
        link: 0,
        info: 0,
        data,
    };
    let other = Section { name: b".data", flags: 3, size: 16, entsize: 0, data: &[0; 16], ..strings };
    let section = Symbol { name: b"", kind: 3, bind: 0, vis: 0, section: 1, value: 0, size: 0 };
    Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        sections: vec![Section { flags: 0, ..other }, strings, other],
        segments: Vec::new(),
        symbols: vec![Symbol { kind: 0, section: 0, ..section }, section],
        relas: Vec::new(),
    }
}

fn output(data: &[u8]) -> Elf<'_> {
    let mut image = input(data);
    image.kind = 2;
    image.sections[1].name = b".rodata";
    image.sections[1].addr = BASE;
    image
}

fn pool(obj: &Elf<'_>, image: &Elf<'_>) -> Result<Pool, Error> {
    check(std::slice::from_ref(obj), image, &BTreeSet::new(), 0, false)
}

fn reference(addend: i64) -> Rela {
    Rela { section: 2, offset: 0, kind: 1, symbol: 1, addend }
}

#[test]
fn every_original_byte_maps_to_its_entry_even_after_reordering() {
    // Includes non-UTF-8 data and a duplicate string in the original section.
    let bytes = b"xy\0a\xffxy\0xy\0abc\0";
    let mut obj = input(bytes);
    for (out, offsets) in
        [(b"abc\0a\xffxy\0".as_slice(), [6, 4, 6, 0]), (b"xy\0abc\0a\xffxy\0".as_slice(), [0, 7, 0, 3])]
    {
        for (start, dest, length) in [(0, offsets[0], 3), (3, offsets[1], 5), (8, offsets[2], 3), (11, offsets[3], 4)] {
            for i in 0..length {
                let r = reference(start + i);
                obj.relas = vec![r];
                let p = pool(&obj, &output(out)).unwrap();
                assert_eq!((p.sections, p.bytes, p.output_size), (1, bytes.len() as u64, out.len() as u64));
                let actual = p.resolve(0, &r).unwrap().wrapping_add_signed(r.addend);
                assert_eq!(actual, BASE + dest + i as u64);
            }
        }
    }
}

#[test]
fn mixed_plain_prefix_and_alignment_are_checked_separately() {
    let mut obj = input(b"ABCDxy\0\0xy\0");
    obj.sections[1].align = 4;
    obj.relas = vec![reference(9)];
    let run = |data: &[u8]| {
        let mut out = output(data);
        out.sections[1].align = 4;
        out.sections[1].flags = 2;
        out.sections[1].entsize = 0;
        check(std::slice::from_ref(&obj), &out, &BTreeSet::new(), 3, false)
    };
    let p = run(b"foo\0\0\0\0\0ABCDxy\0").unwrap();
    assert_eq!(p.resolve(0, &obj.relas[0]).unwrap() + 9, BASE + 13);
    for bad in
        [b"foo!\0\0\0\0ABCDxy\0".as_slice(), b"foo\0\0\0!\0ABCDxy\0", b"foo\0\0\0\0\0ABCDxy\0\0", b"foo\0\0\0\0\0ABC\0"]
    {
        assert!(matches!(run(bad), Err(Error::Contradiction(_))), "{bad:?}");
    }
    let mut unaligned = input(b"abcxy\0\0\0xy\0");
    unaligned.sections[1].align = 4;
    let mut image = output(b"abcxy\0");
    image.sections[1].align = 4;
    assert!(matches!(pool(&unaligned, &image), Err(Error::Contradiction(_))));
    image.sections[1].addr += 1;
    assert!(matches!(pool(&obj, &image), Err(Error::Contradiction(_))));
    let plain = input(b"abc\0xy\0");
    assert!(matches!(check(&[plain], &output(b"abc\0xy\0"), &BTreeSet::new(), 4, false), Err(Error::Contradiction(_))));
}

#[test]
fn no_unknown_missing_or_unterminated_strings() {
    let obj = input(b"cat\0dog\0");
    for bad in [
        b"".as_slice(),
        b"dog\0",
        b"cat\0dog",
        b"cat\0dog!\0",
        b"catdog\0",
        b"cat\0dog\0cat\0",
        b"cat\0dog\0\0",
        b"scat\0dog\0",
    ] {
        assert!(matches!(pool(&obj, &output(bad)), Err(Error::Contradiction(_))), "{bad:?}");
    }
    let mut wrong_width = output(b"cat\0dog\0");
    wrong_width.sections[1].entsize = 4;
    assert!(matches!(pool(&obj, &wrong_width), Err(Error::Contradiction(_))));
    let mut duplicate = output(b"cat\0dog\0");
    duplicate.sections.push(duplicate.sections[1]);
    assert!(matches!(pool(&obj, &duplicate), Err(Error::Contradiction(_))));
}

#[test]
fn ambiguous_destinations_and_unsupported_input_are_refused() {
    for (before, after) in [
        (b"mycat\0cat\0bigcat\0".as_slice(), b"mycat\0bigcat\0".as_slice()),
        (b"one\0one\0", b"one\0one\0"),
        (b"no terminator", b"no terminator\0"),
    ] {
        assert!(matches!(pool(&input(before), &output(after)), Err(Error::Unsupported(_))));
    }
    let out = output(b"a\0");
    for index in 0..7 {
        let mut obj = input(b"a\0");
        match index {
            0 => obj.sections[1].entsize = 2,
            1 => obj.sections[1].flags |= 1,
            2 => obj.sections[1].name = b".data",
            3 => obj.symbols[1].bind = 1,
            4 => obj.symbols[1].value = 1,
            5 => obj.relas.push(Rela { section: 1, ..reference(0) }),
            _ => obj.sections[1].align = 3,
        }
        assert!(matches!(pool(&obj, &out), Err(Error::Unsupported(_))));
    }
}

#[test]
fn object_identity_and_dead_sources() {
    let mut objects = [input(b"cat\0"), input(b"dog\0cat\0"), input(b"dead\0")];
    let r = reference(1);
    for obj in &mut objects {
        obj.relas = vec![r];
    }
    let out = output(b"dog\0cat\0");
    let dead = BTreeSet::from([(2, 1), (2, 2)]);
    let p = check(&objects, &out, &dead, 0, true).unwrap();
    assert_eq!((p.sections, p.bytes), (2, 12));
    assert_eq!(p.resolve(0, &r), Some(BASE + 4));
    assert_eq!(p.resolve(1, &r), Some(BASE));
    assert_eq!(p.resolve(2, &r), None);
    assert!(matches!(check(&objects, &out, &BTreeSet::from([(2, 1)]), 0, true), Err(Error::Unsupported(_))));
    objects[2].sections[1].entsize = 2;
    assert!(matches!(check(&objects, &out, &dead, 0, true), Err(Error::Unsupported(_))));
}

#[test]
fn label_addends_are_separate_from_section_offsets() {
    let mut obj = input(b"first\0tail\0");
    let out = output(b"tail\0first\0");
    for addend in [-1, 11, i64::MAX, i64::MIN] {
        obj.relas = vec![reference(addend)];
        assert!(matches!(pool(&obj, &out), Err(Error::Unsupported(_))));
    }
    obj.sections[2].flags = 6;
    obj.relas = vec![Rela { kind: 2, ..reference(2) }];
    assert!(matches!(pool(&obj, &out), Err(Error::Unsupported(_))));
    obj.symbols[1] = Symbol { name: b".Ltail", kind: 0, value: 6, ..obj.symbols[1] };
    for (kind, addend) in [(2, -4), (2, -3), (1, 1), (10, 4), (11, 0)] {
        let r = Rela { kind, ..reference(addend) };
        obj.relas = vec![r];
        assert_eq!(pool(&obj, &out).unwrap().resolve(0, &r), Some(BASE));
    }
    for addend in [-1, 5, i64::MIN, i64::MAX] {
        obj.relas = vec![reference(addend)];
        assert!(matches!(pool(&obj, &out), Err(Error::Unsupported(_))));
    }
}

#[test]
fn rip_lea_can_compute_a_string_end_or_a_biased_lookup_base() {
    let mut obj = input(b"digits\0tail\0");
    let out = output(b"tail\0digits\0");
    let lea = b"\x48\x8d\x15\0\0\0\0";
    obj.sections[2] = Section { name: b".text", flags: 6, data: lea, size: 7, ..obj.sections[2] };
    obj.symbols[1] = Symbol { name: b".LC0", kind: 0, ..obj.symbols[1] };
    let r = Rela { offset: 3, kind: 2, ..reference(3) };
    for addend in [3, -52] {
        obj.relas = vec![Rela { addend, ..r }];
        // A still applies to the original label after reordering.
        assert_eq!(pool(&obj, &out).unwrap().resolve(0, &obj.relas[0]), Some(BASE + 5));
    }
    for addend in [4, i64::MIN, i64::MAX] {
        obj.relas = vec![Rela { addend, ..r }];
        assert!(matches!(pool(&obj, &out), Err(Error::Unsupported(_))));
    }
    obj.symbols[1].value = 7;
    obj.relas = vec![Rela { addend: 1, ..r }];
    assert_eq!(pool(&obj, &out).unwrap().resolve(0, &obj.relas[0]), Some(BASE));
    obj.relas[0].addend = -5;
    assert!(matches!(pool(&obj, &out), Err(Error::Unsupported(_))));
    obj.symbols[1].value = 0;
    obj.relas = vec![r];
    for bytes in [b"\x48\x8b\x15\0\0\0\0".as_slice(), b"\x40\x8d\x15\0\0\0\0", b"\x48\x8d\x14\0\0\0\0", &lea[..6]] {
        obj.sections[2].data = bytes;
        obj.sections[2].size = bytes.len() as u64;
        assert!(matches!(pool(&obj, &out), Err(Error::Unsupported(_))));
    }
}

#[test]
fn reordered_constants_after_strings_require_exact_contents_and_alignment() {
    let source = b"ABCD1234ABCD";
    let mut constants = input(source);
    constants.sections[1] =
        Section { name: b".rodata.cst4", flags: 0x12, align: 4, entsize: 4, ..constants.sections[1] };
    let r = reference(10);
    constants.relas.push(r);
    let inputs = [input(b"abc\0"), constants];
    let run = |data: &[u8]| {
        let mut out = output(data);
        out.sections[1] = Section { flags: 2, align: 4, entsize: 0, ..out.sections[1] };
        check(&inputs, &out, &BTreeSet::new(), 1, false)
    };
    let bytes = b"xabc\0\0\0\0\x31\x32\x33\x34ABCD";
    let p = run(bytes).unwrap();
    assert_eq!((p.sections, p.bytes, p.output_size), (2, 16, 16));
    assert_eq!(p.resolve(1, &r).unwrap().wrapping_add_signed(r.addend), BASE + 14);
    for i in 1..bytes.len() {
        let mut bad = *bytes;
        bad[i] ^= 0x80;
        assert!(matches!(run(&bad), Err(Error::Contradiction(_))), "{i}");
    }
    assert!(matches!(run(&bytes[..15]), Err(Error::Contradiction(_))));
    assert!(matches!(run(b"xabc\0\0\0\0ABCDABCD"), Err(Error::Contradiction(_))));
}

fn fixed(data: &[u8], width: u64) -> Elf<'_> {
    let mut obj = input(data);
    obj.sections[1] =
        Section { name: b".rodata.constants", flags: 0x12, align: width, entsize: width, ..obj.sections[1] };
    obj
}

fn mixed(objects: &[Elf<'_>], data: &[u8]) -> Result<Pool, Error> {
    let mut out = output(data);
    out.sections[1] = Section { flags: 2, align: 16, entsize: 0, ..out.sections[1] };
    check(objects, &out, &BTreeSet::new(), 0, false)
}

#[test]
fn interleaved_constants_keep_distinct_widths_and_string_suffixes() {
    let data = b"\0z\0\0\0\0\x80?orange\0\x000123456789abcdef@@X\0ABCD";
    let mut objects = [
        input(b"\0z\0orange\0ange\0X\0"),
        fixed(b"ABCD\0\0\x80?ABCD", 4),
        fixed(b"0123456789abcdef", 16),
        fixed(b"@@", 2),
    ];
    for (obj, addend) in objects.iter_mut().zip([10, 10, 7, 1]) {
        obj.relas.push(reference(addend));
    }
    let p = mixed(&objects, data).unwrap();
    assert_eq!((p.sections, p.bytes, p.output_size), (4, 47, 40));
    // Both the suffix and the second occurrence of ABCD were folded.
    for (file, offset) in [10, 38, 23, 33].into_iter().enumerate() {
        let r = &objects[file].relas[0];
        assert_eq!(p.resolve(file, r).unwrap().wrapping_add_signed(r.addend), BASE + offset);
    }
    for i in 0..data.len() {
        let mut bad = *data;
        bad[i] ^= 0x80;
        assert!(matches!(mixed(&objects, &bad), Err(Error::Contradiction(_))), "{i}");
    }
}

#[test]
fn class_order_distinguishes_an_empty_byte_string_from_alignment_fill() {
    // The strings lie in classes 0, 1, 1 and 16. The constant in class 1
    // forces both gaps. Only the second gap contains the empty string.
    let mut objects = [input(&[27, 0, 12, 0, 0, 21, 0]), fixed(b"00000014", 8)];
    let r = reference(4);
    objects[0].relas.push(r);
    let mut data = [0; 26];
    data[0] = 27;
    data[8] = 12;
    data[16..24].copy_from_slice(b"00000014");
    data[24] = 21;
    let checked = mixed(&objects, &data).unwrap();
    assert_eq!(checked.resolve(0, &r).unwrap() + 4, BASE + 10);
    for i in 0..data.len() {
        let mut bad = data;
        bad[i] ^= 0x80;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
    // Without the last class the 16-class order is also possible.
    objects[0] = input(&[27, 0, 12, 0, 0]);
    assert!(matches!(mixed(&objects, &data[..24]), Err(Error::Unsupported(_))));
}

#[test]
fn sparse_small_classes_distinguish_duplicate_empty_strings_from_fill() {
    // Classes 16, 1, 1, 1 and 2 become 0, 1, 1, 1 and 2 in the smaller
    // layout. The 8-aligned constant in class 1 forces both gaps.
    let mut objects = [input(&[21, 0, 12, 0, 0, 0, 5, 0]), fixed(b"00000014", 8)];
    let mut data = [0; 26];
    data[0] = 21;
    data[8] = 12;
    data[16..24].copy_from_slice(b"00000014");
    data[24] = 5;
    for offset in [4, 5] {
        let r = reference(offset);
        objects[0].relas = vec![r];
        let checked = mixed(&objects, &data).unwrap();
        assert_eq!(checked.resolve(0, &r).unwrap().wrapping_add_signed(offset), BASE + 10);
    }
    for i in 0..data.len() {
        let mut bad = data;
        bad[i] ^= 0x80;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
    // Both layouts now order the nonzero atoms identically.
    data[0] = 27;
    objects[0] = input(&[27, 0, 12, 0, 0, 0, 5, 0]);
    assert!(matches!(mixed(&objects, &data), Err(Error::Unsupported(_))));
}

#[test]
fn small_classes_place_a_zero_constant_in_an_alignment_gap() {
    // Class 16 comes first. The following class 15 starts at 16 and
    // contains a five-byte string, an eight-byte zero and a 16-byte atom.
    let mut objects = [input(&[21, 0]), input(b"0098\0"), fixed(&[0; 8], 8), fixed(b"0000000000000025", 16)];
    objects[2].sections[1].align = 4;
    objects[2].relas.push(reference(0));
    let mut data = [0; 48];
    data[0] = 21;
    data[16..20].copy_from_slice(b"0098");
    data[32..].copy_from_slice(b"0000000000000025");
    let checked = mixed(&objects, &data).unwrap();
    assert_eq!(checked.resolve(2, &reference(0)), Some(BASE + 24));
    for i in 21..32 {
        let mut bad = data;
        bad[i] = 1;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
}

#[test]
fn aligned_blocks_must_leave_unambiguous_slots() {
    let obj = [input(b"ab\0zzz\0"), fixed(b"ABCD", 4)];
    mixed(&obj, b"ab\0\0zzz\0ABCD").unwrap();
    for data in [b"ab\0!zzz\0ABCD".as_slice(), b"ab\0\0\0\0\0\0zzz\0ABCD", b"ab\0\0zzz\0ABCD\0"] {
        assert!(matches!(mixed(&obj, data), Err(Error::Contradiction(_))));
    }
    let empty = [input(b"ab\0\0zzz\0"), fixed(b"ABCD", 4)];
    assert!(matches!(mixed(&empty, b"ab\0\0zzz\0ABCD"), Err(Error::Unsupported(_))));
    let collision = [fixed(b"1234ABCD", 8), fixed(b"ABCD", 4)];
    for data in [b"1234ABCD".as_slice(), b"1234ABCDABCD"] {
        assert!(matches!(mixed(&collision, data), Err(Error::Unsupported(_))));
    }
}

fn wide(bytes: &[u8]) -> Elf<'_> {
    let mut elf = input(bytes);
    elf.sections[1] = Section { name: b".rodata.str4.4", align: 4, entsize: 4, ..elf.sections[1] };
    elf
}

#[test]
fn wide_characters_duplicate_substrings_and_shared_zero_objects() {
    // The byte string [1,0] also occurs in the aligned two-byte constant.
    // The four-byte wide empty string and zero constant share one slot.
    let bytes = b"xy\0\x01\0\0\x01\0\0\0\0\0A\0\0\0\0\0\0\0";
    let mut objects = [input(b"xy\0\x01\0"), fixed(&[1, 0], 2), wide(b"\0\0\0\0A\0\0\0\0\0\0\0"), fixed(&[0; 4], 4)];
    for (obj, addend) in objects.iter_mut().zip([3, 0, 7, 0]) {
        obj.relas.push(reference(addend));
    }
    objects[2].symbols.push(Symbol { name: b"empty", kind: 1, bind: 0, vis: 0, section: 1, value: 0, size: 4 });
    objects[3].symbols.push(Symbol { name: b"flags", kind: 1, bind: 1, vis: 2, section: 1, value: 0, size: 4 });
    let p = mixed(&objects, bytes).unwrap();
    assert_eq!(p.symbols[&(2, 1, 0)], (1, BASE + 8));
    assert_eq!(p.symbols[&(3, 1, 0)], (1, BASE + 8));
    for (file, offset) in [3, 6, 15, 8].into_iter().enumerate() {
        let r = &objects[file].relas[0];
        assert_eq!(p.resolve(file, r).unwrap().wrapping_add_signed(r.addend), BASE + offset);
    }
    for i in 0..bytes.len() {
        let mut bad = *bytes;
        bad[i] ^= 0x80;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
    objects[2].symbols[2].size = 5;
    assert!(matches!(mixed(&objects, bytes), Err(Error::Unsupported(_))));
    // Both representations now have two possible aligned addresses.
    let ambiguous = [input(&[1, 0]), fixed(&[1, 0], 2), wide(b"A\0\0\0\0\0\0\0")];
    assert!(matches!(mixed(&ambiguous, b"\x01\0\x01\0A\0\0\0\0\0\0\0"), Err(Error::Unsupported(_))));
}

#[test]
fn mixed_empty_atom_consumes_only_a_forced_gap() {
    let mut empty = input(b"\0a\0");
    empty.relas.push(reference(0));
    let mut aligned = input(b"abc\0");
    aligned.sections[1].align = 8;
    let objects = [empty, aligned];
    let bytes = b"\0\0\0\0\0\0\0\0abc\0a\0";
    let p = mixed(&objects, bytes).unwrap();
    assert_eq!(p.resolve(0, &reference(0)), Some(BASE));
    assert!(matches!(mixed(&objects, &bytes[8..]), Err(Error::Unsupported(_))));
    let mut bad = *bytes;
    bad[6] = 1;
    assert!(matches!(mixed(&objects, &bad), Err(Error::Contradiction(_))));
    for invalid in [b"abc\0".as_slice(), b"a\0\0\0\0", b"a\0\0\0\0\0\0b"] {
        assert!(matches!(mixed(&[wide(invalid)], bytes), Err(Error::Unsupported(_))));
    }
}

#[test]
fn separate_constant_pool_cannot_borrow_identical_primary_storage() {
    let data = [0x55; 32];
    let mut separate = fixed(&data, 32);
    separate.sections[1].name = b"rodata.cst32";
    separate.relas.push(reference(0));
    let objects = [fixed(&data, 32), separate];
    let mut out = output(&data);
    out.sections[1] = Section { align: 32, flags: 2, entsize: 0, ..out.sections[1] };
    let run = |image: &Elf<'_>| check(&objects, image, &BTreeSet::new(), 0, false);
    assert!(matches!(run(&out), Err(Error::Contradiction(_))));
    out.sections.push(Section { addr: BASE + 32, ..objects[1].sections[1] });
    let p = run(&out).unwrap();
    assert_eq!((p.sections, p.bytes, p.output_size), (2, 64, 32));
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE + 32));
    out.sections[3].data = &[0x54; 32];
    assert!(matches!(run(&out), Err(Error::Contradiction(_))));
}

#[test]
fn same_string_can_require_separate_addresses_at_different_alignments() {
    let mut low = input(b"x\0foo\0");
    low.relas.push(reference(2));
    let mut high = input(b"foo\0");
    high.sections[1].align = 8;
    high.relas.push(reference(0));
    let objects = [low, high];
    for (bytes, first, last) in [(b"x\0foo\0\0\0foo\0".as_slice(), 2, 8), (b"foo\0x\0foo\0", 6, 0), (b"foo\0x\0", 0, 0)]
    {
        let p = mixed(&objects, bytes).unwrap();
        assert_eq!(p.resolve(0, &reference(2)).unwrap() + 2, BASE + first);
        assert_eq!(p.resolve(1, &reference(0)).unwrap(), BASE + last);
    }
    assert!(matches!(mixed(&objects, b"foo\0x\0foo\0foo\0"), Err(Error::Unsupported(_))));
}

#[test]
fn named_zero_proposal_must_fill_a_disjoint_aligned_gap() {
    let mut constant = fixed(&[0; 4], 4);
    let name = Symbol { name: b"bucket", kind: 1, bind: 0, vis: 0, section: 1, value: 0, size: 4 };
    constant.symbols.push(name);
    let mut objects = [constant, wide(&[0; 4]), wide(&[0; 4]), input(b"xy\0abcdefg\0z\0")];
    objects[2].sections[1].align = 8;
    for obj in &mut objects[..3] {
        obj.relas.push(reference(0));
    }
    let bytes = b"xy\0\0\0\0\0\0abcdefg\0\0\0\0\0z\0";
    let run = |data: &[u8], offset| {
        let mut out = output(data);
        out.sections[1] = Section { flags: 2, align: 8, entsize: 0, ..out.sections[1] };
        out.symbols.push(Symbol { value: BASE + offset, ..name });
        check(&objects, &out, &BTreeSet::new(), 0, false)
    };
    let p = run(bytes, 4).unwrap();
    for (file, offset) in [4, 4, 16].into_iter().enumerate() {
        assert_eq!(p.resolve(file, &reference(0)), Some(BASE + offset));
    }
    for wrong in [0, 2, 8, 12, 20, 24] {
        assert!(matches!(run(bytes, wrong), Err(Error::Contradiction(_))), "{wrong}");
    }
    let mut bad = *bytes;
    bad[4] = 1;
    assert!(matches!(run(&bad, 4), Err(Error::Contradiction(_))));
}

#[test]
fn weaker_copy_cannot_also_own_a_distinct_whole_string() {
    let mut high = input(b"long\0");
    high.sections[1].align = 8;
    let mut low = input(b"x\0long\0");
    low.relas.push(reference(2));
    let mut tail = input(b"ng\0");
    tail.relas.push(reference(0));
    let objects = [high, low, tail];
    let p = mixed(&objects, b"x\0long\0\0long\0ng\0").unwrap();
    assert_eq!(p.resolve(1, &reference(2)).unwrap() + 2, BASE + 2);
    assert_eq!(p.resolve(2, &reference(0)), Some(BASE + 13));
}

#[test]
fn named_zero_in_alignment_fill_requires_a_position_witness() {
    let mut high = input(b"end\0");
    high.sections[1].align = 16;
    let mut c = fixed(&[0; 8], 8);
    let name = Symbol { name: b"lock", kind: 1, bind: 0, vis: 0, section: 1, value: 0, size: 8 };
    c.symbols.push(name);
    let objects = [high, input(b"xy\0"), c];
    let data = b"xy\0\0\0\0\0\0\0\0\0\0\0\0\0\0end\0";
    // Without an independent symbol proposal the gap is pure padding.
    assert!(matches!(mixed(&objects, data), Err(Error::Unsupported(_))));
    let mut out = output(data);
    out.sections[1] = Section { flags: 2, align: 16, entsize: 0, ..out.sections[1] };
    out.symbols.push(Symbol { value: BASE + 8, ..name });
    let run = |elf: &Elf<'_>| check(&objects, elf, &BTreeSet::new(), 0, false);
    assert_eq!(run(&out).unwrap().symbols[&(2, 1, 0)], (1, BASE + 8));
    out.symbols.last_mut().unwrap().value = BASE;
    assert!(matches!(run(&out), Err(Error::Contradiction(_))));
}

#[test]
fn retained_constant_flags_require_a_uniform_natural_width() {
    let objects = [fixed(b"1234", 4), fixed(b"abcd", 4)];
    let mut out = output(b"abcd1234");
    out.sections[1] = Section { flags: 0x12, entsize: 4, align: 4, ..out.sections[1] };
    let run = |elf: &Elf<'_>, inputs: &[Elf<'_>]| check(inputs, elf, &BTreeSet::new(), 0, false);
    assert_eq!(run(&out, &objects).unwrap().bytes, 8);
    assert!(matches!(run(&out, &[fixed(b"1234", 4), fixed(b"abcd", 2)]), Err(Error::Contradiction(_))));
    for size in [0, 1, 2, 8, 16] {
        out.sections[1].entsize = size;
        assert!(matches!(run(&out, &objects), Err(Error::Contradiction(_))));
    }
}

#[test]
fn packed_constants_can_share_or_keep_a_lower_aligned_copy() {
    let mut objects =
        [input(b"x\0"), fixed(b"true", 4), fixed(b"true", 4), fixed(b"0123456789abcdef0123456789abcdef", 32)];
    objects[1].sections[1].align = 1;
    objects[3].sections[1].align = 1;
    for o in &mut objects[1..] {
        o.relas.push(reference(0));
    }
    let bytes = b"x\0true\0\0true0123456789abcdef0123456789abcdef";
    let p = mixed(&objects, bytes).unwrap();
    for (i, start) in [2, 8, 12].into_iter().enumerate() {
        assert_eq!(p.resolve(i + 1, &reference(0)), Some(BASE + start));
    }
    let p = mixed(&objects, b"truex\x000123456789abcdef0123456789abcdef").unwrap();
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE));
    assert_eq!(p.resolve(2, &reference(0)), Some(BASE));
    let mut bad = *bytes;
    bad[8] ^= 1;
    assert!(matches!(mixed(&objects, &bad), Err(Error::Contradiction(_))));
    bad = *bytes;
    bad[4] ^= 1;
    assert!(matches!(mixed(&objects, &bad), Err(Error::Contradiction(_))));
}

#[test]
fn a_zero_inside_an_ordered_run_needs_two_matching_neighbors() {
    let mut obj = input(b"xy\0");
    obj.sections.push(fixed(&[0; 8], 8).sections[1]);
    obj.sections.push(fixed(b"None", 4).sections[1]);
    obj.symbols.push(Symbol { section: 3, ..obj.symbols[1] });
    let r = Rela { symbol: 2, ..reference(0) };
    obj.relas.push(r);
    let mut objects = [obj, input(b"end\0")];
    objects[1].sections[1].align = 16;
    let mut data = [0; 36];
    data[..2].copy_from_slice(b"xy");
    data[16..20].copy_from_slice(b"None");
    data[32..35].copy_from_slice(b"end");
    let p = mixed(&objects, &data).unwrap();
    assert_eq!(p.resolve(0, &r), Some(BASE + 8));
    data[10] = 1;
    assert!(matches!(mixed(&objects, &data), Err(Error::Contradiction(_))));
    data[10] = 0;
    objects[0].sections.swap(3, 4);
    objects[0].symbols[2].section = 4;
    assert!(matches!(mixed(&objects, &data), Err(Error::Unsupported(_))));
}

#[test]
fn llvm_relative_switch_table_addends_cancel_the_row_offset() {
    let mut obj = fixed(b"Zero", 4);
    obj.sections[2].name = b".rodata..Lswitch.table.rustc";
    obj.sections[2].flags = 2;
    obj.symbols.push(Symbol { name: b".Lanon", kind: 1, size: 4, ..obj.symbols[1] });
    let r = Rela { offset: 8, symbol: 2, kind: 2, ..reference(8) };
    obj.relas.push(r);
    let mut objects = [obj];
    let p = mixed(&objects, b"Zero").unwrap();
    assert_eq!(p.resolve(0, &r), Some(BASE));
    for wrong in [Rela { addend: 9, ..r }, Rela { offset: 7, addend: 7, ..r }, Rela { kind: 1, ..r }] {
        objects[0].relas[0] = wrong;
        assert!(matches!(mixed(&objects, b"Zero"), Err(Error::Unsupported(_))));
    }
    objects[0].relas[0] = r;
    objects[0].sections[2].name = b".rodata";
    assert!(matches!(mixed(&objects, b"Zero"), Err(Error::Unsupported(_))));
}

#[test]
fn packed_prefix_and_string_can_share_a_spelling_in_separate_input_runs() {
    // At 3 and 10 the bytes could each be a four-byte constant and
    // alignment fill or a five-byte string. Ordered neighbours identify
    // the former followed by one empty string, then the latter.
    let mut objects = [
        fixed(b"main", 4),
        input(b"ab\0"),
        fixed(b"main", 4),
        input(b"\0"),
        input(b"z\0"),
        input(b"main\0"),
        input(b"p\0"),
    ];
    objects[2].sections[1].align = 1;
    let r = reference(0);
    for o in &mut objects {
        o.relas.push(r);
    }
    let bytes = b"ab\0main\0z\0main\0p\0\0\0\0main";
    let p = mixed(&objects, bytes).unwrap();
    for (i, start) in [20, 0, 3, 7, 8, 10, 15].into_iter().enumerate() {
        assert_eq!(p.resolve(i, &r), Some(BASE + start));
    }
    objects.swap(2, 6);
    assert!(matches!(mixed(&objects, bytes), Err(Error::Unsupported(_))));
}

#[test]
fn rip_relative_subword_needs_the_same_atom_on_both_sides_of_the_bias() {
    let mut obj = fixed(b"ABCD12345678WXYZ", 8);
    obj.sections[1].align = 4;
    obj.sections[2] = Section { name: b".text", flags: 6, data: &[0x8b, 0x0d, 0, 0, 0, 0], size: 6, ..obj.sections[2] };
    let r = Rela { offset: 2, kind: 2, ..reference(0) };
    obj.relas.push(r);
    let mut objects = [obj, input(b"abc\0")];
    let bytes = b"abc\x005678WXYZABCD1234";
    let p = mixed(&objects, bytes).unwrap();
    assert_eq!(p.resolve(0, &r), Some(BASE + 12));
    for wrong in [Rela { addend: 4, ..r }, Rela { kind: 24, ..r }, Rela { offset: 1, ..r }] {
        objects[0].relas[0] = wrong;
        assert!(matches!(mixed(&objects, bytes), Err(Error::Unsupported(_))));
    }
    objects[0].relas[0] = r;
    objects[0].sections[2].data = &[0x8a, 0x05, 0, 0, 0, 0];
    assert_eq!(mixed(&objects, bytes).unwrap().resolve(0, &r), Some(BASE + 12));
    objects[0].sections[2].data = &[0x8a, 0x04, 0, 0, 0, 0];
    assert!(matches!(mixed(&objects, bytes), Err(Error::Unsupported(_))));
    objects[0].sections[2].data = &[0x8b, 0x0c, 0, 0, 0, 0];
    assert!(matches!(mixed(&objects, bytes), Err(Error::Unsupported(_))));

    let lea = Rela { offset: 3, ..r };
    objects[0].relas[0] = lea;
    objects[0].sections[2].data = &[0x48, 0x8d, 0x35, 0, 0, 0, 0];
    objects[0].sections[2].size = 7;
    assert_eq!(mixed(&objects, bytes).unwrap().resolve(0, &lea), Some(BASE + 12));
    objects[0].relas[0].addend = 4;
    assert!(matches!(mixed(&objects, bytes), Err(Error::Unsupported(_))));
}

#[test]
fn zero_extended_integers_require_one_unique_alignment_assignment() {
    let one = 1u64.to_le_bytes();
    let wide = 1u128.to_le_bytes();
    let mut objects = [fixed(&one, 8), fixed(&wide, 16), input(b"a\0"), input(b"b\0"), input(b"c\0")];
    objects[3].sections[1].align = 16;
    objects[0].relas.push(reference(0));
    objects[1].relas.push(reference(0));
    let mut bytes = [0u8; 52];
    for (i, b) in [(0, 1), (16, b'a'), (32, 1), (48, b'b'), (50, b'c')] {
        bytes[i] = b;
    }
    // Both integer spellings match both sites. Only the longer value
    // can precede a byte-aligned string without excess internal fill.
    let p = mixed(&objects, &bytes).unwrap();
    assert_eq!(p.resolve(0, &reference(0)), Some(BASE + 32));
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE));
    objects[2].sections[1].align = 16;
    assert!(matches!(mixed(&objects, &bytes), Err(Error::Unsupported(_))));
    objects[2].sections[1].align = 1;
    bytes[15] = 1;
    assert!(mixed(&objects, &bytes).is_err());
}

#[test]
fn candidate_index_cannot_borrow_a_prefix_or_accept_a_partial_match() {
    // All but two bytes are identical across many strings. A copy
    // straddling the checked ordinary prefix cannot own pooled bytes.
    let mut constants = fixed(b"AAAXXXXX", 8);
    constants.sections[1].align = 1;
    let inputs = [input(b"AAAAXXXXX\0AAAAAXXXXX\0"), constants];
    let run = |data: &[u8]| {
        let mut out = output(data);
        out.sections[1] = Section { flags: 2, entsize: 0, ..out.sections[1] };
        check(&inputs, &out, &BTreeSet::new(), 1, false)
    };
    let bytes = b"?AAAAXXXXX\0AAAAAXXXXX\0AAAXXXXX";
    assert!(run(bytes).is_ok());
    let mut bad = *bytes;
    bad[bytes.len() - 1] ^= 1;
    assert!(run(&bad).is_err());
    assert!(run(b"AAAAXXXXX\0AAAAAXXXXX\0AAAXXXXX").is_err());
}

fn variants(data: &[u8]) -> [Elf<'_>; 3] {
    [1, 2, 4].map(|align| {
        let mut o = fixed(data, 4);
        o.sections[1].align = align;
        o.relas.push(reference(0));
        o
    })
}

#[test]
fn three_alignments_identify_the_weakest_compatible_witness() {
    let [a, b, c] = variants(b"kind");
    let objects = [a, b, c, input(b"ab\0xy\0z\0")];
    let p = mixed(&objects, b"ab\0kindxy\0kindz\0kind").unwrap();
    for (i, offset) in [3, 10, 16].into_iter().enumerate() {
        assert_eq!(p.resolve(i, &reference(0)), Some(BASE + offset));
    }
    let [a, b, c] = variants(b"kind");
    let objects = [a, b, c, input(b"x\0y\0")];
    let p = mixed(&objects, b"x\0kindy\0kind").unwrap();
    for (i, offset) in [2, 2, 8].into_iter().enumerate() {
        assert_eq!(p.resolve(i, &reference(0)), Some(BASE + offset));
    }
    assert!(matches!(mixed(&objects, b"x\0kindkindy\0kind"), Err(Error::Unsupported(_))));
}

#[test]
fn an_extra_zero_slot_needs_a_unique_lower_alignment() {
    let [a, b, c] = variants(&[0; 4]);
    let objects = [a, b, c, input(b"x\0y\0z\0")];
    let bytes = b"x\0\0\0\0\0y\0\0\0\0\0z\0";
    let p = mixed(&objects, bytes).unwrap();
    for (i, offset) in [2, 2, 8].into_iter().enumerate() {
        assert_eq!(p.resolve(i, &reference(0)), Some(BASE + offset));
    }
    let mut bad = *bytes;
    bad[3] = 3;
    assert!(matches!(mixed(&objects, &bad), Err(Error::Contradiction(_))));
    assert!(mixed(&objects[2..], bytes).is_err());
}

#[test]
fn exclusive_bytes_force_a_split_copy_before_a_substring() {
    let mut objects = [fixed(b"lockname", 8), fixed(b"lockname", 8), fixed(b"lock", 4), input(b"x\0y\0")];
    objects[0].sections[1].align = 1;
    objects[2].sections[1].align = 1;
    for o in &mut objects[..3] {
        o.relas.push(reference(0));
    }
    let bytes = b"x\0locknamelocky\0lockname";
    let p = mixed(&objects, bytes).unwrap();
    for (i, offset) in [2, 16, 10].into_iter().enumerate() {
        assert_eq!(p.resolve(i, &reference(0)), Some(BASE + offset));
    }
    let mut bad = *bytes;
    bad[6] = b'?';
    assert!(mixed(&objects, &bad).is_err());
}

#[test]
fn an_unrelated_alignment_cannot_explain_fill_in_another_run() {
    let high = [b'X'; 32];
    let start = b"0123456789abcde\0";
    let next = b"next\0";
    let mut objects = [fixed(&[0; 16], 16), input(next), input(start), fixed(&high, 32)];
    objects[2].sections[1].align = 16;
    objects[0].relas.push(reference(0));
    let run = |data: &[u8]| {
        let mut out = output(data);
        out.sections[1] = Section { flags: 2, align: 32, entsize: 0, ..out.sections[1] };
        check(&objects, &out, &BTreeSet::new(), 0, false)
    };
    let mut bytes = [0; 69];
    bytes[..32].copy_from_slice(&high);
    bytes[32..48].copy_from_slice(start);
    bytes[64..].copy_from_slice(next);
    let p = run(&bytes).unwrap();
    assert_eq!(p.resolve(0, &reference(0)), Some(BASE + 48));
    bytes[48] = 1;
    assert!(matches!(run(&bytes), Err(Error::Contradiction(_))));

    // If a later atom in this run does require the 32-byte alignment,
    // a hidden zero cannot be distinguished from boundary fill alone.
    let mut ambiguous = [0; 96];
    ambiguous[..16].copy_from_slice(start);
    ambiguous[32..37].copy_from_slice(next);
    ambiguous[64..].copy_from_slice(&high);
    assert!(matches!(run(&ambiguous), Err(Error::Unsupported(_))));
}

#[test]
fn shufpd_uses_the_rip_after_its_lane_selector() {
    let data = b"0123456789abcdef";
    let r = Rela { offset: 4, symbol: 2, kind: 2, ..reference(-5) };
    let run = |insn: &[u8], r: Rela| {
        let mut obj = fixed(data, 16);
        obj.symbols.push(Symbol { name: b".LCPI0_0", kind: 0, ..obj.symbols[1] });
        obj.relas.push(r);
        obj.sections[2] = Section { name: b".text", flags: 6, data: insn, size: insn.len() as u64, ..obj.sections[2] };
        mixed(&[obj], data)
    };
    let insn = [0x66, 0x0f, 0xc6, 0x0d, 0, 0, 0, 0, 2];
    let p = run(&insn, r).unwrap();
    assert_eq!(p.resolve(0, &r), Some(BASE));
    assert!(matches!(run(&insn[..8], r), Err(Error::Unsupported(_))));
    assert!(matches!(run(&insn, Rela { addend: -6, ..r }), Err(Error::Unsupported(_))));
    for i in [0, 2, 3] {
        let mut bad = insn;
        bad[i] ^= 1;
        assert!(matches!(run(&bad, r), Err(Error::Unsupported(_))));
    }
}

#[test]
fn rip_bias_counts_simd_and_word_compare_immediates() {
    let data = b"0123456789abcdef";
    let run = |insn: &[u8], r: Rela| {
        let mut obj = fixed(data, 16);
        obj.symbols.push(Symbol { name: b".LC0", kind: 0, ..obj.symbols[1] });
        obj.relas.push(r);
        obj.sections[2] = Section { name: b".text", flags: 6, data: insn, size: insn.len() as u64, ..obj.sections[2] };
        mixed(&[obj], data)
    };
    for (prefix, trailing) in [
        (&[0x0f, 0xc2, 5][..], 1),
        (&[0x0f, 0xc6, 5], 1),
        (&[0x44, 0x0f, 0xc6, 0x0d], 1),
        (&[0xf3, 0x0f, 0xc2, 5], 1),
        (&[0x66, 0x44, 0x0f, 0xc4, 0x15], 1),
        (&[0x66, 0x0f, 0xc4, 0x0d], 1),
        (&[0x66, 0x0f, 0x3a, 0x21, 0x2d], 1),
        (&[0x66, 0x44, 0x0f, 0x3a, 0x0c, 0x25], 1),
        (&[0x66, 0x0f, 0x3a, 0x44, 0x15], 1),
        (&[0x66, 0x0f, 0x3a, 0x0e, 5], 1),
        (&[0x66, 0x44, 0x0f, 0x3a, 0x0d, 5], 1),
        (&[0xc5, 0xfa, 0xc2, 5], 1),
        (&[0xc5, 0xf4, 0xc2, 0x15], 1),
        (&[0x62, 0xf1, 0x5c, 0x5a, 0xc2, 0x15], 1),
        (&[0xc4, 0xe3, 0x75, 0x38, 0x25], 1),
        (&[0xc4, 0x63, 0x19, 0x4c, 5], 1),
        (&[0xc4, 0xe3, 0x61, 0x0d, 0x15], 1),
        (&[0x62, 0xf3, 0xad, 0x50, 0x1e, 5], 1),
        (&[0x62, 0x73, 0x2d, 0x58, 0x25, 0x15], 1),
        (&[0x66, 0x81, 0x3d], 2),
    ] {
        let r = Rela { offset: prefix.len() as u64, symbol: 2, kind: 2, ..reference(-4 - trailing) };
        let mut insn = prefix.to_vec();
        insn.extend_from_slice(&[0; 6][..4 + trailing as usize]);
        assert_eq!(run(&insn, r).unwrap().resolve(0, &r), Some(BASE));
        assert!(matches!(run(&insn[..insn.len() - 1], r), Err(Error::Unsupported(_))));
        assert!(matches!(run(&insn, Rela { addend: r.addend - 1, ..r }), Err(Error::Unsupported(_))));
        insn[prefix.len() - 1] ^= 1;
        assert!(matches!(run(&insn, r), Err(Error::Unsupported(_))));
    }
}

#[test]
fn malformed_pool_inventory_never_supplies_a_partial_witness() {
    let objects = || {
        let mut objects = [input(b"xyz\0"), fixed(b"1234", 4)];
        objects[1].sections[1].align = 1;
        objects[1].relas.push(reference(0));
        objects
    };
    let bytes = b"xyz\x001234";
    let p = mixed(&objects(), bytes).unwrap();
    assert_eq!((p.sections, p.bytes), (2, 8));
    for n in 0..bytes.len() {
        assert!(mixed(&objects(), &bytes[..n]).is_err());
    }
    for file in 0..2 {
        for idx in 0..7 {
            let mut input = objects();
            let s = &mut input[file].sections[1];
            match idx {
                0 => s.size = u64::MAX,
                1 => s.entsize = u64::MAX,
                2 => s.entsize = 0,
                3 => s.link = usize::MAX,
                4 => s.info = usize::MAX,
                5 => s.align = 1 << 63,
                _ => s.align = u64::MAX,
            }
            assert!(mixed(&input, bytes).is_err(), "{file}:{idx}");
        }
    }
    for idx in 0..3 {
        let mut input = objects();
        match idx {
            0 => input[1].relas[0].section = usize::MAX,
            1 => input[1].relas[0].symbol = usize::MAX,
            _ => input[1].relas.push(reference(0)),
        }
        assert!(matches!(mixed(&input, bytes), Err(Error::Unsupported(_))));
    }
    for i in 0..bytes.len() {
        for bit in 0..8 {
            let mut bad = *bytes;
            bad[i] ^= 1 << bit;
            assert!(mixed(&objects(), &bad).is_err(), "{i}:{bit}");
        }
    }
}

#[test]
fn an_ordered_interior_zero_can_coexist_with_a_forced_lower_copy() {
    let [a, b, c] = variants(&[0; 4]);
    let mut objects = [a, b, c, input(b"ab\0"), fixed(&[0; 8], 8), input(b"x\0y\0z\0"), input(b"end\0")];
    objects[4].relas.push(reference(0));
    objects[6].sections[1].align = 16;
    let mut bytes = [0; 36];
    bytes[..2].copy_from_slice(b"ab");
    bytes[16..30].copy_from_slice(b"x\0\0\0\0\0y\0\0\0\0\0z\0");
    bytes[32..35].copy_from_slice(b"end");
    let p = mixed(&objects, &bytes).unwrap();
    for (i, offset) in [(0, 18), (1, 18), (2, 24), (4, 8)] {
        assert_eq!(p.resolve(i, &reference(0)), Some(BASE + offset));
    }
    // Move the 8-byte zero outside the input order of its neighbors.
    objects.swap(3, 4);
    assert!(mixed(&objects, &bytes).is_err());
    objects.swap(3, 4);
    assert!(mixed(&objects[2..], &bytes).is_err());
}

#[test]
fn copied_sections_rebind_live_symbols_and_fields_without_changing_shared_atoms() {
    let mut obj = input(b"ge\0orange\0");
    obj.symbols.push(Symbol { name: b"fruit", kind: 1, bind: 1, value: 3, size: 7, ..obj.symbols[1] });
    let section = reference(4);
    let named = Rela { symbol: 2, offset: 8, ..reference(1) };
    obj.relas.extend([section, named]);
    let mut other = input(b"ge\0");
    other.relas.push(reference(0));
    let objects = [obj, other];
    let mut p = mixed(&objects, b"orange\0").unwrap();
    assert_eq!(p.resolve(0, &section), Some(BASE - 3));
    assert_eq!(p.symbols[&(0, 1, 3)], (1, BASE));
    let base = BASE + 128;
    p.redirect(&objects, &[((0, 1), (3, base))].into()).unwrap();
    assert_eq!(p.resolve(0, &section), Some(base));
    assert_eq!(p.resolve(0, &named), Some(base + 3));
    assert_eq!(p.symbols[&(0, 1, 3)], (3, base + 3));
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE + 4));
    assert_eq!((p.bytes, p.sections, p.output_size), (13, 2, 7));
    assert!(mixed(&objects, b"orunge\0").is_err());
}

#[test]
fn copied_constants_reject_bad_bases_and_do_not_revive_dead_fields() {
    let mut obj = fixed(b"bbbbaaaa", 4);
    obj.symbols.push(Symbol { name: b".Lconstant", kind: 0, value: 4, ..obj.symbols[1] });
    obj.sections.push(obj.sections[2]);
    let live = Rela { symbol: 2, ..reference(1) };
    let dead = Rela { section: 3, ..live };
    obj.relas.extend([dead, live]);
    let objects = [obj];
    let mut out = output(b"aaaabbbb");
    out.sections[1] = Section { flags: 2, align: 4, entsize: 0, ..out.sections[1] };
    let mut p = check(&objects, &out, &[(0, 3)].into(), 0, true).unwrap();
    for (id, location) in
        [((0, 2), (4, BASE)), ((0, 1), (4, u64::MAX - 3)), ((0, 1), (4, BASE + 3)), ((1, 1), (4, BASE))]
    {
        assert!(p.redirect(&objects, &[(id, location)].into()).is_err());
    }
    assert_eq!(p.resolve(0, &live), Some(BASE));
    p.redirect(&objects, &[((0, 1), (4, BASE + 32))].into()).unwrap();
    assert_eq!(p.resolve(0, &live), Some(BASE + 36));
    assert_eq!(p.resolve(0, &dead), None);
    let mut p = check(&objects, &out, &[(0, 2), (0, 3)].into(), 0, true).unwrap();
    assert!(p.redirect(&objects, &[((0, 1), (4, BASE + 32))].into()).is_err());
}

#[test]
fn one_ordered_gap_can_hold_both_empty_string_alignments() {
    // The short copy follows an ordinary string. The second, aligned
    // copy is adjacent to the following string. Neither the interior
    // padding nor the last zero is the first copy's address.
    let mut objects = [input(b"start\0"), input(b"\0"), input(b"\0"), input(b"end\0")];
    objects[2].sections[1].align = 8;
    for o in &mut objects[1..3] {
        o.relas.push(reference(0));
    }
    let bytes = b"start\0\0\0\0end\0";
    let p = mixed(&objects, bytes).unwrap();
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE + 6));
    assert_eq!(p.resolve(2, &reference(0)), Some(BASE + 8));
    let mut bad = *bytes;
    bad[7] = 9;
    assert!(matches!(mixed(&objects, &bad), Err(Error::Contradiction(_))));

    // The same bytes across a reversed run boundary have just the
    // strongest copy. Both references then need that address.
    objects.swap(0, 3);
    let p = mixed(&objects, bytes).unwrap();
    for file in 1..3 {
        assert_eq!(p.resolve(file, &reference(0)), Some(BASE + 8));
    }
}

#[test]
fn retired_fixed_width_constants_never_satisfy_current_references() {
    let mut objects = [fixed(b"12345678", 8), fixed(b"ABCDEFGH", 8)];
    for obj in &mut objects {
        obj.sections[1].name = b".rodata.cst8";
        obj.relas.push(reference(0));
    }
    let retired = [((0, 1), b"ABCDEFGH".as_slice())].into();
    let run = |data: &[u8]| {
        let mut out = output(data);
        out.sections[1] = Section { flags: 2, align: 8, entsize: 0, ..out.sections[1] };
        bald_validate_merge::check_pool(&objects, &out, &BTreeSet::new(), 0, false, &retired, None)
    };
    let mut p = run(b"ABCDEFGH").unwrap();
    // Two objects originally shared one atom. Only one moved and changed.
    p.redirect(&objects, &[((0, 1), (3, BASE + 128))].into()).unwrap();
    assert_eq!(p.resolve(0, &reference(0)), Some(BASE + 128));
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE));
    for wrong in [b"ABCDEFG!".as_slice(), b"ABCDEFGH12345678"] {
        assert!(matches!(run(wrong), Err(Error::Contradiction(_))));
    }
}

#[test]
fn aligned_constants_can_also_occur_inside_required_strings_and_larger_constants() {
    let mut objects = [
        input(b"ninja_dyndep_version\0"),
        fixed(b"ninja_dyndep_ver", 16),
        fixed(&[0; 8], 8),
        fixed(b"12345678\0\0\0\0\0\0\0\0", 16),
    ];
    let r = reference(0);
    for o in &mut objects {
        o.relas.push(r);
    }
    let mut bytes = [0; 72];
    bytes[..36].copy_from_slice(b"ninja_dyndep_verninja_dyndep_version");
    bytes[48..56].copy_from_slice(b"12345678");
    let p = mixed(&objects, &bytes).unwrap();
    for (i, pos) in [16, 0, 64, 48].into_iter().enumerate() {
        assert_eq!(p.resolve(i, &r), Some(BASE + pos));
    }
    // A reference cannot borrow bytes from the middle of another live atom.
    assert!(mixed(&objects, &bytes[16..]).is_err());
    assert!(mixed(&objects, &bytes[..64]).is_err());
    bytes[64] = 1;
    assert!(mixed(&objects, &bytes).is_err());
}

#[test]
fn embedded_switch_table_requires_a_live_rip_relative_base_and_first_row() {
    let mut obj = input(b"ab\0c\0");
    obj.sections[2].name = b".rodata";
    obj.sections[2].flags = 2;
    obj.sections.push(Section {
        name: b".text",
        flags: 6,
        data: &[0x48, 0x8d, 0x0d, 0, 0, 0, 0],
        size: 7,
        ..obj.sections[2]
    });
    obj.symbols.push(Symbol { name: b".L.str", value: 3, size: 2, kind: 1, ..obj.symbols[1] });
    obj.symbols.push(Symbol { section: 2, ..obj.symbols[1] });
    let first = Rela { offset: 8, kind: 2, ..reference(0) };
    let row = Rela { offset: 12, kind: 2, symbol: 2, ..reference(4) };
    let lea = Rela { section: 3, offset: 3, kind: 2, symbol: 3, ..reference(4) };
    obj.relas = vec![first, row, lea];
    let bytes = b"c\0ab\0";
    let p = pool(&obj, &output(bytes)).unwrap();
    assert_eq!(p.resolve(0, &row), Some(BASE));
    assert!(check(std::slice::from_ref(&obj), &output(bytes), &BTreeSet::from([(0, 3)]), 0, false).is_err());
    for (i, r) in [
        (0, Rela { kind: 1, ..first }),
        (1, Rela { addend: 8, ..row }),
        (2, Rela { addend: 0, ..lea }),
        (2, Rela { offset: 2, ..lea }),
    ] {
        let saved = obj.relas[i];
        obj.relas[i] = r;
        assert!(matches!(pool(&obj, &output(bytes)), Err(Error::Unsupported(_))));
        obj.relas[i] = saved;
    }
    // The first row can also name a private standalone C string.
    obj.sections.push(Section { data: b"key\0", size: 4, ..obj.sections[2] });
    obj.symbols.push(Symbol { section: 4, ..obj.symbols[1] });
    obj.relas[0].symbol = 4;
    assert_eq!(pool(&obj, &output(bytes)).unwrap().resolve(0, &row), Some(BASE));
    for invalid in [b"keys", b"k\0y\0"] {
        obj.sections[4].data = invalid;
        assert!(matches!(pool(&obj, &output(bytes)), Err(Error::Unsupported(_))));
    }
    obj.sections[4].data = b"key\0";
    obj.sections[3].data = &[0x48, 0x8b, 0x0d, 0, 0, 0, 0];
    assert!(matches!(pool(&obj, &output(bytes)), Err(Error::Unsupported(_))));
}

#[test]
fn changed_boundaries_do_not_expose_retired_addresses_as_live() {
    let old = b"old\0";
    let mut objects = [input(b"ripe\0orange\0"), input(old)];
    let named = Rela { symbol: 2, offset: 8, ..reference(1) };
    let section = reference(9);
    objects[0].symbols.push(Symbol { name: b"fruit", kind: 1, bind: 1, value: 5, size: 7, ..objects[0].symbols[1] });
    objects[0].relas.extend([named, section]);
    objects[1].relas.push(reference(0));
    let run = |objs: &[Elf<'_>]| {
        bald_validate_merge::check_pool(
            objs,
            &output(old),
            &BTreeSet::new(),
            0,
            false,
            &[((0, 1), old.as_slice())].into(),
            None,
        )
    };
    let mut p = run(&objects).unwrap();
    assert_eq!((p.bytes, p.sections, p.output_size), (16, 2, 4));
    assert_eq!(p.resolve(0, &named), None);
    assert_eq!(p.resolve(0, &section), None);
    assert!(p.symbols.is_empty());
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE));
    assert!(matches!(p.redirect(&objects, &Default::default()), Err(Error::Contradiction(_))));
    p.redirect(&objects, &[((0, 1), (3, BASE + 64))].into()).unwrap();
    assert_eq!(p.resolve(0, &named), Some(BASE + 69));
    assert_eq!(p.resolve(0, &section), Some(BASE + 64));
    assert_eq!(p.symbols[&(0, 1, 5)], (3, BASE + 69));
    assert_eq!(p.resolve(1, &reference(0)), Some(BASE));
    // Boundaries in the current input govern eligibility, even before
    // the whole-section address is known.
    objects[0].relas[0].addend = 7;
    assert!(matches!(run(&objects), Err(Error::Unsupported(_))));
    objects[0].relas[0] = named;
    objects[0].symbols[2].size = 8;
    assert!(matches!(run(&objects), Err(Error::Unsupported(_))));
    objects[0].symbols[2].size = 7;
    objects[0].sections[1].data = b"ripe\0orange!";
    assert!(matches!(run(&objects), Err(Error::Unsupported(_))));
}

#[test]
fn split_zero_in_a_padded_gap_needs_its_own_ordered_witness() {
    let mut objects = [
        input(b"abcdefghijk\0"),
        fixed(&[0; 8], 8),
        fixed(b"ABCDEFGHIJKLMNOP", 16),
        fixed(&[0; 8], 8),
        input(b"end\0"),
    ];
    objects[1].sections[1].align = 4;
    for file in [1, 3] {
        objects[file].relas.push(reference(0));
    }
    let mut bytes = [0; 60];
    bytes[..11].copy_from_slice(b"abcdefghijk");
    bytes[32..48].copy_from_slice(b"ABCDEFGHIJKLMNOP");
    bytes[56..].copy_from_slice(b"end\0");
    let pool = mixed(&objects, &bytes).unwrap();
    assert_eq!(pool.resolve(1, &reference(0)), Some(BASE + 12));
    assert_eq!(pool.resolve(3, &reference(0)), Some(BASE + 48));
    for at in 12..32 {
        let mut corrupt = bytes;
        corrupt[at] = 1;
        assert!(matches!(mixed(&objects, &corrupt), Err(Error::Contradiction(_))));
    }
    objects.swap(1, 2);
    assert!(mixed(&objects, &bytes).is_err());
}

#[test]
fn a_run_boundary_before_a_zero_cannot_also_supply_trailing_fill() {
    let mut objects = [
        input(b"abcdefghijklmn\0"),
        fixed(&[0; 8], 8),
        fixed(&[0; 16], 16),
        input(b"end\0"),
        fixed(b"ABCDEFGHIJKLMNOP", 16),
    ];
    for file in [1, 2] {
        objects[file].relas.push(reference(0));
    }
    let mut bytes = [0; 68];
    bytes[..14].copy_from_slice(b"abcdefghijklmn");
    bytes[32..48].copy_from_slice(b"ABCDEFGHIJKLMNOP");
    bytes[64..].copy_from_slice(b"end\0");
    let pool = mixed(&objects, &bytes).unwrap();
    assert_eq!(pool.resolve(1, &reference(0)), Some(BASE + 16));
    assert_eq!(pool.resolve(2, &reference(0)), Some(BASE + 48));
    // Without the reversed order, both widths fit both gaps.
    objects.rotate_right(1);
    assert!(matches!(mixed(&objects, &bytes), Err(Error::Unsupported(_))));
}

#[test]
fn a_zero_hidden_by_the_next_alignment_requires_the_whole_order() {
    // Two equally aligned runs, each with enough ordinary fill for a zero.
    // Their nonzero neighbours are in classes 15 and 30 respectively.
    let mut objects = [
        input(b"0098\0"),
        fixed(&[0; 8], 8),
        fixed(b"0000000000000025", 16),
        input(b"0031\0"),
        fixed(b"0000000000000045", 16),
        fixed(&[0; 8], 8),
    ];
    objects[1].sections[1].align = 4;
    let mut bytes = [0; 64];
    bytes[..4].copy_from_slice(b"0098");
    bytes[16..32].copy_from_slice(b"0000000000000025");
    bytes[32..36].copy_from_slice(b"0031");
    bytes[48..64].copy_from_slice(b"0000000000000045");
    for i in [1, 5] {
        objects[i].relas.push(reference(0));
    }
    let pool = mixed(&objects, &bytes).unwrap();
    for i in [1, 5] {
        assert_eq!(pool.resolve(i, &reference(0)), Some(BASE + 8));
    }
    for i in 0..bytes.len() {
        let mut damaged = bytes;
        damaged[i] ^= 0x80;
        assert!(mixed(&objects, &damaged).is_err(), "{i}");
    }
    // A local witness in the first run alone is insufficient. The
    // independent second run must still be ordered, even on an unused value.
    objects.swap(3, 4);
    assert!(matches!(mixed(&objects, &bytes), Err(Error::Unsupported(_))));
    objects.swap(3, 4);
    objects.swap(1, 2);
    assert!(matches!(mixed(&objects, &bytes), Err(Error::Unsupported(_))));
    objects.swap(1, 2);
    // The smaller grouping must be ruled out by the observed order.
    assert!(matches!(mixed(&objects[..3], &bytes[..32]), Err(Error::Unsupported(_))));
}

#[test]
fn a_late_private_constant_can_use_either_independently_verified_copy() {
    let mut objects = [input(b"abc\0"), fixed(b"Some", 4), fixed(b"Some", 4), fixed(b"Some", 4)];
    objects[2].sections[1].align = 8;
    let r = Rela { kind: 2, ..reference(-4) };
    for o in &mut objects[1..] {
        o.sections[2].flags = 6;
        o.symbols[1] = Symbol { name: b".Lanon.1", kind: 1, size: 4, ..o.symbols[1] };
        o.relas.push(r);
    }
    let bytes = b"abc\0SomeSome";
    let pool = mixed(&objects, bytes).unwrap();
    let target = |file, delta: i32| pool.field(file, &r, BASE, &delta.to_le_bytes()).unwrap();
    assert_eq!(target(1, 4), BASE + 4); // the second copy does not exist yet
    assert_eq!(target(2, 0), BASE + 8); // the first one is misaligned
    assert_eq!(target(3, 0), BASE + 4);
    assert_eq!(target(3, 4), BASE + 8);
    assert_ne!(target(3, 3), BASE + 7); // interior byte
    assert!(mixed(&objects, b"abc\0SomeSoma").is_err());
    objects[3].relas.push(Rela { offset: 4, ..r });
    assert_eq!(mixed(&objects, bytes).unwrap().field(3, &r, BASE, &4i32.to_le_bytes()), Some(BASE + 4));
}

#[test]
fn ordered_zero_copies_need_separate_aligned_witnesses() {
    // The three strings and the zeroes belong to group 15. The last
    // constant is in group 30, ruling out the 16-group ordering.
    let mut objects = [
        input(b"006\0"),
        fixed(&[0; 8], 8),
        input(b"031\0"),
        fixed(&[0; 8], 8),
        input(b"035\0"),
        fixed(b"0000000000000045", 16),
    ];
    objects[1].sections[1].align = 4;
    for i in [1, 3] {
        objects[i].relas.push(reference(0));
    }
    let mut bytes = [0; 48];
    bytes[..4].copy_from_slice(b"006\0");
    bytes[12..16].copy_from_slice(b"031\0");
    bytes[24..28].copy_from_slice(b"035\0");
    bytes[32..].copy_from_slice(b"0000000000000045");
    let pool = mixed(&objects, &bytes).unwrap();
    assert_eq!(pool.resolve(1, &reference(0)), Some(BASE + 4));
    assert_eq!(pool.resolve(3, &reference(0)), Some(BASE + 16));
    for i in 0..bytes.len() {
        let mut bad = bytes;
        bad[i] ^= 0x80;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
    objects[1].sections[1].align = 8;
    assert!(mixed(&objects, &bytes).is_err());
}

#[test]
fn a_zero_before_trailing_fill_can_serve_two_weaker_alignments() {
    // Group 15 has room for an eight-byte zero and four bytes of fill
    // before the 16-aligned neighbour. The third request needs a new copy.
    let mut objects = [
        input(b"006\0"),
        fixed(&[0; 8], 8),
        fixed(b"0000000000000025", 16),
        fixed(&[0; 8], 8),
        fixed(&[0; 8], 8),
        input(b"031\0"),
        fixed(b"0000000000000045", 16),
    ];
    objects[1].sections[1].align = 1;
    objects[3].sections[1].align = 4;
    for i in [1, 3, 4] {
        objects[i].relas.push(reference(0));
    }
    let mut bytes = [0; 64];
    bytes[..4].copy_from_slice(b"006\0");
    bytes[16..32].copy_from_slice(b"0000000000000025");
    bytes[40..44].copy_from_slice(b"031\0");
    bytes[48..].copy_from_slice(b"0000000000000045");
    let pool = mixed(&objects, &bytes).unwrap();
    for (file, offset) in [(1, 4), (3, 4), (4, 32)] {
        assert_eq!(pool.resolve(file, &reference(0)), Some(BASE + offset));
    }
    for i in 0..bytes.len() {
        let mut bad = bytes;
        bad[i] ^= 0x80;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
}

#[test]
fn adjacent_zero_copies_in_one_gap_need_both_alignments() {
    // Group 15 has no nonzero separator between the two copies.
    // Group 30 rules out the 16-class ordering.
    let mut objects =
        [input(b"006\0"), fixed(&[0; 8], 8), fixed(&[0; 8], 8), input(b"031\0"), fixed(b"0000000000000045", 16)];
    objects[1].sections[1].align = 4;
    for i in [1, 2] {
        objects[i].relas.push(reference(0));
    }
    let mut bytes = [0; 48];
    bytes[..4].copy_from_slice(b"006\0");
    bytes[24..28].copy_from_slice(b"031\0");
    bytes[32..].copy_from_slice(b"0000000000000045");
    let pool = mixed(&objects, &bytes).unwrap();
    assert_eq!(pool.resolve(1, &reference(0)), Some(BASE + 4));
    assert_eq!(pool.resolve(2, &reference(0)), Some(BASE + 16));
    for i in 4..24 {
        let mut bad = bytes;
        bad[i] = 1;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
    // The same bytes are also a plausible single-copy layout with
    // leading fill. An eight-aligned request cannot use offset four.
    objects.swap(1, 2);
    let other = mixed(&objects, &bytes).unwrap();
    assert_eq!(other.resolve(1, &reference(0)), Some(BASE + 16));
}

#[test]
fn a_zero_starting_a_class_can_have_padding_on_both_sides() {
    // Group 14 ends at 13. Group 15 must start at 16, so the eight
    // bytes just before its next 16-aligned atom are still padding.
    // The other gap, before the group 23 string, also fits either size.
    let mut objects = [
        input(b"000000000005\0"),
        fixed(&[0; 8], 8),
        fixed(b"0000000000000025", 16),
        input(b"031\0"),
        fixed(&[0; 16], 16),
        input(b"010\0"),
    ];
    objects[4].sections[1].align = 8;
    for i in [1, 4] {
        objects[i].relas.push(reference(0));
    }
    let mut bytes = [0; 76];
    bytes[..12].copy_from_slice(b"000000000005");
    bytes[32..48].copy_from_slice(b"0000000000000025");
    bytes[48..52].copy_from_slice(b"031\0");
    bytes[72..].copy_from_slice(b"010\0");
    let pool = mixed(&objects, &bytes).unwrap();
    assert_eq!(pool.resolve(1, &reference(0)), Some(BASE + 16));
    assert_eq!(pool.resolve(4, &reference(0)), Some(BASE + 56));
    for i in (13..32).chain(52..72) {
        let mut bad = bytes;
        bad[i] = 1;
        assert!(mixed(&objects, &bad).is_err(), "{i}");
    }
}

#[test]
fn two_byte_strings_split_only_on_aligned_zero_code_units() {
    fn strings(bytes: &[u8]) -> Elf<'_> {
        let mut obj = input(bytes);
        obj.sections[1] = Section { name: b".rodata.str2.2", align: 2, entsize: 2, ..obj.sections[1] };
        obj
    }
    let mut obj = strings(b"A\0\0\x01\0\0B\0\0\0");
    let out = b"B\0\0\0A\0\0\x01\0\0";
    for (start, dest, length) in [(0, 4, 6), (6, 0, 4)] {
        for i in 0..length {
            let r = reference(start + i);
            obj.relas = vec![r];
            let result = mixed(std::slice::from_ref(&obj), out).unwrap();
            assert_eq!(result.resolve(0, &r).unwrap().wrapping_add_signed(r.addend), BASE + dest + i as u64);
        }
    }
    for bad in [b"A\0".as_slice(), b"A\0\0", b"A\0B\0"] {
        assert!(matches!(mixed(&[strings(bad)], out), Err(Error::Unsupported(_))));
    }
    let mut damaged = *out;
    damaged[9] = 1;
    assert!(matches!(mixed(&[obj], &damaged), Err(Error::Contradiction(_))));
}

#[test]
fn relative_array_requires_a_complete_record_for_every_pointer() {
    let mut obj = fixed(b"Zero", 4);
    obj.sections[2] = Section { name: b".rodata.names.rel", align: 4, flags: 2, ..obj.sections[2] };
    obj.symbols.push(Symbol { name: b".Lobj", kind: 1, size: 4, ..obj.symbols[1] });
    obj.relas = (0..4).map(|i| Rela { offset: i * 4, symbol: 2, kind: 2, ..reference(i as i64 * 4) }).collect();
    let run = |obj: &Elf<'_>| mixed(std::slice::from_ref(obj), b"Zero");
    let table = run(&obj).unwrap();
    for r in &obj.relas {
        assert_eq!(table.resolve(0, r), Some(BASE));
    }
    let first = obj.relas[0];
    for bad in [Rela { addend: 1, ..first }, Rela { offset: 4, ..first }, Rela { kind: 1, ..first }] {
        obj.relas[0] = bad;
        assert!(matches!(run(&obj), Err(Error::Unsupported(_))));
    }
    obj.relas.remove(0);
    assert!(matches!(run(&obj), Err(Error::Unsupported(_))));
}

#[test]
fn lea_can_form_the_exact_end_of_a_local_fixed_object() {
    let data = b"12345678";
    let run = |opcode, size, addend| {
        let mut obj = fixed(data, 8);
        let bytes = [0x48, opcode, 0x35, 0, 0, 0, 0];
        obj.sections[2] = Section { name: b".text", flags: 6, data: &bytes, size: 7, ..obj.sections[2] };
        obj.symbols.push(Symbol { name: b".Lanon", kind: 1, size, ..obj.symbols[1] });
        let r = Rela { offset: 3, symbol: 2, kind: 2, ..reference(addend) };
        obj.relas.push(r);
        mixed(&[obj], data).map(|p| p.resolve(0, &r))
    };
    assert_eq!(run(0x8d, 8, 4).unwrap(), Some(BASE));
    for result in [run(0x8b, 8, 4), run(0x8d, 8, 5), run(0x8d, 4, 4)] {
        assert!(matches!(result, Err(Error::Unsupported(_))));
    }
}

#[test]
fn wide_string_padding_can_request_alignment_for_a_live_zero_constant() {
    let mut wide = input(&[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    wide.sections[1] = Section { name: b".rodata.str4.16", align: 16, entsize: 4, ..wide.sections[1] };
    let mut objects = [wide, fixed(&[0; 4], 4)];
    objects[1].relas.push(reference(0));
    let mut bytes = [0; 20];
    bytes[0] = 7;
    let pool = mixed(&objects, &bytes).unwrap();
    assert_eq!(pool.resolve(1, &reference(0)), Some(BASE + 16));
    for i in 8..20 {
        let mut bad = bytes;
        bad[i] = 1;
        assert!(mixed(&objects, &bad).is_err());
    }
    objects[0].relas.push(reference(8));
    assert!(matches!(mixed(&objects,&bytes),Err(Error::Unsupported(s)) if s.contains("padding")));
}

#[test]
fn lea_forms_the_end_of_a_single_constant_or_whole_nonpreemptible_object() {
    let r = Rela { offset: 3, kind: 2, ..reference(0) };
    let lea = b"\x4c\x8d\x35\0\0\0\0";
    let run = |insn: &[u8], data: &[u8], sym| {
        let mut obj = fixed(data, 4);
        obj.sections[2] = Section { name: b".text", flags: 6, data: insn, size: insn.len() as u64, ..obj.sections[2] };
        obj.symbols[1] = sym;
        obj.relas.push(r);
        mixed(&[obj], data).map(|p| p.resolve(0, &r))
    };
    let section = input(b"").symbols[1];
    let hidden = Symbol { name: b"hidden", bind: 1, vis: 2, kind: 1, size: 4, ..section };
    for sym in [section, hidden] {
        assert_eq!(run(lea, b"Zero", sym).unwrap(), Some(BASE));
        for bad in [&lea[..6], b"\x4c\x8b\x35\0\0\0\0", b"\x4c\x8d\x34\0\0\0\0"] {
            assert!(matches!(run(bad, b"Zero", sym), Err(Error::Unsupported(_))));
        }
    }
    assert!(matches!(run(lea, b"ZeroNext", section), Err(Error::Unsupported(_))));
    assert!(matches!(run(lea, b"Zero", Symbol { vis: 0, ..hidden }), Err(Error::Unsupported(_))));
    let mut obj = input(b"a\0");
    obj.sections[2] = Section { name: b".text", flags: 6, data: lea, size: 7, ..obj.sections[2] };
    obj.symbols[1] = Symbol { name: b".Lstr", kind: 1, size: 2, ..section };
    let r = Rela { addend: -2, ..r };
    obj.relas.push(r);
    assert_eq!(pool(&obj, &output(b"a\0")).unwrap().resolve(0, &r), Some(BASE));
    obj.relas[0].addend += 1;
    assert!(matches!(pool(&obj, &output(b"a\0")), Err(Error::Unsupported(_))));
}

#[test]
fn relative_switch_array_cancels_each_row_before_computing_end_pointers() {
    let mut obj = fixed(b"Zero", 4);
    obj.sections[2] = Section { name: b".rodata..Lswitch.table.names.rel", align: 4, flags: 2, ..obj.sections[2] };
    obj.symbols.push(Symbol { name: b".Lanon", kind: 1, size: 4, ..obj.symbols[1] });
    obj.relas = (0..4).map(|i| Rela { offset: i * 4, symbol: 2, kind: 2, ..reference(i as i64 * 4 + 4) }).collect();
    let run = |obj: &Elf<'_>| mixed(std::slice::from_ref(obj), b"Zero");
    let table = run(&obj).unwrap();
    for r in &obj.relas {
        assert_eq!(table.resolve(0, r), Some(BASE));
    }
    obj.relas[1].addend += 1;
    assert!(matches!(run(&obj), Err(Error::Unsupported(_))));
    obj.relas.remove(1);
    assert!(matches!(run(&obj), Err(Error::Unsupported(_))));
}

#[test]
fn discarded_comdat_requires_a_complete_pc32_table_in_live_rodata() {
    let mut obj = input(b"ab\0c\0");
    obj.sections[2] = Section { name: b".rodata", align: 4, flags: 2, ..obj.sections[2] };
    obj.sections.push(Section {
        name: b".text.duplicate",
        flags: 0x206,
        data: &[0x48, 0x8d, 0x0d, 0, 0, 0, 0],
        size: 7,
        ..obj.sections[2]
    });
    obj.symbols.push(Symbol { name: b".L.str", value: 3, size: 2, kind: 1, ..obj.symbols[1] });
    obj.symbols.push(Symbol { section: 2, ..obj.symbols[1] });
    let first = Rela { offset: 4, kind: 2, ..reference(0) };
    let row = Rela { offset: 8, kind: 2, symbol: 2, ..reference(4) };
    let last = Rela { offset: 12, addend: 8, ..row };
    let lea = Rela { section: 3, offset: 3, kind: 2, symbol: 3, ..reference(0) };
    obj.relas = vec![first, last, row, lea];
    let check_tail =
        |obj: &Elf<'_>| check(std::slice::from_ref(obj), &output(b"c\0ab\0"), &BTreeSet::from([(0, 3)]), 0, false);
    assert_eq!(check_tail(&obj).unwrap().resolve(0, &last), Some(BASE));
    for (i, r) in [
        (0, Rela { kind: 1, ..first }),
        (1, Rela { offset: 8, ..last }),
        (2, Rela { addend: 0, ..row }),
        (3, Rela { addend: 4, ..lea }),
        (3, Rela { offset: 2, ..lea }),
    ] {
        let saved = obj.relas[i];
        obj.relas[i] = r;
        assert!(matches!(check_tail(&obj), Err(Error::Unsupported(_))));
        obj.relas[i] = saved;
    }
    obj.sections[3].flags = 6;
    assert!(matches!(check_tail(&obj), Err(Error::Unsupported(_))));
    obj.sections[3].flags = 0x206;
    obj.relas.remove(2);
    assert!(matches!(check_tail(&obj), Err(Error::Unsupported(_))));
}

#[test]
fn a_wider_constant_can_align_the_start_of_a_mixed_block() {
    let objects = [input(b"xyz\0"), fixed(b"ABCD", 4), fixed(b"abcdefgh", 8)];
    // The four-byte constant starts an eight-aligned block. The second
    // gap is its internal padding before the eight-byte constant.
    let data = b"xyz\0\0\0\0\0ABCD\0\0\0\0abcdefgh";
    mixed(&objects, data).unwrap();
    for i in 0..data.len() {
        let mut bad = *data;
        bad[i] ^= 0x80;
        assert!(matches!(mixed(&objects, &bad), Err(Error::Contradiction(_))), "{i}");
    }
    let two = [input(b"xyz\0"), fixed(b"ABCDEFGH", 4), fixed(b"abcdefgh", 8)];
    let extra = b"xyz\0\0\0\0\0ABCD\0\0\0\0EFGH\0\0\0\0abcdefgh";
    assert!(matches!(mixed(&two, extra), Err(Error::Contradiction(_))));
    // A consumed constant cannot justify a later gap, nor may the fill
    // extend past the next matching alignment boundary.
    for bad in [b"abcdefghxyz\0\0\0\0\0ABCD".as_slice(), b"xyz\0\0\0\0\0\0\0\0\0ABCDabcdefgh"] {
        assert!(matches!(mixed(&objects, bad), Err(Error::Contradiction(_))));
    }
}
