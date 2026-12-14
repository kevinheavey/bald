#![forbid(unsafe_code)]

// Handwritten ELF64 records, independent of the linker and GNU as.
use bald_validate_elf::{Elf, ReadError, Rela, Section, Segment, properties::check};

fn note(needed: bool, features: u32) -> Vec<u8> {
    let mut body = Vec::new();
    if needed {
        body.extend([0xb0008000, 4, 1, 0]);
    }
    if features != 0 {
        body.extend([0xc0000002, 4, features, 0]);
    }
    if body.is_empty() {
        return vec![];
    }
    let head = [4, body.len() as u32 * 4, 5, 0x00554e47];
    head.into_iter().chain(body).flat_map(u32::to_le_bytes).collect()
}

fn elf(bytes: &[u8], output: bool) -> Elf<'_> {
    let mut file = Elf {
        kind: if output { 2 } else { 1 },
        entry: 0,
        phoff: 0,
        sections: vec![],
        segments: vec![],
        symbols: vec![],
        relas: vec![],
    };
    if !bytes.is_empty() {
        let size = bytes.len() as u64;
        let addr = if output { 0x400200 } else { 0 };
        file.sections.push(Section {
            name: b".note.gnu.property",
            kind: 7,
            flags: 2,
            addr,
            offset: 512,
            size,
            align: 8,
            entsize: 0,
            link: 0,
            info: 0,
            data: bytes,
        });
        if output {
            for kind in [4, 0x6474e553] {
                file.segments.push(Segment {
                    kind,
                    flags: 4,
                    offset: 512,
                    vaddr: addr,
                    filesz: size,
                    memsz: size,
                    align: 8,
                });
            }
        }
    }
    file
}

#[test]
fn each_feature_requires_all_objects_but_a_requirement_survives_one() {
    // Enumerate all known feature bits over two objects. The expected
    // declaration is computed one guarantee at a time.
    for a in 0..32 {
        for b in 0..32 {
            let left = note(a >= 16, a % 16);
            let right = note(b >= 16, b % 16);
            let objects = [elf(&left, false), elf(&right, false)];
            let present = |bit| [a, b].iter().all(|n| n & bit != 0);
            let features = [1, 2, 4, 8].into_iter().filter(|&bit| present(bit)).sum();
            let needed = a.max(b) >= 16;
            let good = note(needed, features);
            check(&objects, &elf(&good, true)).unwrap();
            for wrong in [note(!needed, features), note(needed, features ^ 1)] {
                assert!(matches!(check(&objects, &elf(&wrong, true)), Err(ReadError::Malformed(_))));
            }
        }
    }
}

#[test]
fn every_note_byte_and_both_segment_views_matter() {
    let good = note(true, 3);
    let inputs = [elf(&good, false)];
    let reject = |image: Elf<'_>| assert!(matches!(check(&inputs, &image), Err(ReadError::Malformed(_))));
    for end in 0..good.len() {
        reject(elf(&good[..end], true));
    }
    for i in 0..good.len() {
        let mut bad = good.clone();
        bad[i] ^= 1;
        reject(elf(&bad, true));
    }
    let mut image = elf(&good, true);
    image.segments.reverse();
    check(&inputs, &image).unwrap();
    image.sections.push(image.sections[0]);
    reject(image);
    for index in 0..2 {
        let mut missing = elf(&good, true);
        missing.segments.remove(index);
        reject(missing);
        let mut duplicate = elf(&good, true);
        duplicate.segments.push(duplicate.segments[index]);
        reject(duplicate);
        for field in 0..6 {
            let mut image = elf(&good, true);
            let p = &mut image.segments[index];
            match field {
                0 => p.offset += 8,
                1 => p.vaddr += 8,
                2 => p.flags |= 2,
                3 => p.filesz -= 8,
                4 => p.memsz += 8,
                _ => p.align = 4,
            }
            reject(image);
        }
    }
}

#[test]
fn merge_notes_within_each_object_before_intersecting_features() {
    let good = note(false, 3);
    let repeated = good.repeat(2);
    check(&[elf(&repeated, false)], &elf(&good, true)).unwrap();
    assert!(matches!(check(&[elf(&good, false)], &elf(&repeated, true)), Err(ReadError::Malformed(_))));

    let split = [note(true, 1), note(false, 2)].concat();
    check(&[elf(&split, false)], &elf(&note(true, 3), true)).unwrap();
    let other = note(false, 6);
    let objects = [elf(&split, false), elf(&other, false)];
    check(&objects, &elf(&note(true, 2), true)).unwrap();
    assert!(matches!(check(&objects, &elf(&note(true, 3), true)), Err(ReadError::Malformed(_))));
}

#[test]
fn an_unannotated_input_cannot_hide_an_unknown_property_or_damaged_record() {
    let good = note(false, 3);
    let absent = elf(&[], true);
    check(&[elf(&good, false), elf(&[], false)], &absent).unwrap();
    let reject = |obj: Elf<'_>| {
        assert!(matches!(check(&[elf(&[], false), obj], &absent), Err(ReadError::Unsupported(_))));
    };
    for end in 1..good.len() {
        reject(elf(&good[..end], false));
    }
    reject(elf(&note(false, 16), false));
    for (field, value) in [(4, 0), (4, 15), (4, 32), (12, 0), (24, 16), (28, 1)] {
        let mut bad = good.repeat(2);
        bad[good.len() + field] = value;
        reject(elf(&bad, false));
    }
    for field in [16, 20, 28] {
        let mut bad = good.clone();
        bad[field] ^= 1;
        reject(elf(&bad, false));
    }
    let mut relocated = elf(&good, false);
    relocated.relas.push(Rela { section: 0, offset: 24, symbol: 0, kind: 2, addend: 0 });
    reject(relocated);
}

#[test]
fn zero_input_features_clear_the_property_and_leave_no_headers() {
    let mut zero = note(false, 1);
    zero[24] = 0;
    let good = note(false, 3);
    let inputs = [elf(&zero, false), elf(&good, false)];
    check(&inputs, &elf(&[], true)).unwrap();
    assert!(matches!(check(&inputs, &elf(&zero, true)), Err(ReadError::Malformed(_))));
    let mut stale = elf(&good, true);
    stale.sections.clear();
    assert!(matches!(check(&inputs, &stale), Err(ReadError::Malformed(_))));
}

#[test]
fn only_canonical_descriptors_and_sections_are_in_scope() {
    let good = note(true, 3);
    let image = elf(&good, true);
    let mut reversed = good.clone();
    reversed[16..].rotate_left(16);
    let mut duplicate = good.clone();
    duplicate.copy_within(16..32, 32);
    for bytes in [reversed, duplicate] {
        assert!(matches!(check(&[elf(&bytes, false)], &image), Err(ReadError::Unsupported(_))));
        assert!(matches!(check(&[elf(&good, false)], &elf(&bytes, true)), Err(ReadError::Malformed(_))));
    }
    for field in 0..9 {
        let mut output = elf(&good, true);
        let s = &mut output.sections[0];
        match field {
            0 => s.kind = 1,
            1 => s.flags |= 1,
            2 => s.align = 4,
            3 => s.entsize = 4,
            4 => s.link = 1,
            5 => s.info = 1,
            6 => s.addr += 4,
            7 => s.offset += 4,
            _ => s.size += 4,
        }
        assert!(matches!(check(&[elf(&good, false)], &output), Err(ReadError::Malformed(_))));
    }
}

#[test]
fn nonallocated_rust_input_note_still_participates() {
    let left = note(false, 3);
    let right = note(false, 1);
    let mut objects = [elf(&left, false), elf(&right, false)];
    objects[1].sections[0].flags = 0;
    let mut image = elf(&right, true);
    check(&objects, &image).unwrap();
    assert!(matches!(check(&objects, &elf(&left, true)), Err(ReadError::Malformed(_))));
    image.sections[0].flags = 0;
    assert!(matches!(check(&objects, &image), Err(ReadError::Malformed(_))));
    objects[1].sections[0].flags = 1;
    assert!(matches!(check(&objects, &elf(&right, true)), Err(ReadError::Unsupported(_))));
}
