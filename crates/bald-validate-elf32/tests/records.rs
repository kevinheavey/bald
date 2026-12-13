//! Hand-built ELF32 input and output, independent of any writer and
//! executable on hosts without a cross compiler. The sole call targets
//! _start itself. Its implicit addend is -4, its output displacement -5.
#![forbid(unsafe_code)]
use bald_validate_elf32::{validate_arm, validate_i386, validate_i386_reserved};

const NAMES: &[u8] = b"\0.text\0.strtab\0.symtab\0.rel.text\0.note.GNU-stack\0_start\0";
const IN_TEXT: usize = 52 + 6 * 40;
const OUT_TEXT: usize = 4096;
const ENTRY: u32 = 0x40_1000;

fn word(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn records(object: bool) -> Vec<u8> {
    let shoff = if object { 52 } else { 52 + 3 * 32 };
    let text = if object { IN_TEXT } else { OUT_TEXT };
    let names = text + 6;
    let symtab = text + 64;
    let rel = symtab + 32;
    let address = if object { 0 } else { ENTRY };
    let mut bytes = vec![0; rel + if object { 8 } else { 0 }];
    bytes[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    bytes[16] = if object { 1 } else { 2 };
    bytes[18] = 3;
    bytes[20] = 1;
    word(&mut bytes, 24, address);
    word(&mut bytes, 32, shoff as u32);
    bytes[40] = 52;
    bytes[46] = 40;
    bytes[48] = if object { 6 } else { 4 };
    bytes[50] = 2;
    if !object {
        bytes[28] = 52;
        bytes[42] = 32;
        bytes[44] = 3;
        for (i, words) in [
            [1, 0, 0x40_0000, 0x40_0000, shoff as u32, shoff as u32, 4, 4096],
            [1, 4096, ENTRY, ENTRY, 6, 6, 5, 4096],
            [0x6474_e551, 0, 0, 0, 0, 0, 6, 0],
        ]
        .into_iter()
        .enumerate()
        {
            for (j, w) in words.into_iter().enumerate() {
                word(&mut bytes, 52 + i * 32 + j * 4, w)
            }
        }
    }
    for (i, words) in [
        [1, 1, 6, address, text as u32, 6, 0, 0, 4, 0],
        [7, 3, 0, 0, names as u32, NAMES.len() as u32, 0, 0, 1, 0],
        [15, 2, 0, 0, symtab as u32, 32, 2, 1, 4, 16],
        [23, 9, 0x40, 0, rel as u32, 8, 3, 1, 4, 8],
        [33, 1, 0, 0, 0, 0, 0, 0, 1, 0],
    ]
    .into_iter()
    .take(if object { 5 } else { 3 })
    .enumerate()
    {
        for (j, w) in words.into_iter().enumerate() {
            word(&mut bytes, shoff + 40 * (i + 1) + 4 * j, w)
        }
    }
    bytes[text..text + 6].copy_from_slice(&[0xe8, if object { 0xfc } else { 0xfb }, 0xff, 0xff, 0xff, 0xc3]);
    bytes[names..names + NAMES.len()].copy_from_slice(NAMES);
    word(&mut bytes, symtab + 16, 49);
    word(&mut bytes, symtab + 20, address);
    word(&mut bytes, symtab + 24, 6);
    bytes[symtab + 28] = 0x12;
    bytes[symtab + 30] = 1;
    if object {
        word(&mut bytes, rel, 1);
        word(&mut bytes, rel + 4, 0x102);
    }
    bytes
}

#[test]
fn rejects_every_incomplete_record_prefix() {
    let input = records(true);
    let output = records(false);
    let report = validate_i386(&[&input], &output).unwrap();
    assert_eq!((report.sections, report.fields, report.bytes), (1, 1, 6));
    assert!(validate_arm(&[&input], &output).is_err());
    assert!(validate_i386_reserved(&[&input], &output).is_err());
    for end in 0..input.len() {
        assert!(validate_i386(&[&input[..end]], &output).is_err(), "input prefix {end}");
    }
    for end in 0..output.len() {
        assert!(validate_i386(&[&input], &output[..end]).is_err(), "output prefix {end}");
    }
}

#[test]
fn rejects_cross_table_indices_overlap_and_width_errors() {
    let input = records(true);
    let output = records(false);
    let symbol = IN_TEXT + 64 + 16;
    let rel = 52 + 40 * 4;
    for (at, value) in [
        (32, u32::MAX),
        (52 + 40 + 16, 52),
        (52 + 40 + 20, u32::MAX),
        (52 + 80 + 16, IN_TEXT as u32),
        (52 + 120 + 24, 1),
        (52 + 120 + 28, 2),
        (rel + 20, 7),
        (rel + 24, 2),
        (rel + 28, 5),
        (rel + 36, 24),
        (symbol, u32::MAX),
        (symbol + 12, 0xffff0012),
        (input.len() - 8, u32::MAX),
        (input.len() - 4, 0xffff_ff02),
    ] {
        let mut bad = input.clone();
        word(&mut bad, at, value);
        assert!(validate_i386(&[&bad], &output).is_err(), "input {at:#x}");
    }
    for (at, value) in [
        (28, 64),
        (32, 52),
        (52 + 16, 0xffff_ffff),
        (84 + 8, 0xffff_fffc),
        (84 + 20, 5),
        (148 + 40 + 12, 0xffff_fffc),
        (148 + 40 + 16, 0xffff_fffc),
        (148 + 40 + 20, 0xffff_ffff),
        (OUT_TEXT + 1, 0xffff_fffc),
        (OUT_TEXT + 64 + 20, ENTRY + 1),
    ] {
        let mut bad = output.clone();
        word(&mut bad, at, value);
        assert!(validate_i386(&[&input], &bad).is_err(), "output {at:#x}");
    }
}
