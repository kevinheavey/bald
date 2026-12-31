//! Absolute x86-64 fields in a debug section, including values at zero.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

#[test]
fn defined_zero_and_undefined_local_have_different_debug_values() {
    let Some(links) = AsmLinks::with_tools(&["clang"]) else { return };
    // The .reloc directives use symbol zero (undefined). The section
    // symbol for .debug_abbrev is defined and also has value zero.
    // Leave a sentinel after a narrow write and end on a four-byte field.
    let fields = links.obj(
        "fields",
        r#"
        .section .debug_abbrev,"",@progbits
        .Lzero: .byte 0
        .section .debug_info,"",@progbits
        .long .Lzero+17
        .long 0x12345678
        .quad .Lzero-4
        .long .Lzero+0xffffffff
        .long _start+7
        .quad _start-8
        .reloc ., R_X86_64_32, 29
        .long 0xcccccccc
        .reloc ., R_X86_64_64, 31
        .quad 0xdddddddddddddddd
        .long .Lzero+23
        .section .note.GNU-stack,"",@progbits
        "#,
    );
    for (driver, narrow, wide) in [("ld.bfd", 29, 31), ("ld.lld", 42, 42)] {
        let args = ["-z", "dead-reloc-in-nonalloc=.debug_info=42", "entry.o", &fields];
        links.link_to_ok(&links.bald(driver), "out", &args, false);
        let image = Image::read(&links.path("out"));
        let start = u32::try_from(image.symbol("_start")).unwrap();
        assert_eq!(
            image.words(".debug_info"),
            [17, 0x12345678, (-4i32) as u32, u32::MAX, u32::MAX, start + 7, start - 8, 0, narrow, wide, 0, 23],
            "{driver}",
        );
    }
}

#[test]
fn unsigned_debug_overflow_still_reports_the_field() {
    let Some(links) = AsmLinks::with_tools(&["clang"]) else { return };
    for addend in ["-1", "+0x100000000"] {
        let object = links.obj(
            "overflow",
            &format!(
                r#"
                .section .debug_abbrev,"",@progbits
                .Lzero: .byte 0
                .section .debug_info,"",@progbits
                .long .Lzero{addend}
                .quad 0
                .section .note.GNU-stack,"",@progbits
                "#
            ),
        );
        for driver in ["ld.bfd", "ld.lld"] {
            let result = links.link(&links.bald(driver), &["entry.o", &object]);
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(!result.status.success(), "{driver} accepted {addend}");
            for detail in [".debug_info+0x0", ".debug_abbrev", "out of range for R_X86_64_32"] {
                assert!(error.contains(detail), "{driver} {addend}: {error}");
            }
        }
    }
}

/// Like a DWARF 5 string-offset table. A run can name the same string
/// more than once, use an interior offset or go backwards.
#[test]
fn string_offsets_follow_the_merged_strings() {
    use std::fmt::Write;

    let Some(links) = AsmLinks::with_tools(&["clang"]) else { return };
    let mut source = String::from(".section .debug_str,\"MS\",@progbits,1\n");
    // Use each string's own label. A nonzero addend on the first
    // label can keep a local symbol that denotes only that one string.
    for i in 0..289 {
        writeln!(source, ".Ls{i}: .asciz \"name{:03}\"", i % 73).unwrap();
    }
    source.push_str(".section .debug_str_offsets,\"\",@progbits\n.long .Lend-.-4\n.short 5,0\n");
    let mut expected = Vec::new();
    for i in 0..289 {
        let n = if i < 145 { i } else { 288 - i };
        let skip = usize::from(i == 141);
        writeln!(source, ".long .Ls{n}+{skip}").unwrap();
        expected.push(format!("name{:03}\0", n % 73)[skip..].to_owned());
    }
    source.push_str(".Lend:\n.section .note.GNU-stack,\"\",@progbits\n");
    let object = links.obj("offsets", &source);
    for driver in ["ld.bfd", "ld.lld"] {
        links.link_to_ok(&links.bald(driver), "out", &["entry.o", &object], false);
        let image = Image::read(&links.path("out"));
        let strings = image.contents(image.expect(".debug_str"));
        let words = image.words(".debug_str_offsets");
        assert_eq!(words.len(), 2 + expected.len());
        assert_eq!(&words[..2], &[1160, 5]);
        for (&word, name) in words[2..].iter().zip(&expected) {
            assert!(strings[word as usize..].starts_with(name.as_bytes()), "{driver}: {word} for {name}");
        }
    }
}

#[test]
fn overflow_after_a_run_of_merged_words_keeps_its_offset() {
    let Some(links) = AsmLinks::with_tools(&["clang"]) else { return };
    let fields = links.obj(
        "mixed",
        r#"
        .section .debug_str,"MS",@progbits,1
        .Ltext: .asciz "a"
        .section .debug_abbrev,"",@progbits
        .Lzero: .byte 0
        .section .debug_info,"",@progbits
        .rept 130
        .long .Ltext
        .endr
        .long .Lzero+0x100000000
        .quad .Ltext
        .section .note.GNU-stack,"",@progbits
        "#,
    );
    for driver in ["ld.bfd", "ld.lld"] {
        let result = links.link(&links.bald(driver), &["entry.o", &fields]);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success(), "{driver}");
        for detail in [".debug_info+0x208", ".debug_abbrev", "out of range for R_X86_64_32"] {
            assert!(error.contains(detail), "{driver} {error}");
        }
    }
}

/// GCC emits variable-length records before and between string fields.
/// Neither the other relocations nor the gaps belong to the run.
#[test]
fn string_fields_between_debug_records_keep_their_gaps() {
    let Some(links) = AsmLinks::with_tools(&["clang"]) else { return };
    let object = links.obj(
        "records",
        r#"
        .section .debug_str,"MS",@progbits,1
        .Ltext: .asciz "brown"
        .Lother: .asciz "blue"
        .section .debug_abbrev,"",@progbits
        .Lzero: .byte 0
        .section .debug_info,"",@progbits
        .long .Lzero+7
        .long _start
        .rept 6
        .long .Lzero+9
        .endr
        .rept 142
        .long .Ltext
        .long 0xdecafbad
        .long .Lother
        .long .Ltext+3
        .endr
        .quad _start+4
        .section .note.GNU-stack,"",@progbits
        "#,
    );
    for driver in ["ld.bfd", "ld.lld"] {
        links.link_to_ok(&links.bald(driver), "out", &["entry.o", &object], false);
        let image = Image::read(&links.path("out"));
        let start = u32::try_from(image.symbol("_start")).unwrap();
        let strings = image.contents(image.expect(".debug_str"));
        let words = image.words(".debug_info");
        assert_eq!(&words[..8], &[7, start, 9, 9, 9, 9, 9, 9]);
        let (fields, last) = words[8..].split_at(142 * 4);
        for row in fields.as_chunks::<4>().0 {
            assert!(strings[row[0] as usize..].starts_with(b"brown\0"));
            assert_eq!(row[1], 0xdecafbad);
            assert!(strings[row[2] as usize..].starts_with(b"blue\0"));
            assert!(strings[row[3] as usize..].starts_with(b"wn\0"));
        }
        assert_eq!(last, &[start + 4, 0]);
    }
}

/// A large DWARF 5 table can name the strings in input order for
/// hundreds of entries before the first irregular reference.
#[test]
fn string_offsets_resume_at_an_interior_reference() {
    let Some(links) = AsmLinks::with_tools(&["clang"]) else { return };
    let object = links.obj(
        "ordered",
        r#"
        .section .debug_str,"MS",@progbits,1
        .rept 100
        .asciz "one"
        .asciz "two"
        .endr
        # Reach the threshold for deferring the string table.
        .rept 65536
        .asciz "filler"
        .endr
        .section .debug_str_offsets,"",@progbits
        .long .Lend-.-4
        .short 5,0
        .set n,0
        .rept 129
        .reloc ., R_X86_64_32, .debug_str+n
        .long 0
        .set n,n+4
        .endr
        .reloc ., R_X86_64_32, .debug_str+517
        .long 0
        .reloc ., R_X86_64_32, .debug_str+4
        .long 0
        .reloc ., R_X86_64_32, .debug_str+800
        .long 0
        .Lend:
        .section .note.GNU-stack,"",@progbits
        "#,
    );
    for driver in ["ld.bfd", "ld.lld"] {
        links.link_to_ok(&links.bald(driver), "out", &["entry.o", &object], false);
        let image = Image::read(&links.path("out"));
        let strings = image.contents(image.expect(".debug_str"));
        let words = image.words(".debug_str_offsets");
        assert_eq!(words.len(), 134);
        assert_eq!(&words[..2], &[532, 5]);
        for (i, &word) in words[2..].iter().enumerate() {
            let name = match i {
                129 => "wo\0",
                130 => "two\0",
                131 => "filler\0",
                _ if i % 2 == 0 => "one\0",
                _ => "two\0",
            };
            assert!(strings[word as usize..].starts_with(name.as_bytes()), "{driver} at {i}");
        }
    }
}

/// A debug DIE can mix local string references and ordinary addresses.
/// Cover a second merged section and a suffix after a run of exact hits.
#[test]
fn string_addresses_survive_interleaved_debug_fields() {
    let Some(links) = AsmLinks::with_tools(&["clang"]) else { return };
    let object = links.obj(
        "interleaved",
        r#"
        .section .debug_str,"MS",@progbits,1
        .rept 32769
        .asciz "first"
        .asciz "other"
        .endr
        .section .debug_line_str,"MS",@progbits,1
        .asciz "line"
        .section .debug_info,"",@progbits
        .set n,6
        .rept 130
        .reloc ., R_X86_64_32, .debug_str+n
        .long 0
        .quad _start+4
        .reloc ., R_X86_64_32, .debug_str+n-6
        .long 0
        .long _start+7
        .set n,n+12
        .endr
        .reloc ., R_X86_64_32, .debug_line_str+1
        .long 0
        .reloc ., R_X86_64_32, .debug_str+8
        .long 0
        .section .note.GNU-stack,"",@progbits
        "#,
    );
    for driver in ["ld.bfd", "ld.lld"] {
        links.link_to_ok(&links.bald(driver), "out", &["entry.o", &object], false);
        let image = Image::read(&links.path("out"));
        let start = u32::try_from(image.symbol("_start")).unwrap();
        let data = image.contents(image.expect(".debug_str"));
        let lines = image.contents(image.expect(".debug_line_str"));
        let words = image.words(".debug_info");
        assert_eq!(words.len(), 652);
        for block in words[..650].as_chunks::<5>().0 {
            assert!(data[block[0] as usize..].starts_with(b"other\0"));
            assert_eq!(&block[1..3], &[start + 4, 0]);
            assert!(data[block[3] as usize..].starts_with(b"first\0"));
            assert_eq!(block[4], start + 7);
        }
        assert!(lines[words[650] as usize..].starts_with(b"ine\0"));
        assert!(data[words[651] as usize..].starts_with(b"her\0"));
    }
}
