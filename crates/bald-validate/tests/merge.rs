#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link};

#[test]
fn pooled_addresses_are_checked_even_when_both_strings_are_valid() {
    let dir = tempfile::tempdir().unwrap();
    let input = assemble(
        dir.path(),
        "entry.o",
        r#"
        .section .rodata.str1.1,"aMS",@progbits,1
        .Lfirst: .asciz "first"
        .Lhost: .asciz "hello"
        .Ldup: .asciz "hello"
        .Ltail: .asciz "lo"
        .text
        .globl _start
        _start:
            mov $.Lfirst,%edi
            mov $.Lhost,%edi
            mov $.Ldup,%edi
            lea .Lhost+1(%rip),%rax
            lea .Ltail(%rip),%rax
            ret
        .data
            .quad .Lfirst, .Lhost, .Ldup, .Ltail
            .quad .rodata.str1.1+13, .Ltail+1
        "#,
    );
    for stripped in [false, true] {
        let options = Options { stripped, ..Options::default() };
        let good = link(dir.path(), &["entry.o"], false, stripped);
        let report = validate(&options, &[&input], &good).unwrap();
        assert_eq!((report.sections, report.fields, report.bytes), (3, 11, 21 + 30 + 48));
        let out = parse(&good).unwrap();
        let section = |name| out.sections.iter().find(|s| s.name == name).unwrap();
        let data = section(b".data".as_slice());
        let pointer = |i: usize| &data.data[i * 8..i * 8 + 8];
        assert_ne!(pointer(0), pointer(1));
        assert_eq!(pointer(1), pointer(2));
        for n in 1..6 {
            let at = data.offset as usize + n * 8;
            let mut bad = good.clone();
            bad[at..at + 8].copy_from_slice(pointer(0));
            let err = validate(&options, &[&input], &bad).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("expected target")), "{err}");
        }

        // Every stored string byte and terminator also needs a source.
        let pool = section(b".rodata".as_slice());
        for i in 0..pool.data.len() {
            let mut bad = good.clone();
            bad[pool.offset as usize + i] ^= 0x80;
            assert!(matches!(validate(&options, &[&input], &bad), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn mixed_object_symbols_and_cross_object_fields_have_independent_addresses() {
    let dir = tempfile::tempdir().unwrap();
    let entry = assemble(
        dir.path(),
        "entry.o",
        r#"
        .text
        .globl _start
        _start: lea wide(%rip),%rax
        ret
        .data
        .quad plain, wide+4, aligned
        .section .rodata,"a",@progbits
        .byte 1,2,3,4
        "#,
    );
    let strings = assemble(
        dir.path(),
        "strings.o",
        r#"
        .section .rodata.str1.1,"aMS",@progbits,1
        .globl plain
        .type plain,@object
        plain: .asciz "elm"
        .size plain,.-plain
        .section .rodata.str1.8,"aMS",@progbits,1
        .balign 8
        .globl aligned
        .type aligned,@object
        aligned: .asciz "pine"
        .size aligned,.-aligned
        .section .rodata.str4.4,"aMS",@progbits,4
        .balign 4
        .globl wide
        .type wide,@object
        wide: .long 97,98,0
        .size wide,.-wide
        "#,
    );
    let inputs = [entry.as_slice(), strings.as_slice()];
    for stripped in [true, false] {
        let options = Options { stripped, ..Options::default() };
        let good = link(dir.path(), &["entry.o", "strings.o"], false, stripped);
        let coverage = validate(&options, &inputs, &good).unwrap();
        assert_eq!((coverage.fields, coverage.sections), (4, 6));
        let out = parse(&good).unwrap();
        let data = out.sections.iter().find(|s| s.name == b".data").unwrap();
        let at = data.offset as usize;
        let mut bad = good.clone();
        bad[at..at + 8].copy_from_slice(&data.data[16..24]);
        assert!(
            matches!(validate(&options,&inputs,&bad),Err(Error::Contradiction(s)) if s.contains("expected target"))
        );
        if stripped {
            continue;
        }
        // Change both the named definition and the dependent field to
        // point at an otherwise valid second string.
        let row = out.symbols.iter().position(|s| s.name == b"plain").unwrap();
        let symtab = out.sections.iter().find(|s| s.kind == 2).unwrap();
        let slot = symtab.offset as usize + row * 24 + 8;
        bad[slot..slot + 8].copy_from_slice(&data.data[16..24]);
        assert!(
            matches!(validate(&options,&inputs,&bad),Err(Error::Contradiction(s)) if s.contains("output definition"))
        );
    }
}

#[test]
fn constant_only_read_only_data_keeps_its_named_references() {
    let dir = tempfile::tempdir().unwrap();
    let input = assemble(
        dir.path(),
        "entry.o",
        r#"
        .section .rodata.cst4,"aM",@progbits,4
        .balign 4
        .globl _IO_stdin_used
        .type _IO_stdin_used,@object
        _IO_stdin_used: .long 0x20001
        .size _IO_stdin_used,4
        .text
        .globl _start
        _start: lea _IO_stdin_used(%rip),%rax
        ret
    "#,
    );
    let mut image = link(dir.path(), &["entry.o"], false, false);
    let options = Options::default();
    let coverage = validate(&options, &[&input], &image).unwrap();
    assert_eq!((coverage.sections, coverage.fields), (2, 1));
    let out = parse(&image).unwrap();
    let at = out.sections.iter().find(|s| s.name == b".rodata").unwrap().offset as usize;
    image[at] ^= 1;
    assert!(matches!(validate(&options, &[&input], &image), Err(Error::Contradiction(_))));
}

#[test]
fn matching_pointers_cannot_promote_alignment_fill_to_a_zero_constant() {
    let dir = tempfile::tempdir().unwrap();
    let input = assemble(
        dir.path(),
        "input.o",
        r#"
        .text
        .globl _start
        _start: ret
        .section .rodata.a,"aMS",@progbits,1
        .asciz "0098"
        .section .rodata.b,"aM",@progbits,8
        .balign 4
        .Lzero: .quad 0
        .section .rodata.c,"aM",@progbits,16
        .balign 16
        .ascii "0000000000000025"
        .section .rodata.d,"aMS",@progbits,1
        .asciz "0031"
        .section .rodata.e,"aM",@progbits,16
        .balign 16
        .ascii "0000000000000045"
        .section .rodata.f,"aM",@progbits,8
        .balign 8
        .Ldup: .quad 0
        .data
        .quad .Lzero, .Ldup+3
        "#,
    );
    // Supply a concrete valid layout, regardless of how the installed
    // linker orders its own mergeable sections.
    assemble(
        dir.path(),
        "image.o",
        r#"
        .text
        .globl _start
        _start: ret
        .section .rodata,"a",@progbits
        .balign 16
        .asciz "0098"
        .balign 8
        .Lzero: .quad 0
        .ascii "0000000000000025"
        .asciz "0031"
        .balign 16
        .ascii "0000000000000045"
        .data
        .quad .Lzero, .Lzero+3
        "#,
    );
    let image = link(dir.path(), &["image.o"], false, true);
    let options = Options { stripped: true, ..Options::default() };
    validate(&options, &[&input], &image).unwrap();
    let parsed = parse(&image).unwrap();
    let data = parsed.sections.iter().find(|s| s.name == b".data").unwrap();
    let ro = parsed.sections.iter().find(|s| s.name == b".rodata").unwrap();
    assert_eq!(ro.data[8..16], ro.data[40..48]);
    for mask in 1..4 {
        let mut bad = image.clone();
        for (i, offset) in [40, 43].into_iter().enumerate() {
            if mask & (1 << i) != 0 {
                let at = data.offset as usize + 8 * i;
                bad[at..at + 8].copy_from_slice(&(ro.addr + offset).to_le_bytes());
            }
        }
        let error = validate(&options, &[&input], &bad).unwrap_err();
        assert!(matches!(&error, Error::Contradiction(s) if s.contains("expected target")), "{error}");
    }
}

#[test]
fn named_zero_disambiguates_two_slots_without_using_the_relocated_words() {
    let dir = tempfile::tempdir().unwrap();
    let input = assemble(
        dir.path(),
        "input.o",
        r#"
.text
.globl _start
_start: ret
.section .rodata.a,"aM",@progbits,4
.p2align 2
.Lzero4: .long 0
.section .rodata.b,"aM",@progbits,8
.p2align 3
.type zero8,@object
.size zero8,8
zero8: .quad 0
.Lother: .quad 0
.section .rodata.c,"aMS",@progbits,1
.p2align 3
.asciz "abcdefghijklmno"
.asciz "9876543"
.data
.quad .Lzero4, zero8, .Lother+3
.section .note.GNU-stack,"",@progbits
"#,
    );
    // Either an aligned four-byte or eight-byte zero fits before each string.
    // Supply a known valid ordering independent of the local linker.
    assemble(
        dir.path(),
        "image.o",
        r#"
.text
.globl _start
_start: ret
.section .rodata,"a",@progbits
.p2align 3
.Lzero4: .long 0
.p2align 3
.asciz "abcdefghijklmno"
.type zero8,@object
.size zero8,8
zero8: .quad 0
.asciz "9876543"
.data
.quad .Lzero4, zero8, zero8+3
.section .note.GNU-stack,"",@progbits
"#,
    );
    let image = link(dir.path(), &["image.o"], false, false);
    let options = Options::default();
    assert_eq!(validate(&options, &[&input], &image).unwrap().fields, 3);
    let parsed = parse(&image).unwrap();
    let data = parsed.sections.iter().find(|s| s.name == b".data").unwrap();
    for offset in [0, 8, 16] {
        let mut bad = image.clone();
        bad[data.offset as usize + offset] ^= 1;
        assert!(
            matches!(validate(&options,&[&input],&bad),Err(Error::Contradiction(s)) if s.contains("expected target"))
        );
    }
}
