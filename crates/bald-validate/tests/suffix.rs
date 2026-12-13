#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use common::{assemble, link};
use std::path::Path;

const NAMES: [&str; 3] = ["entry.o", "left.o", "right.o"];

fn functions(dir: &Path, first: &str, left: u8, right: u8) -> [Vec<u8>; 3] {
    // Keep both providers live regardless of the first call. Equal section
    // names and the gaps before both bodies must not obscure their identity.
    let entry =
        format!(".section .text.entry,\"ax\"\n.globl _start\n_start: call {first}\ncall right\ncall left\nret\n");
    let body = |name: &str, n| {
        format!(".section .text.worker,\"ax\"\n.balign 32\n.globl {name}\n{name}: mov ${n},%eax\nret\n")
    };
    [
        assemble(dir, NAMES[0], &entry),
        assemble(dir, NAMES[1], &body("left", left)),
        assemble(dir, NAMES[2], &body("right", right)),
    ]
}

#[test]
fn repeated_suffixes_preserve_body_and_call_identity() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for stripped in [false, true] {
        let options = Options { stripped, gc_sections: true, ..Options::default() };
        for (a, b, target, reason) in [(4, 9, "left", "unrelocated byte"), (7, 7, "right", "expected target")] {
            let inputs = functions(dir, "left", a, b);
            let inputs = inputs.each_ref().map(Vec::as_slice);
            let good = link(dir, &NAMES, true, stripped);
            let report = validate(&options, &inputs, &good).unwrap();
            assert_eq!((report.sections, report.fields, report.bytes), (3, 3, 28));

            // Either swap two different bodies or redirect a call between
            // identical ones. Each alternate image is valid for its own inputs.
            let changed = functions(dir, target, b, a);
            let changed = changed.each_ref().map(Vec::as_slice);
            let wrong = link(dir, &NAMES, true, stripped);
            assert_eq!(report, validate(&options, &changed, &wrong).unwrap());
            let err = validate(&options, &inputs, &wrong).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "{err}");
        }
    }
}

#[test]
fn gc_selects_sections_before_grouping_them_by_output_name() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = assemble(
        dir,
        "input.o",
        r#"
        .section .text.entry,"ax"
        .globl _start
        _start: lea ptr(%rip), %rax
        ret
        .section .data.ptr,"aw"
        ptr: .quad table, state
        .section .rodata.table,"a"
        table: .quad state
        .section .bss.state,"aw",@nobits
        state: .zero 8
        .section .data.extra,"aw"
        extra: .quad spare
        .section .rodata.spare,"a"
        spare: .quad extra
    "#,
    );
    let all = Options { stripped: true, ..Options::default() };
    let gc = Options { gc_sections: true, ..all };
    let full = link(dir, &["input.o"], false, true);
    let small = link(dir, &["input.o"], true, true);
    let a = validate(&all, &[&input], &full).unwrap();
    let b = validate(&gc, &[&input], &small).unwrap();
    assert_eq!((a.sections, a.fields, a.bytes), (6, 6, 56));
    assert_eq!((b.sections, b.fields, b.bytes), (4, 4, 40));
    assert!(matches!(validate(&all, &[&input], &small), Err(Error::Contradiction(_))));
    assert!(matches!(validate(&gc, &[&input], &full), Err(Error::Contradiction(_))));
}

#[test]
fn special_sections_are_unsupported_even_when_unreachable() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let start = assemble(dir, "entry.o", ".globl _start\n_start: ret\n");
    let image = link(dir, &["entry.o"], true, true);
    let gc = Options { stripped: true, gc_sections: true, ..Options::default() };
    let ordinary = assemble(dir, "ordinary.o", ".section .text.worker,\"ax\"\n.byte 0\n");
    validate(&gc, &[&start, &ordinary], &image).unwrap();
    for spec in [
        ".textual,\"ax\"",
        ".text.hot.worker,\"ax\"",
        ".text.unlikely.worker,\"ax\"",
        ".data.rel.local,\"aw\"",
        ".rodata.str1.1,\"aMS\",@progbits,2",
    ] {
        let extra = assemble(dir, "extra.o", &format!(".section {spec}\n.byte 0\n"));
        assert!(matches!(validate(&gc, &[&start, &extra], &image), Err(Error::Unsupported(_))), "{spec}");
    }
}

#[test]
fn gnu_orders_text_classes_and_preserves_input_order_within_a_class() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let mut source = String::from(".globl _start\n_start: call early\nret\n");
    for (i, section) in
        ["hot.a", "cold", "startup", "exit", "hot", "unlikely.tail", "startup.b"].into_iter().enumerate()
    {
        source.push_str(&format!(".section .text.{section},\"ax\"\n.byte {}\n", i + 1));
    }
    let a = common::assemble(dir, "a.o", &source);
    let b = common::assemble(
        dir,
        "b.o",
        ".section .text.unlikely,\"ax\"\n.globl early\nearly: ret\n.section .data.rel,\"aw\"\n.quad early\n",
    );
    let mut image = common::link(dir, &["a.o", "b.o"], false, false);
    let options = Options { driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
    let inputs = [&a[..], &b];
    assert_eq!(validate(&options, &inputs, &image).unwrap().fields, 2);
    let out = bald_validate_elf::parse(&image).unwrap();
    let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
    assert_eq!(&text.data[..7], &[6, 0xc3, 4, 3, 7, 1, 5]);
    let at = text.offset as usize;
    image.swap(at + 5, at + 6);
    assert!(matches!(validate(&options, &inputs, &image), Err(Error::Contradiction(_))));
}
