#![cfg(target_os = "linux")]
//! GNU ld 2.44 lists an undefined symbol in `.symtab` only when an output
//! `.dynsym` imports it: neither a hidden weak name nor, once a script
//! discards `.dynsym`, any other. Linux's `sorttable` stops reading `nm -S`
//! output at a run of undefined names, and the functions it missed could not
//! be traced in an arm64 kernel.

use crate::support::Dir;

#[test]
fn gnu_symtab_drops_unimported_undefined() {
    let d = Dir::new("bald-unimported-undef");
    d.assemble(
        "a",
        ".weak wu, hw\n.hidden hw\n.globl _start, strong\n_start: ret\n.data\n.quad wu, hw, strong\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    d.write(
        "d.lds",
        "SECTIONS { . = 0x10000; .text : { *(.text) } .rela.dyn : { *(.rela*) } .got : { *(.got*) }\n\
         .data : { *(.data) } /DISCARD/ : { *(.interp .dynamic .dynsym .dynstr .hash .gnu.hash) } }",
    );
    let undefined = |personality: &str, args: &[&str]| {
        d.link(personality, &[args, &["a.o", "-o", "out"]].concat());
        let text = d.readelf(&["-sW", "out"]);
        let symtab = &text[text.find("'.symtab'").expect(&text)..];
        let mut names: Vec<String> = symtab
            .lines()
            .filter(|line| line.split_whitespace().nth(6) == Some("UND"))
            .filter_map(|line| line.split_whitespace().nth(7))
            .map(str::to_owned)
            .collect();
        names.sort_unstable();
        names
    };
    let pie = ["-pie", "--defsym=strong=0"];
    assert_eq!(undefined("gnu", &["-shared"]), ["strong", "wu"]);
    assert_eq!(undefined("gnu", &["-shared", "-q"]), ["hw", "strong", "wu"]);
    assert!(undefined("gnu", &["-shared", "-T", "d.lds"]).is_empty());
    assert!(undefined("gnu", &[&pie[..], &["-dynamic-linker", "/lib/ld.so"]].concat()).is_empty());
    assert!(undefined("gnu", &[&pie[..], &["--no-dynamic-linker"]].concat()).is_empty());
    assert_eq!(undefined("lld", &["-shared"]), ["hw", "strong", "wu"]);
}
