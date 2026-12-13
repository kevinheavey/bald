#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]
mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link};

const PROBE: &str = r#"
.section .text.probe,"ax",@progbits
nop
.Lhit: ret
.section .stapsdt.base,"aG",@progbits,.stapsdt.base,comdat
.weak _.stapsdt.base
.hidden _.stapsdt.base
_.stapsdt.base: .byte 0
.size _.stapsdt.base,1
.section .note.stapsdt,"",@note
.balign 4
.long 8, .Lend-.Lstart, 3
.asciz "stapsdt"
.Lstart:
.quad .Lhit, _.stapsdt.base, 0
.asciz "test", "hit", ""
.Lend:
.balign 4
"#;

#[test]
fn retained_probes_root_code_and_share_a_single_base() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let start = assemble(dir, "entry.o", ".globl _start\n_start: ret\n");
    let a = assemble(dir, "a.o", PROBE);
    let b = assemble(dir, "b.o", &PROBE.replace("\"hit\"", "\"probe\""));
    let inputs = [&start[..], &a, &b];
    for gc in [false, true] {
        let image = link(dir, &["entry.o", "a.o", "b.o"], gc, false);
        let options = Options { gc_sections: gc, ..Options::default() };
        let result = validate(&options, &inputs, &image).unwrap();
        assert_eq!(result.fields, 4);
        let elf = parse(&image).unwrap();
        let section = |name: &[u8]| *elf.sections.iter().find(|s| s.name == name).unwrap();
        let probes = section(b".note.stapsdt");
        let base = section(b".stapsdt.base");
        assert_eq!(base.size, 1);
        let first = parse(&a).unwrap().sections.iter().find(|s| s.name == b".note.stapsdt").unwrap().size as usize;
        let addr = |at| u64::from_le_bytes(probes.data[at..at + 8].try_into().unwrap());
        assert_eq!(addr(28), base.addr);
        assert_eq!(addr(first + 28), base.addr);
        assert_ne!(addr(20), addr(first + 20));
        for offset in [20, 28, 44, first + 20, first + 28] {
            let mut bad = image.clone();
            bad[probes.offset as usize + offset] ^= 1;
            assert!(matches!(validate(&options, &inputs, &bad), Err(Error::Contradiction(_))), "{offset}");
        }
    }
}

#[test]
fn separate_writable_handler_cells_survive_gnu_grouping() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let input = assemble(
        dir,
        "entry.o",
        r#"
.globl _start
_start: ret
.section .data.rel.handler,"aw",@progbits
.quad _start
.section .data.rel.local.other,"aw",@progbits
.quad _start+1
.section .note.GNU-stack,"",@progbits
"#,
    );
    let output = link(dir, &["entry.o"], false, false);
    let options = Options { driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
    assert_eq!(validate(&options, &[&input], &output).unwrap().fields, 2);
}
