#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link};

const CFI: &str = ".text\n.cfi_startproc\nret\n.cfi_endproc\n";
const START: &str = r#"
.section .eh_frame,"a",@progbits
.balign 8
.type __EH_FRAME_BEGIN__,@object
__EH_FRAME_BEGIN__:
.text
.globl _start
_start:
mov $__EH_FRAME_BEGIN__, %edi
ret
"#;
const END: &str = r#"
.section .eh_frame,"a",@progbits
.balign 4
.type __FRAME_END__,@object
__FRAME_END__: .long 0
"#;

#[test]
fn frame_registration_starts_after_the_relocated_prefix() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let early = assemble(dir, "early.o", CFI);
    let start = assemble(dir, "start.o", START);
    let late = assemble(dir, "late.o", CFI);
    let end = assemble(dir, "end.o", END);
    for gc_sections in [false, true] {
        for stripped in [false, true] {
            let options = Options { gc_sections, stripped, ..Options::default() };
            // Both inputs use the same CIE. GC drops both unreferenced
            // functions, leaving just the terminator and coincident labels.
            let output = link(dir, &["early.o", "start.o", "late.o", "end.o"], gc_sections, stripped);
            let check = |bytes: &[u8]| validate(&options, &[&early, &start, &late, &end], bytes);
            let report = check(&output).unwrap();
            assert_eq!(report.frames, if gc_sections { 0 } else { 2 });
            let obj = parse(&output).unwrap();
            let at = |name: &[u8]| obj.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
            let position = at(b".text") + if gc_sections { 1 } else { 2 };
            let mut bad = output.clone();
            bad[position] ^= 4;
            assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
            if !stripped {
                let row = obj.symbols.iter().position(|s| s.name == b"__EH_FRAME_BEGIN__").unwrap();
                // Changing the label and its use together still contradicts
                // the independently placed record boundary.
                bad[at(b".symtab") + row * 24 + 8] ^= 4;
                assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
            }
        }
    }
}
