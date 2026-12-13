#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link};

const ENTRY: &str = r#"
.globl _start
.hidden __ehdr_start
_start:
    lea __ehdr_start(%rip), %rdi
    mov __ehdr_start+32(%rip), %rsi
    call fn
    ret
.section .note.GNU-stack,"",@progbits
"#;

const WARNING: &str = r#"
.text
.globl fn
fn: ret
.section .gnu.warning.fn,"",@progbits
.type __evoke_link_warning_fn,@object
__evoke_link_warning_fn:
.asciz "Static test"
.size __evoke_link_warning_fn, .-__evoke_link_warning_fn
.section .note.GNU-stack,"",@progbits
"#;

#[test]
fn header_fields_refer_to_the_load_base_and_diagnostics_are_not_runtime_data() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let warning = assemble(dir, "warning.o", WARNING);
    for gc_sections in [false, true] {
        for stripped in [false, true] {
            let options = Options { gc_sections, stripped, ..Options::default() };
            let output = link(dir, &["entry.o", "warning.o"], gc_sections, stripped);
            let check = |bytes: &[u8]| validate(&options, &[&entry, &warning], bytes);
            let report = check(&output).unwrap();
            assert_eq!((report.sections, report.fields, report.bytes), (2, 3, 21));
            let obj = parse(&output).unwrap();
            let at = |name: &[u8]| obj.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
            let mut bad = output.clone();
            for offset in [3, 10] {
                bad[at(b".text") + offset] ^= 1;
                assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
            }
            if !stripped {
                let row = obj.symbols.iter().position(|s| s.name == b"__ehdr_start").unwrap();
                // Both uses and the generated symbol now agree on the wrong base.
                let mut bad = output.clone();
                for pos in [at(b".text") + 3, at(b".text") + 10, at(b".symtab") + row * 24 + 8] {
                    bad[pos] = bad[pos].wrapping_add(1);
                }
                assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
            }
        }
    }
}

#[test]
fn nonallocated_warning_must_be_isolated_and_have_the_expected_label() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    assemble(dir, "warning.o", WARNING);
    let output = link(dir, &["entry.o", "warning.o"], false, true);
    for src in [
        WARNING.replace(".asciz", ".ascii"),
        WARNING.replace(".gnu.warning.fn", ".gnu.warning.missing"),
        WARNING.replace("__evoke_link_warning_fn", "other"),
        WARNING.replace(".asciz \"Static test\"", ".quad _start"),
        WARNING.to_string() + ".data\n.quad __evoke_link_warning_fn\n",
    ] {
        let input = assemble(dir, "bad.o", &src);
        let options = Options { stripped: true, ..Options::default() };
        assert!(matches!(validate(&options, &[&entry, &input], &output), Err(Error::Unsupported(_))));
    }
}
