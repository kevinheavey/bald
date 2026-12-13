#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate, validate_invocation};
use bald_validate_elf::parse;
use bald_validate_invocation::capture;
use common::{assemble, link, run};
use std::fs;
use std::os::unix::process::CommandExt;
use std::process::Command;

const ENTRY: &str = r#"
.globl _start
.weak __preinit_array_start, __preinit_array_end
.weak __init_array_start, __init_array_end
.hidden __init_array_start, __init_array_end
.globl __fini_array_start, __fini_array_end
_start: ret
.quad __preinit_array_start, __preinit_array_end
.quad __init_array_start, __init_array_end
.quad __fini_array_start, __fini_array_end
"#;

fn source(mask: u8) -> String {
    let mut source = ENTRY.to_owned();
    for (i, phase) in ["preinit", "init", "fini"].into_iter().enumerate() {
        if mask & (1 << i) != 0 {
            source.push_str(&format!(".section .{phase}_array,\"aw\",@{phase}_array\n.balign 8\n.quad _start\n"));
        }
    }
    source
}

#[test]
fn bounds_follow_array_placement_even_when_some_phases_are_empty() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for mask in 0u8..8 {
        let input = assemble(dir, "hooks.o", &source(mask));
        for stripped in [false, true] {
            let options = Options { gc_sections: true, stripped, ..Options::default() };
            let output = link(dir, &["hooks.o"], true, stripped);
            let coverage = validate(&options, &[&input], &output).unwrap();
            assert_eq!(coverage.fields, 6 + mask.count_ones() as usize);
            let image = parse(&output).unwrap();
            let text = image.sections.iter().find(|s| s.name == b".text").unwrap();
            let mut bad = output.clone();
            // The six references are contiguous, after _start's ret.
            for slot in 0..6 {
                let field = text.offset as usize + 1 + 8 * slot;
                bad[field] ^= 8;
                assert!(matches!(validate(&options, &[&input], &bad), Err(Error::Contradiction(_))));
                bad[field] ^= 8;
            }
        }
    }
}

#[test]
fn a_consistent_symbol_and_pointer_cannot_shorten_a_constructor_range() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = assemble(dir, "hooks.o", &source(7));
    let options = Options::default();
    let mut output = link(dir, &["hooks.o"], false, false);
    validate(&options, &[&input], &output).unwrap();
    let image = parse(&output).unwrap();
    let offset = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
    let row = image.symbols.iter().position(|s| s.name == b"__init_array_end").unwrap();
    let value = offset(b".symtab") + row * 24 + 8;
    let field = offset(b".text") + 1 + 3 * 8;
    let wrong = (image.symbols[row].value - 8).to_le_bytes();
    output[field..field + 8].copy_from_slice(&wrong);
    output[value..value + 8].copy_from_slice(&wrong);
    assert!(matches!(validate(&options, &[&input], &output), Err(Error::Contradiction(_))));
}

#[test]
fn lld_mode_hidden_bounds_and_absent_array_anchors() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else { return };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    assemble(dir, "hooks.o", &source(2));
    let args =
        ["ld.lld", "--no-fork", "--no-incremental", "--gc-sections", "-static", "-e", "_start", "-o", "out", "hooks.o"];
    let command = capture(dir, &args.map(Into::into)).unwrap();
    run(dir, Command::new(fs::canonicalize(linker).unwrap()).arg0(args[0]).args(&args[1..]));
    let output = fs::read(dir.join("out")).unwrap();
    assert_eq!(validate_invocation(&command, &output).unwrap().fields, 7);
}
