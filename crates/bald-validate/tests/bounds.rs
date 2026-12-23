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
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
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

#[test]
fn readonly_registry_has_exact_bounds_after_alignment() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("first.c"),
        r#"
extern const int __start_plugins[], __stop_plugins[];
const int *table[]={__start_plugins,__start_plugins+1,__stop_plugins};
const int first __attribute__((section("plugins"),aligned(4)))=17;
void _start(void){}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("second.c"),
        r#"
const int second __attribute__((section("plugins"),aligned(32)))=29;
"#,
    )
    .unwrap();
    run(
        dir,
        Command::new("gcc").args(["-c", "-O2", "-fno-asynchronous-unwind-tables", "-fno-pie", "first.c", "second.c"]),
    );
    let a = fs::read(dir.join("first.o")).unwrap();
    let b = fs::read(dir.join("second.o")).unwrap();
    for stripped in [false, true] {
        let options = Options { stripped, ..Default::default() };
        let out = link(dir, &["first.o", "second.o"], false, stripped);
        let validate = |image: &[u8]| validate(&options, &[&a, &b], image);
        assert_eq!(validate(&out).unwrap().fields, 3);
        let elf = parse(&out).unwrap();
        let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
        let registry = section(b"plugins");
        assert_eq!((registry.align, registry.size), (32, 36));
        let base = registry.offset as usize;
        let mut bad = out.clone();
        bad.swap(base, base + 32);
        assert!(matches!(validate(&bad), Err(Error::Contradiction(_))));
        bad = out.clone();
        bad[base + 4] = 1;
        assert!(matches!(validate(&bad),Err(Error::Contradiction(s)) if s.contains("padding")));
        let pointers = section(b".data");
        for (i, value) in [registry.addr, registry.addr + 4, registry.addr + 36].into_iter().enumerate() {
            let field = pointers.offset as usize + 8 * i;
            assert_eq!(out[field..field + 8], value.to_le_bytes());
            let mut bad = out.clone();
            let stale = (value ^ 4).to_le_bytes();
            bad[field..field + 8].copy_from_slice(&stale);
            assert!(matches!(validate(&bad),Err(Error::Contradiction(s)) if s.contains("expected target")));
            if !stripped && i != 1 {
                let name = if i == 0 { b"__start_plugins".as_slice() } else { b"__stop_plugins" };
                let row = elf.symbols.iter().position(|s| s.name == name).unwrap();
                let at = section(b".symtab").offset as usize + row * 24 + 8;
                bad[at..at + 8].copy_from_slice(&stale);
                assert!(matches!(validate(&bad),Err(Error::Contradiction(s)) if s.contains("invalid output boundary")));
            }
        }
    }
}

#[test]
fn default_data_limits_respect_alignment_and_driver_padding() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    assemble(
        dir,
        "ranges.o",
        r#"
.globl _start
_start:
.quad _edata, __bss_start, _end
.data
.byte 1,2,3
.bss
.balign 32
.zero 5
"#,
    );
    for (driver, extent) in [("ld.bfd", 8), ("ld.lld", 5)] {
        let args = [driver, "--no-fork", "--no-incremental", "-static", "-o", "out", "ranges.o"];
        let cmd = capture(dir, &args.map(Into::into)).unwrap();
        run(dir, Command::new(fs::canonicalize(&linker).unwrap()).arg0(driver).args(&args[1..]));
        let out = fs::read(dir.join("out")).unwrap();
        assert_eq!(validate_invocation(&cmd, &out).unwrap().fields, 3);
        let elf = parse(&out).unwrap();
        let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
        let data = section(b".data").addr;
        let bss = section(b".bss").addr;
        assert_eq!(bss, data + 32);
        for (index, value) in [data + 3, bss, bss + extent].into_iter().enumerate() {
            let name = [b"_edata".as_slice(), b"__bss_start", b"_end"][index];
            let row = elf.symbols.iter().position(|s| s.name == name).unwrap();
            let mut bad = out.clone();
            for at in
                [section(b".text").offset as usize + 8 * index, section(b".symtab").offset as usize + 24 * row + 8]
            {
                assert_eq!(out[at..at + 8], value.to_le_bytes());
                bad[at..at + 8].copy_from_slice(&(value - 1).to_le_bytes());
                assert!(matches!(validate_invocation(&cmd, &bad), Err(Error::Contradiction(_))));
            }
        }
    }
}
