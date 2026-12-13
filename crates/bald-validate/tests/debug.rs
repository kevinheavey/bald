#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

#[test]
fn dwarf_relocations_do_not_keep_dead_functions_or_count_towards_code_coverage() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("debug.c"),
        r#"
static volatile long count;
__attribute__((noinline)) int dead(int x) { return x + 1; }
void _start(void) { count += 42; }
"#,
    )
    .unwrap();
    for compiler in ["gcc", "clang"] {
        for version in ["-gdwarf-4", "-gdwarf-5"] {
            let mut cc = Command::new(compiler);
            if compiler == "clang" {
                cc.arg("-fno-addrsig");
            }
            run(
                dir,
                cc.args([
                    "-O1",
                    "-fno-unwind-tables",
                    "-fno-asynchronous-unwind-tables",
                    "-fcf-protection=none",
                    "-fno-pic",
                    "-fno-pie",
                    "-ffunction-sections",
                    version,
                    "-c",
                    "debug.c",
                    "-o",
                    "debug.o",
                ]),
            );
            run(dir, Command::new("objcopy").args(["--strip-debug", "debug.o", "plain.o"]));
            let original = fs::read(dir.join("debug.o")).unwrap();
            let plain = fs::read(dir.join("plain.o")).unwrap();
            let obj = parse(&original).unwrap();
            let debug = |name: &[u8]| name.starts_with(b".debug_");
            let payloads = obj.sections.iter().filter(|s| debug(s.name));
            let sections = payloads.clone().count();
            let bytes = payloads.map(|s| s.size).sum::<u64>();
            let fields = obj.relas.iter().filter(|r| debug(obj.sections[r.section].name)).count();
            assert!(sections > 0 && fields > 0 && bytes > 0);
            let dead = obj.symbols.iter().find(|s| s.name == b"dead").unwrap();
            assert!(
                obj.relas
                    .iter()
                    .any(|r| { debug(obj.sections[r.section].name) && obj.symbols[r.symbol].section == dead.section })
            );
            for stripped in [false, true] {
                let options = Options { gc_sections: true, stripped, ..Options::default() };
                let output = link(dir, &["debug.o"], true, stripped);
                let mut report = validate(&options, &[&original], &output).unwrap();
                assert_eq!(report.sections, 2); // _start and count, never dead.
                let excluded = std::mem::take(&mut report.excluded_debug);
                assert_eq!((excluded.sections, excluded.fields, excluded.bytes), (sections, fields, bytes));
                assert_eq!(report, validate(&options, &[&plain], &output).unwrap());
            }
        }
    }
}

#[test]
fn no_runtime_reference_can_escape_into_excluded_bytes() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = ".globl _start\n_start: .quad 0\n";
    assemble(dir, "entry.o", entry);
    let output = link(dir, &["entry.o"], true, false);
    let source = ".section .debug_info,\"\",@progbits\n.long 0\n.text\n.globl _start\n_start: .quad .debug_info\n";
    let input = assemble(dir, "bad.o", source);
    let options = Options { gc_sections: true, ..Options::default() };
    assert!(
        matches!(validate(&options, &[&input], &output), Err(Error::Unsupported(reason)) if reason.contains("excluded metadata"))
    );
    for section in [".debug_unknown,\"\"", ".unrelated,\"\"", ".debug_info,\"a\"", ".debug_info,\"w\""] {
        let source = format!("{entry}.section {section},@progbits\n.long 0\n");
        let bad = assemble(dir, "bad.o", &source);
        assert!(matches!(validate(&options, &[&bad], &output), Err(Error::Unsupported(_))), "{section}");
    }
}

#[test]
fn exclusion_is_conditional_on_the_original_relocation_table() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = ".globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.quad _start, _start\n";
    let input = assemble(dir, "debug.o", source);
    let output = link(dir, &["debug.o"], false, true);
    let options = Options { stripped: true, ..Options::default() };
    let report = validate(&options, &[&input], &output).unwrap();
    assert_eq!((report.fields, report.excluded_debug.fields), (0, 2));
    let obj = parse(&input).unwrap();
    let table = obj.sections.iter().position(|s| s.name == b".rela.debug_info").unwrap();
    let offset = obj.sections[table].offset as usize;
    let header = u64::from_le_bytes(input[40..48].try_into().unwrap()) as usize + table * 64;
    let text = obj.sections.iter().position(|s| s.name == b".text").unwrap() as u8;
    // Overlap, overrun, unsupported field, allocatable table, redirected sh_info.
    for (position, value) in
        [(offset + 24, 0), (offset + 24, 9), (offset + 8, 24), (header + 8, 2), (header + 44, text)]
    {
        let mut bad = input.clone();
        bad[position] = value;
        assert!(matches!(validate(&options, &[&bad], &output), Err(Error::Unsupported(_))));
    }
}
