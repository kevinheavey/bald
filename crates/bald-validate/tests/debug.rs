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

#[test]
fn allocated_debugger_script_reference_is_live_read_only_data() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let script = |path| {
        format!(
            r#"
.section .debug_gdb_scripts,"aMS",@progbits,1
.weak __rustc_debug_gdb_scripts_section__
.type __rustc_debug_gdb_scripts_section__,@object
__rustc_debug_gdb_scripts_section__:
.byte 1
.asciz "{path}"
.size __rustc_debug_gdb_scripts_section__, .-__rustc_debug_gdb_scripts_section__
"#
        )
    };
    let entry = ".globl _start\n_start: .quad __rustc_debug_gdb_scripts_section__\n";
    let good = assemble(dir, "a.o", &format!("{entry}{}", script("pretty.py")));
    let losing = assemble(dir, "b.o", &script("losing.py"));
    let options = Options { gc_sections: true, ..Options::default() };
    let output = link(dir, &["a.o", "b.o"], true, false);
    let report = validate(&options, &[&good, &losing], &output).unwrap();
    assert_eq!(report.excluded_debug.sections, 0);
    assert_eq!((report.sections, report.fields, report.bytes), (2, 1, 19));
    let image = parse(&output).unwrap();
    let s = image.sections.iter().find(|s| s.name == b".debug_gdb_scripts").unwrap();
    assert_eq!(s.data, b"\x01pretty.py\0");
    let mut bad = output.clone();
    bad[s.offset as usize + 1..s.offset as usize + 7].copy_from_slice(b"losing");
    assert!(
        matches!(validate(&options, &[&good, &losing], &bad), Err(Error::Contradiction(s)) if s.contains("unrelocated byte"))
    );
    let mut malformed = good.clone();
    let s = parse(&good).unwrap().sections.into_iter().find(|s| s.name == b".debug_gdb_scripts").unwrap();
    malformed[s.offset as usize + 2] = 0;
    assert!(matches!(validate(&options, &[&malformed, &losing], &output), Err(Error::Unsupported(_))));
}

#[test]
fn dwarf_tls_locations_require_complete_fields_in_the_debug_section() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"
.globl _start
_start: ret
.section .tbss,"awT",@nobits
.type value,@tls_object
value: .zero 8
.section .debug_info,"",@progbits
.long value@dtpoff
.quad value@dtpoff
"#;
    let input = assemble(dir, "tls.o", source);
    let output = link(dir, &["tls.o"], true, false);
    let options = Options { gc_sections: true, ..Options::default() };
    let report = validate(&options, &[&input], &output).unwrap();
    assert_eq!((report.sections, report.fields, report.bytes), (1, 0, 1));
    assert_eq!(report.excluded_debug.fields, 2);
    let obj = parse(&input).unwrap();
    let table = obj.sections.iter().find(|s| s.name == b".rela.debug_info").unwrap();
    assert_eq!(obj.sections[table.info].size, 12);
    let symbol = obj.symbols.iter().position(|s| s.name == b"_start").unwrap() as u32;
    let field = table.offset as usize + 24 + 12;
    let mut bad = input.clone();
    bad[field..field + 4].copy_from_slice(&symbol.to_le_bytes());
    assert!(matches!(validate(&options, &[&bad], &output), Err(Error::Unsupported(_))));
    for offset in [3u8, 5] {
        let mut bad = input.clone();
        bad[table.offset as usize + 24] = offset;
        assert!(matches!(validate(&options, &[&bad], &output), Err(Error::Unsupported(_))));
    }
}

#[test]
fn external_dwarf_addresses_leave_matching_code_references_live() {
    for section in ["debug_info", "debug_addr"] {
        check_external(section);
    }
}

fn check_external(section: &str) {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"
.globl _start
.hidden outside
_start: .quad outside
.section .debug_info,"",@progbits
.quad outside
.section .debug_pubnames,"",@progbits
"#
    .replace("debug_info", section);
    let entry = assemble(dir, "entry.o", &source);
    let body = assemble(dir, "body.o", ".globl outside\noutside: ret\n");
    let output = link(dir, &["entry.o", "body.o"], false, true);
    let options = Options { stripped: true, ..Options::default() };
    let report = validate(&options, &[&entry, &body], &output).unwrap();
    let obj = parse(&entry).unwrap();
    assert!(obj.sections.iter().any(|s| s.name == b".debug_pubnames"));
    // Some assemblers also generate a .debug_line section.
    let count = obj.sections.iter().filter(|s| s.name.starts_with(b".debug_")).count();
    assert_eq!((report.fields, report.excluded_debug.fields, report.excluded_debug.sections), (1, 1, count));
    let text = parse(&output).unwrap().sections.into_iter().find(|s| s.name == b".text").unwrap();
    let mut bad = output.clone();
    bad[text.offset as usize] ^= 1;
    assert!(matches!(validate(&options, &[&entry, &body], &bad), Err(Error::Contradiction(_))));

    for changed in [
        source.replace("pubnames,\"\"", "pubnames,\"a\""),
        source.replace("pubnames,\"\"", "pubnames,\"w\""),
        source.replace(",\"\",@progbits\n.quad outside", ",\"\",@progbits\n.quad outside+1"),
        source.replace(section, "debug_line"),
        source.replace(",\"\",@progbits\n.quad", ",\"\",@progbits\n.long"),
    ] {
        let input = assemble(dir, "bad.o", &changed);
        assert!(matches!(validate(&options, &[&input, &body], &output), Err(Error::Unsupported(_))), "{changed}");
    }
}

#[test]
fn compact_debug_fields_require_complete_nonoverlapping_records() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = ".globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.quad _start, _start\n";
    let mut input = assemble(dir, "debug.o", source);
    let image = link(dir, &["debug.o"], false, true);
    let options = Options { stripped: true, ..Options::default() };
    let expected = validate(&options, &[&input], &image).unwrap();
    assert_eq!(expected.excluded_debug.fields, 2);
    let obj = parse(&input).unwrap();
    let idx = obj.sections.iter().position(|s| s.name == b".rela.debug_info").unwrap();
    let offset = obj.sections[idx].offset as usize;
    let symbol = obj.symbols.iter().position(|s| s.name == b"_start").unwrap();
    assert!(symbol < 64);
    let header = u64::from_le_bytes(input[40..48].try_into().unwrap()) as usize + idx * 64;
    let text = obj.sections.iter().position(|s| s.name == b".text").unwrap() as u8;
    let name = input.windows(16).position(|w| w == b".rela.debug_info").unwrap();
    input[name..name + 5].copy_from_slice(b".crel");
    input[header + 4..header + 8].copy_from_slice(&0x4000_0014u32.to_le_bytes());
    for (field, value) in [(32, 5u64), (48, 1), (56, 1)] {
        input[header + field..header + field + 8].copy_from_slice(&value.to_le_bytes());
    }
    // Two explicit R_X86_64_64 records. The second advances eight bytes,
    // retaining the symbol index, relocation type and zero addend.
    input[offset..offset + 5].copy_from_slice(&[20, 3, symbol as u8, 1, 64]);
    assert_eq!(validate(&options, &[&input], &image).unwrap(), expected);
    // Count mismatch, overlap, overrun, wrong table name, redirected target.
    for (pos, byte) in [(offset, 12), (offset + 4, 0), (offset + 4, 72), (name + 1, b'x'), (header + 44, text)] {
        let mut bad = input.clone();
        bad[pos] = byte;
        assert!(validate(&options, &[&bad], &image).is_err(), "accepted mutation at {pos}");
    }
}
