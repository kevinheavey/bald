#![cfg(target_os = "linux")]
use bald_test_support_drivers::{CheckedCommand, uncached, write_fixture};
use bald_test_support_host_tools::asm_links::AsmLinks;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_base::bald_bfd_executable;

fn have(tool: &str) -> bool {
    let ok = Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success());
    if !ok {
        eprintln!("skipping: {tool} missing");
    }
    ok
}

fn scratch(triple: &str) -> (tempfile::TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    for name in ["ld".to_string(), format!("{triple}-ld")] {
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), bin.join(name)).unwrap();
    }
    (tmp, bin)
}

fn dynamic_symbol_names(readelf: &str, file: &Path) -> Vec<String> {
    let out = Command::new(readelf).args(["--dyn-syms", "-W"]).arg(file).checked_output();
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[0].ends_with(':')).then(|| fields[7].to_string())
        })
        .collect()
}

const RESERVED_REFERENCES: &str = r#"#include <stdio.h>
extern const char __ehdr_start[];
extern void (*__init_array_start[])(void), (*__init_array_end[])(void);
int main(void) {
  printf("%c%c%c %ld\n", __ehdr_start[1], __ehdr_start[2], __ehdr_start[3],
         (long)(__init_array_end - __init_array_start));
  return 0;
}
"#;

/// GNU ld defines `__ehdr_start` as a forced-local symbol and the
/// `__preinit_array_*`/`__init_array_*`/`__fini_array_*` markers with
/// `PROVIDE_HIDDEN` in its default script (`_DYNAMIC` is local too), so none of
/// them ever reaches `.dynsym`. On riscv64 and s390x, whose GNU backends export
/// the definitions behind ordinary GOT references in an executable, GNU ld 2.44
/// (riscv64) / 2.42 (s390x) still leaves them out: a program that reads its own
/// ELF header through `__ehdr_start` and walks
/// `__init_array_start..__init_array_end` has none of these names in `.dynsym`.
#[test]
fn gnu_got_referenced_linker_markers_stay_out_of_the_riscv_and_s390x_dynamic_symbol_table() {
    let mut ran = false;
    for triple in ["riscv64-linux-gnu", "s390x-linux-gnu"] {
        let gcc = format!("{triple}-gcc");
        let readelf = "readelf";
        if !have(&gcc) || !have(readelf) {
            continue;
        }
        let (tmp, bin) = scratch(triple);
        let source = write_fixture(tmp.path().join("main.c"), RESERVED_REFERENCES);
        let exe = tmp.path().join("main");
        let out = uncached(&gcc)
            .arg(format!("-B{}/", bin.display()))
            .args(["-O1", "-pie", "-fPIE"])
            .input_output(&source, &exe)
            .output()
            .unwrap();
        assert!(out.status.success(), "{triple} link failed:\n{}", String::from_utf8_lossy(&out.stderr));
        let names = dynamic_symbol_names(readelf, &exe);
        let leaked: Vec<&String> = names
            .iter()
            .filter(|name| {
                matches!(name.as_str(), "__ehdr_start" | "__init_array_start" | "__init_array_end" | "_DYNAMIC")
            })
            .collect();
        assert!(leaked.is_empty(), "{triple}: GNU keeps these linker-defined markers out of .dynsym: {leaked:?}");
        ran = true;
    }
    if !ran {
        eprintln!("skipping: no riscv64/s390x cross toolchain");
    }
}

/// A program is static after `--as-needed` dropped its only library, also if the script places `.dynamic`. Startup code sees that
/// from a null `_DYNAMIC`.
#[test]
fn a_static_program_has_no_dynamic_table_even_if_the_script_places_one() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let library = t.dso(&t.pairs()[0][0], "spare", ".globl spare\n.data\nspare: .quad 1\n");
    let object = t.obj(
        "main",
        ".globl _start\n.weak _DYNAMIC\n_start: movq _DYNAMIC@GOTPCREL(%rip), %rax\nleaq _DYNAMIC, %rcx\nor word(%rip), %rcx\n\
         xor %edi, %edi\nor %rax, %rcx\nsetne %dil\nmov $60, %eax\nsyscall\n.data\nword: .quad _DYNAMIC\n",
    );
    for (table, dropped) in [("*(.dynamic)", true), (". = .; *(.dynamic)", true), ("*(.dynamic)", false)] {
        t.write("s.ld", &format!("SECTIONS {{ . = 0x10000 + SIZEOF_HEADERS; .text : {{ *(.text) }} .dynamic : {{ {table} }} .got : {{ *(.got) }} .data : {{ *(.data) }} }}"));
        let mut args = vec!["-T", "s.ld", &object];
        if dropped {
            args.extend(["--as-needed", &library]);
        }
        t.agree(&t.pairs()[0], &args, |t| assert_eq!(t.exit_code("out"), Some(0)));
    }
}
