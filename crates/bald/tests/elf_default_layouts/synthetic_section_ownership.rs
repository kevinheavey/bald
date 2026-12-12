#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use std::process::Command;

#[test]
fn positional_synthetic_names_preserve_runtime_tables() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    t.write(
        "x.c",
        "#include <stdio.h>\nlong tag __attribute__((section(\".tag\")))=7; int main(){printf(\"%ld\\n\",tag);}",
    );
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), t.path("ld")).unwrap();
    for mode in ["-no-pie", "-pie", "-static"] {
        for name in [".got", ".got.plt", ".dynamic", ".eh_frame", ".interp", ".rela.dyn"] {
            if mode == "-static" && name == ".interp" {
                continue;
            }
            t.write("s.ld", format!("SECTIONS {{ {name} : {{ *(.tag) }} }}"));
            let out = Command::new("gcc")
                .arg(format!("-B{}/", t.path("").display()))
                .arg(mode)
                .arg(t.path("x.c"))
                .arg(t.path("s.ld"))
                .arg("-o")
                .arg(t.path("out"))
                .output()
                .unwrap();
            assert!(out.status.success(), "{name}: {}", String::from_utf8_lossy(&out.stderr));
            let run = Command::new(t.path("out")).output().unwrap_or_else(|e| panic!("{mode} {name}: {e}"));
            assert!(run.status.success(), "{name}: {:?}", run.status);
            assert_eq!(run.stdout, b"7\n", "{name}");
        }
    }
}

#[test]
fn unclaimed_copy_storage_is_inside_script_bss() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let library = t.object("lib.s", ".data\n.globl copied\n.type copied,@object\n.size copied,4\ncopied: .long 7\n");
    let object = t.object(
        "use.s",
        ".text\n.globl _start\n_start: mov copied(%rip),%edi\nmov $60,%eax\nsyscall\n.bss\n.balign 8\n.space 8\n",
    );
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), t.path("ld.lld")).unwrap();
    Command::new(t.path("ld.lld")).arg("-shared").input_output(library, t.path("lib.so")).checked_output();
    // Keep GNU as's empty .data off the .dynamic page: LLD preserves it
    // as the start of a zero-file LOAD, which would clear dynamic metadata.
    for common in ["", "*(COMMON)"] {
        t.write("s.ld",
            format!(
                "SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; .text : {{ *(.text) }} .dynamic ALIGN(0x1000) : {{ *(.dynamic) }} .data ALIGN(0x1000) : {{ *(.data) }} .bss ALIGN(0x1000) : {{ *(.bss) {common} }} }}"
            ),
        );
        Command::new(t.path("ld.lld"))
            // Keep COPY ownership separate from LLD's zero-file LOAD sharing
            // the RELRO page; the reference image also faults with RELRO.
            .args(["--no-fork", "-z", "norelro", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-T"])
            .arg(t.path("s.ld"))
            .arg(object.clone())
            .input_output(t.path("lib.so"), t.path("out"))
            .checked_output();
        let listing = bald_test_support_base::elf_tools::readelf_stdout(&["-SW"], &t.path("out"));
        assert!(!listing.contains(".dynbss"), "{listing}");
        let line = listing.lines().find(|l| l.contains(".bss ")).unwrap();
        assert!(line.split_whitespace().any(|v| v == "00000c"), "{line}");
        assert_eq!(Command::new(t.path("out")).status().unwrap().code(), Some(7));
    }
}

#[test]
fn insert_around_empty_lld_synthetic_sections() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object = t.object("empty.s", ".text\n.globl _start\n_start: ret\n");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), t.path("ld.lld")).unwrap();
    for anchor in [".bss.rel.ro", ".gnu.version", ".gnu.version_r"] {
        for position in ["BEFORE", "AFTER"] {
            t.write("s.ld", format!("SECTIONS {{ .tag : {{ LONG(7) }} }} INSERT {position} {anchor};"));
            let out = Command::new(t.path("ld.lld"))
                .args(["--no-fork", "-shared", "-T"])
                .arg(t.path("s.ld"))
                .input_output(&object, t.path("out"))
                .output()
                .unwrap();
            assert!(out.status.success(), "{anchor} {position}: {}", String::from_utf8_lossy(&out.stderr));
        }
    }
}
