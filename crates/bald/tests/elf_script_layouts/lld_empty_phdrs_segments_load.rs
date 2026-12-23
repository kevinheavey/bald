//! `PHDRS` segments whose sections all came out empty, run as ld.lld. The
//! LOAD stays in the table (LLD #94668), so its offset must match its
//! address modulo the page size, or the kernel and glibc refuse the image.
#![cfg(target_os = "linux")]

use crate::support::load_lines;
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, script: &str, args: &[&str], object: &Path, image: &str) -> PathBuf {
    t.write("script.ld", script);
    let image = t.path(image);
    uncached(bald_as(t.dir.path(), "ld.lld"))
        .args(["--no-fork", "-T"])
        .arg(t.path("script.ld"))
        .args(args)
        .input_output(object, &image)
        .checked_output();
    for line in load_lines(&readelf_stdout(&["-lW"], &image)) {
        let fields: Vec<_> = line.split_whitespace().collect();
        let field = |i: usize| u64::from_str_radix(fields[i].trim_start_matches("0x"), 16).unwrap();
        assert_eq!(field(1) % 0x1000, field(2) % 0x1000, "{line}");
        assert!(field(4) <= field(5), "{line}");
    }
    image
}

/// The headers' LOAD holds only an empty `.rodata`, at an address the
/// headers do not reach.
#[test]
fn headers_with_an_empty_section_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "o.s",
        ".text\n.globl _start\n_start: mov $60, %eax\nmov value(%rip), %edi\nsyscall\n\
         .data\nvalue: .long 42\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let script = "PHDRS { headers PT_LOAD FILEHDR PHDRS; text PT_LOAD; data PT_LOAD; }\n\
        SECTIONS { . = 0x400000; .rodata : { __ro = .; *(.rodata*) } :headers\n\
        . = ALIGN(0x1000); .text : { *(.text) } :text\n\
        . = ALIGN(0x1000); .data : { *(.data) } :data }";
    let image = link(&t, script, &[], &object, "image");
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
}

/// Link `source` as a library with `script`; the exit code of a program
/// returning what the library's `f` does.
fn exit_code_of_library(t: &mut TestDir, source: &str, script: &str) -> Option<i32> {
    let object = t.object("l.s", source);
    let library = link(t, script, &["-shared", "--hash-style=both"], &object, "libl.so");
    t.write("m.c", "int f(void);\nint main(void) { return f(); }\n");
    let program = t.path("program");
    Command::new("cc").arg(t.path("m.c")).arg(&library).arg("-o").arg(&program).checked_output();
    Command::new(&program).env("LD_LIBRARY_PATH", t.dir.path()).status().unwrap().code()
}

/// glibc checks every LOAD of a library, the empty ones too.
#[test]
fn a_library_with_empty_segments_loads() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".text\n.globl f\n.type f,@function\nf: mov value(%rip), %eax\nret\n\
         .data\nvalue: .long 42\n.section .note.GNU-stack,\"\",@progbits\n";
    let script = "PHDRS { headers PT_LOAD FILEHDR PHDRS; text PT_LOAD; ro PT_LOAD; data PT_LOAD; bss PT_LOAD;\n\
        dynamic PT_DYNAMIC; }\n\
        SECTIONS { . = SIZEOF_HEADERS; .hash : { *(.hash) } :headers .gnu.hash : { *(.gnu.hash) }\n\
        .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) }\n\
        . = ALIGN(0x1000); .text : { *(.text) } :text\n\
        . = ALIGN(0x1000); .rodata : { __ro = .; *(.rodata*) __ro_end = .; } :ro\n\
        . = ALIGN(0x1000); .dynamic : { *(.dynamic) } :data :dynamic .data : { *(.data) } :data\n\
        . = ALIGN(0x1000) + 0x100; .bss : { __bss = .; *(.bss) __bss_end = .; } :bss }";
    assert_eq!(exit_code_of_library(&mut t, source, script), Some(42));
}

/// An empty read-only LOAD on the last page of `.data` and `.bss` must
/// neither write-protect it nor bring file bytes back over `.bss`.
#[test]
fn an_empty_segment_leaves_its_neighbours_page_alone() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".text\n.globl f\n.type f,@function\nf: mov zero(%rip), %eax\nadd value(%rip), %eax\n\
         mov %eax, zero(%rip)\nmov %eax, value(%rip)\nret\n\
         .data\nvalue: .long 42\n.bss\nzero: .zero 4\n.section .note.GNU-stack,\"\",@progbits\n";
    let script = "PHDRS { headers PT_LOAD FILEHDR PHDRS; text PT_LOAD; data PT_LOAD; ro PT_LOAD FLAGS(4);\n\
        dynamic PT_DYNAMIC; }\n\
        SECTIONS { . = SIZEOF_HEADERS; .hash : { *(.hash) } :headers .gnu.hash : { *(.gnu.hash) }\n\
        .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) }\n\
        . = ALIGN(0x1000); .text : { *(.text) } :text\n\
        . = ALIGN(0x1000); .dynamic : { *(.dynamic) } :data :dynamic\n\
        .data : { *(.data) } :data .bss : { *(.bss) } :data\n\
        . = ALIGN(16); .end : { __end = .; *(.absent) } :ro }";
    assert_eq!(exit_code_of_library(&mut t, source, script), Some(42));
}

/// The last LOAD names only a section no input fills. Left at address zero
/// it followed the other LOADs, and glibc mapped a library of no length.
#[test]
fn a_library_whose_last_segment_lost_its_section_loads() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".text\n.globl f\n.type f,@function\nf: mov value(%rip), %eax\nret\n\
         .data\nvalue: .long 42\n.section .note.GNU-stack,\"\",@progbits\n";
    let script = "PHDRS { text PT_LOAD FILEHDR PHDRS; data PT_LOAD; absent PT_LOAD; dynamic PT_DYNAMIC; }\n\
        SECTIONS { . = SIZEOF_HEADERS; .hash : { *(.hash) } :text .gnu.hash : { *(.gnu.hash) }\n\
        .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) } .text : { *(.text) }\n\
        . = ALIGN(0x1000); .dynamic : { *(.dynamic) } :data :dynamic .data : { *(.data) } :data\n\
        .absent : { *(.absent) } :absent }";
    assert_eq!(exit_code_of_library(&mut t, source, script), Some(42));
}

/// A segment the script leaves empty, declared ahead of the one that holds
/// the headers. The kernel and glibc size the image from the first LOAD, so
/// LLD's own table, without it, is the only one that loads.
#[test]
fn an_empty_segment_ahead_of_the_headers_is_dropped() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let body = "SECTIONS { . = SIZEOF_HEADERS; .hash : { *(.hash) } :headers .gnu.hash : { *(.gnu.hash) }\n\
        .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) } .rela.dyn : { *(.rela.dyn) }\n\
        . = ALIGN(0x1000); .text : { *(.text) } :text\n\
        . = ALIGN(0x1000); .dynamic : { *(.dynamic) } :data :dynamic .data : { *(.data) } :data }";
    let script = format!(
        "PHDRS {{ unused PT_LOAD; headers PT_LOAD FILEHDR PHDRS; text PT_LOAD; data PT_LOAD; dynamic PT_DYNAMIC; }}\n{body}"
    );
    let library = ".text\n.globl f\n.type f,@function\nf: mov value(%rip), %eax\nret\n\
         .data\nvalue: .long 42\n.section .note.GNU-stack,\"\",@progbits\n";
    assert_eq!(exit_code_of_library(&mut t, library, &script), Some(42));
    let program = t.object(
        "p.s",
        ".text\n.globl _start\n_start: mov $60, %eax\nmov value(%rip), %edi\nsyscall\n\
         .data\nvalue: .long 42\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let image = link(&t, &script, &["-pie", "--no-dynamic-linker"], &program, "pie");
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
}

/// LLD counts TLS symbols from the first section assigned to PT_TLS, even an
/// empty one, and refuses them only without such a section.
#[test]
fn tls_symbols_need_only_a_section_in_the_tls_segment() {
    use bald_test_support_host_tools::asm_links::AsmLinks;
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let object = t.obj(
        "tls",
        ".globl _start\n_start: ret\n.section .tdata,\"awT\",@progbits\n.globl tv\n.type tv,@tls_object\n\
         tv: .long 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let empty = t.obj(
        "empty",
        ".globl _start\n_start: ret\n.section .tdata,\"awT\",@progbits\n.globl tv\n.type tv,@tls_object\ntv:\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let [_, [reference, bald]] = t.pairs();
    for (object, sections, accepted) in [
        (&object, ".mark : { mark = .; } :data :tls .tdata : { *(.tdata) } :data", true),
        (&empty, ".tdata : { *(.tdata) } :data :tls", true),
        (&object, ".tdata : { *(.tdata) } :data", false),
        (&object, ".mark : { } :data :tls .tdata : { *(.tdata) } :data", false),
    ] {
        t.write(
            "t.ld",
            &format!(
                "PHDRS {{ text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); tls PT_TLS; }}\n\
                 SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} :text {sections} }}\n"
            ),
        );
        let symbol = |linker: &Path| {
            let linked = t.link(linker, &["-T", "t.ld", object]);
            if !linked.status.success() {
                let error = String::from_utf8_lossy(&linked.stderr).into_owned();
                assert!(error.contains("PT_TLS"), "{error}");
                return None;
            }
            let symbols = t.readelf("-sW");
            let line = symbols.lines().find(|line| line.ends_with(" tv")).unwrap();
            Some(line.split_whitespace().nth(1).unwrap().to_owned())
        };
        let found = symbol(&bald);
        assert_eq!(found.is_some(), accepted, "{sections}");
        assert_eq!(found, symbol(&reference), "{sections}");
    }
}
