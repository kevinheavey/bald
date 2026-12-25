#![cfg(not(windows))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{available, bald_ok, clang_object};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::{assert_success, bald_ld, driver, readelf_ok, x86_64_host};
use bald_test_support_elf::elf_script::x86_64_script_fixture;
use bald_test_support_elf::elf_script::{load_segments, section_table, symbol_value, system_ld};
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// An object with a little of everything: code, read-only data, data, bss.
const OBJECT: &str = ".text\n.globl _start\n_start: ret\n\
    .section .rodata,\"a\"\n.quad 1\n.data\n.quad 2\n.bss\n.zero 8\n";

fn object_fixture() -> Option<TestDir> {
    let mut t = TestDir::x86_64()?;
    t.add_source("a.s", OBJECT);
    Some(t)
}

fn link(t: &TestDir, name: &str, script: &str, args: &[&str]) -> (PathBuf, Output) {
    let script = t.write(&format!("{name}.ld"), script);
    let mut all = vec!["-T", script.to_str().unwrap()];
    all.extend(args);
    let (out, output) = t.link(&all);
    let named = t.path(name);
    if output.status.success() {
        std::fs::rename(&out, &named).unwrap();
    }
    (named, output)
}

fn link_ok(t: &TestDir, name: &str, script: &str, args: &[&str]) -> PathBuf {
    let (out, output) = link(t, name, script, args);
    assert!(output.status.success(), "bald failed:\n{}", String::from_utf8_lossy(&output.stderr));
    out
}

fn link_err(t: &TestDir, name: &str, script: &str, args: &[&str]) -> String {
    let (_, output) = link(t, name, script, args);
    assert!(!output.status.success(), "bald accepted {name}");
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn sym(exe: &Path, name: &str) -> u64 {
    symbol_value(exe, name).unwrap_or_else(|| panic!("no symbol {name}"))
}

fn contents(exe: &Path, section: &str) -> Vec<u8> {
    Command::new("objcopy")
        .args(["-O", "binary", "--only-section", section])
        .arg(exe)
        .arg(exe.with_extension("bin"))
        .checked_output();
    std::fs::read(exe.with_extension("bin")).unwrap()
}

/// A `PROVIDE` the script itself reads is taken up, as an object's
/// reference would take it up, and so is one another taken `PROVIDE`
/// reads; `DEFINED()` alone takes up nothing. A name nothing defines is an
/// error to read, not a zero.
#[test]
fn provides_read_by_the_script_are_defined() {
    let Some(t) = object_fixture() else { return };
    let exe = link_ok(
        &t,
        "provide",
        "SECTIONS { .text : { *(.text) } .data : { *(.data) LONG(p) LONG(a) }\n\
         PROVIDE(p = 7); q = p;\n\
         PROVIDE(a = b + 1); PROVIDE(b = 5); PROVIDE(unread = 9);\n\
         r = DEFINED(e) ? 1 : 2; PROVIDE(e = 3);\n\
         s = DEFINED(f) ? f : 4; PROVIDE(f = 3); }\n",
        &[],
    );
    assert_eq!((sym(&exe, "p"), sym(&exe, "q")), (7, 7));
    assert_eq!((sym(&exe, "a"), sym(&exe, "b")), (6, 5));
    assert_eq!((sym(&exe, "r"), sym(&exe, "s")), (2, 4));
    for unused in ["unread", "e", "f"] {
        assert_eq!(symbol_value(&exe, unused), None, "{unused}");
    }
    assert_eq!(contents(&exe, ".data")[8..], [7, 0, 0, 0, 6, 0, 0, 0]);
    let overlay = link_ok(
        &t,
        "overlay",
        "SECTIONS { .text : { *(.text) }\n\
         OVERLAY 0x10000 : AT(0x20000) { .ov1 { *(.rodata) } .ov2 { *(.data) } }\n\
         x = __load_start_ov1; y = __load_stop_ov1; }\n",
        &[],
    );
    assert_eq!((sym(&overlay, "x"), sym(&overlay, "y")), (0x20000, 0x20008));
    let error = link_err(&t, "undefined", "SECTIONS { .text : { *(.text) } .data : { *(.data) LONG(nosuch) } }\n", &[]);
    assert!(error.contains("undefined symbol `nosuch`"), "{error}");
}

/// `ALIGN(n)` rounds to any multiple of n, while an alignment — SUBALIGN or
/// `: ALIGN(n)` after the colon — is rounded up to a power of two, and an
/// address `.name ALIGN(n) :` moves the section without raising its
/// sh_addralign. The values are GNU ld's.
#[test]
fn alignments_round_as_ld_rounds_them() {
    let Some(t) = object_fixture() else { return };
    let exe = link_ok(
        &t,
        "align",
        "SECTIONS { . = 0x1000; .text : { *(.text) . = ALIGN(12); x = .; }\n\
         .data : ALIGN(12) { *(.data) } .rodata : SUBALIGN(12) { *(.rodata) }\n\
         .bss ALIGN(12) : { *(.bss) } .r2 ALIGN(16) : { *(.r2) . += 1; }\n\
         .r3 : ALIGN(5) { . += 1; } }\n",
        &[],
    );
    assert_eq!(sym(&exe, "x"), 0x1008);
    let secs = section_table(&exe);
    let addr = |name: &str| secs.iter().find(|s| s.0 == name).unwrap().1;
    assert_eq!(
        [".text", ".data", ".rodata", ".bss", ".r2", ".r3"].map(addr),
        [0x1000, 0x1010, 0x1020, 0x102c, 0x1040, 0x1048]
    );
    let aligns = readelf_ok(&["-SW"], &exe);
    let align = |name: &str| -> u64 {
        let line = aligns.lines().find(|l| l.contains(&format!(" {name} "))).unwrap();
        line.split_whitespace().last().unwrap().parse().unwrap()
    };
    assert_eq!([".text", ".data", ".rodata", ".bss", ".r2", ".r3"].map(align), [1, 16, 16, 1, 1, 8]);
}

/// A MEMORY region may end at the very top of the 64-bit address space, or
/// span all of it: origin + length overflowing 64 bits is no overflow of
/// the region. One that really is too small still is.
#[test]
fn memory_regions_may_reach_the_top_of_the_address_space() {
    let Some(t) = object_fixture() else { return };
    for (i, (origin, length)) in
        [(0xffff_ffff_8000_0000u64, 0x8000_0000u64), (0x1000, u64::MAX)].into_iter().enumerate()
    {
        let exe = link_ok(
            &t,
            &format!("top{i}"),
            &format!(
                "MEMORY {{ m (rwx) : ORIGIN = {origin:#x}, LENGTH = {length:#x} }}\n\
                 SECTIONS {{ .text : {{ *(.text) }} > m .data : {{ *(.data) }} > m }}\n"
            ),
            &[],
        );
        let secs = section_table(&exe);
        assert_eq!(secs.iter().find(|s| s.0 == ".text").unwrap().1, origin);
    }
    let error = link_err(
        &t,
        "small",
        "MEMORY { m (rwx) : ORIGIN = 0xffffffff80000000, LENGTH = 0x10 }\n\
         SECTIONS { .text : { *(.text) } > m .data : { *(.data) . += 0x20; } > m }\n",
        &[],
    );
    assert!(error.contains("will not fit in region"), "{error}");
}

fn layout(exe: &Path) -> Vec<(String, u64)> {
    let mut secs: Vec<(String, u64)> = section_table(exe)
        .into_iter()
        .filter(|s| s.0.starts_with('.') && !s.0.contains("tab") && s.0 != ".comment")
        .map(|s| (s.0, s.1))
        .collect();
    secs.sort_by_key(|s| s.1);
    secs
}

/// `ONLY_IF_RO`/`ONLY_IF_RW` decide a description as a whole, as ld does:
/// one writable input among those it would take drops an `ONLY_IF_RO`
/// description entirely, and its inputs fall to the descriptions after it,
/// or become orphans. The layouts are GNU ld's.
#[test]
fn only_if_constraints_decide_the_whole_description() {
    let Some(t) = object_fixture() else { return };
    let cases: [(&str, &[(&str, u64)]); 5] = [
        (".ro : ONLY_IF_RO { *(.rodata) *(.data) }", &[(".text", 0), (".rodata", 1), (".data", 9), (".bss", 0x11)]),
        (
            ".rw : ONLY_IF_RW { *(.rodata) } .rw2 : ONLY_IF_RW { *(.rodata) *(.data) }",
            &[(".text", 0), (".rw2", 1), (".bss", 0x11)],
        ),
        (
            ".data : ONLY_IF_RO { *(.rodata) *(.data) } \
             .data2 : ONLY_IF_RW { *(.rodata) *(.data) }",
            &[(".text", 0), (".data2", 1), (".bss", 0x11)],
        ),
        (
            ".data : ONLY_IF_RO { *(.data) } .rodata : { *(.rodata) }",
            &[(".text", 0), (".rodata", 1), (".data", 9), (".bss", 0x11)],
        ),
        (
            ".eh : ONLY_IF_RO { *(.rodata) *(.data) } .rodata : { *(.rodata) } \
             .eh : ONLY_IF_RW { *(.rodata) *(.data) }",
            &[(".text", 0), (".rodata", 1), (".eh", 9), (".bss", 0x11)],
        ),
    ];
    for (i, (descriptions, want)) in cases.into_iter().enumerate() {
        let exe =
            link_ok(&t, &format!("only{i}"), &format!("SECTIONS {{ .text : {{ *(.text) }} {descriptions} }}\n"), &[]);
        let want: Vec<(String, u64)> = want.iter().map(|&(n, a)| (n.to_string(), a)).collect();
        assert_eq!(layout(&exe), want, "{descriptions}");
    }
}

/// ld's own default script with `+ SIZEOF_HEADERS` taken out leaves no
/// room for the headers on the first section's page. A dynamic executable
/// needs them loaded — the loader reads its PT_PHDR — so the first LOAD
/// reaches a page lower to cover them, as ld's does, and the program runs.
/// A shared library under a script with no room gets no PT_PHDR at all.
#[test]
fn program_headers_are_loaded_below_a_script_that_leaves_no_room() {
    skip_unless!(x86_64_host());
    let Some(ld) = system_ld() else {
        eprintln!("skipping: no system ld to take the default script from");
        return;
    };
    let out = Command::new(ld).arg("--verbose").output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let Some(script) = text.split("==================================================").nth(1) else {
        eprintln!("skipping: could not find the default script in `ld --verbose`");
        return;
    };
    let mut t = TestDir::new();
    let script = t.write("nohdr.ld", script.replace(" + SIZEOF_HEADERS", ""));
    let src = t.write("h.c", "#include <stdio.h>\nint main(void){ printf(\"ok\\n\"); return 3; }\n");
    let exe = t.path("h.out");
    driver(&t, "gcc")
        .args(["-no-pie", "-O1", "-o"])
        .arg(&exe)
        .arg(&src)
        .arg(format!("-Wl,-T,{}", script.display()))
        .checked_output();
    let r = bald_test_support_base::elf_core::run(&exe);
    assert_eq!(r.status.code(), Some(3), "{}", String::from_utf8_lossy(&r.stderr));
    let phdrs = readelf_ok(&["-lW"], &exe);
    let field = |line: &str, i: usize| {
        u64::from_str_radix(line.split_whitespace().nth(i).unwrap().trim_start_matches("0x"), 16).unwrap()
    };
    let phdr = phdrs.lines().find(|l| l.trim_start().starts_with("PHDR")).unwrap();
    let load = phdrs.lines().find(|l| l.trim_start().starts_with("LOAD")).unwrap();
    // The first LOAD maps file offset 0, and the PT_PHDR is where it puts
    // the table.
    assert_eq!(field(load, 1), 0, "{phdrs}");
    assert_eq!(field(phdr, 2), field(load, 2) + 0x40, "{phdrs}");

    t.compile("lib.c", "int g(void) { return 4; }\n", &["-fPIC"]);
    let lib = link_ok(&t, "lib.so", "SECTIONS { .text : { *(.text) } .data : { *(.data) } }\n", &["-shared"]);
    let phdrs = readelf_ok(&["-lW"], &lib);
    assert!(!phdrs.contains("PHDR"), "{phdrs}");

    // A script that reads SIZEOF_HEADERS has ld load the headers, here in
    // a segment of their own on the page below the first section.
    t.add_source("a.s", OBJECT);
    let exe = link_ok(
        &t,
        "sizeof",
        "SECTIONS { . = 0x401000; .text : { *(.text) } .data : { *(.data) }\n\
         hs = SIZEOF_HEADERS; }\n",
        &[],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    let load = phdrs.lines().find(|l| l.trim_start().starts_with("LOAD")).unwrap();
    assert_eq!((field(load, 1), field(load, 2)), (0, 0x400000), "{phdrs}");
}

/// A PHDRS segment of nothing but headers sits where the LOAD holding the
/// headers puts them, spans the table (and the ELF header only with
/// FILEHDR), and a PT_PHDR is readable by default — GNU ld's values.
#[test]
fn header_only_phdrs_segments_describe_the_loaded_headers() {
    let Some(t) = object_fixture() else { return };
    for (i, (filehdr, offset, size)) in [("", 0x40, 3 * 56), ("FILEHDR", 0, 0x40 + 3 * 56)].into_iter().enumerate() {
        let exe = link_ok(
            &t,
            &format!("phdrs{i}"),
            &format!(
                "PHDRS {{ headers PT_PHDR {filehdr} PHDRS; text PT_LOAD FILEHDR PHDRS; \
                 data PT_LOAD; }}\n\
                 SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; .text : {{ *(.text) }} :text \
                 .data : {{ *(.data) }} :data }}\n"
            ),
            &[],
        );
        let phdrs = readelf_ok(&["-lW"], &exe);
        let line = phdrs.lines().find(|l| l.trim_start().starts_with("PHDR")).unwrap();
        let f: Vec<&str> = line.split_whitespace().collect();
        let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap();
        assert_eq!(
            (hex(f[1]), hex(f[2]), hex(f[3]), hex(f[4]), hex(f[5]), f[6]),
            (offset, 0x400000 + offset, 0x400000 + offset, size, size, "R"),
            "{phdrs}"
        );
    }
}

/// `:NONE` is ld's name for no segment at all: it needs no declaration,
/// and the section it tags joins none of the declared segments.
#[test]
fn none_phdr_puts_a_section_in_no_segment() {
    let Some(t) = object_fixture() else { return };
    let exe = link_ok(
        &t,
        "none",
        "PHDRS { text PT_LOAD FILEHDR PHDRS FLAGS(5); data PT_LOAD FLAGS(6); }\n\
         SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } :text\n\
         . = ALIGN(0x1000); .data : { *(.data) } :data .bss : { *(.bss) }\n\
         .comment 0 : { *(.comment) } :NONE }\n",
        &[],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    let loads: Vec<&str> = phdrs.lines().filter(|l| l.trim_start().starts_with("LOAD")).collect();
    assert_eq!(loads.len(), 2, "{phdrs}");
    assert!(phdrs.contains("01     .data .bss"), "{phdrs}");
}

/// LOADs as `readelf -lW` prints them: (flags, file size).
fn loads(exe: &Path) -> Vec<(String, u64)> {
    let phdrs = readelf_ok(&["-lW"], exe);
    phdrs
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let size = u64::from_str_radix(fields[4].trim_start_matches("0x"), 16).unwrap();
            (fields[6..fields.len() - 1].concat(), size)
        })
        .collect()
}

/// Two RW sections in different MEMORY regions get separate LOADs even
/// when the first region's range overlaps the second's: the LOAD follows
/// the declared `> REGION`, not the first region containing the address,
/// so no LOAD pads the gap between them.
#[test]
fn lld_loads_follow_declared_regions_that_overlap() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: ret\n.data\n.quad 1\n\
         .section .data.rel.ro,\"aw\"\n.quad 2\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let exe = link_ok(
        &t,
        "overlap",
        "MEMORY { ROM (rwx) : ORIGIN = 0x1000, LENGTH = 1M\n RAM (rwx) : ORIGIN = 0x100000, LENGTH = 64K }\n\
         SECTIONS { .text : { *(.text) } > ROM .data : { *(.data) } > ROM\n\
         .data.rel.ro : { *(.data.rel.ro) } > RAM /DISCARD/ : { *(.note*) *(.comment) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let loads = loads(&exe);
    assert!(loads.iter().all(|&(_, size)| size < 0x1000), "{loads:?}");
    assert_eq!(section_table(&exe).iter().find(|s| s.0 == ".data.rel.ro").map(|s| s.1), Some(0x100000));
}

/// A backwards section order keeps the code executable where RW data
/// shares its page: the loader maps the page once, with the last LOAD's
/// permissions, so every LOAD over it is one with all of theirs, as GNU
/// ld writes it, rather than an RE LOAD an RW one maps over.
#[test]
fn lld_backwards_order_keeps_code_executable_on_a_shared_page() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: ret\n.data\n.quad 1\n\
         .section .data.rel.ro,\"aw\"\n.quad 2\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let exe = link_ok(
        &t,
        "backwards",
        "SECTIONS { .text 0x2000 : { *(.text) } .data.rel.ro : { *(.data.rel.ro) }\n\
         .data 0x1000 : { *(.data) } /DISCARD/ : { *(.note*) *(.comment) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    let on_code_page: Vec<String> = phdrs
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let address = u64::from_str_radix(fields[2].trim_start_matches("0x"), 16).ok()?;
            let size = u64::from_str_radix(fields[5].trim_start_matches("0x"), 16).ok()?;
            (address / 0x1000 <= 2 && 2 <= (address + size.max(1) - 1) / 0x1000)
                .then(|| fields[6..fields.len() - 1].concat())
        })
        .collect();
    assert_eq!(on_code_page.len(), 1, "{phdrs}");
    assert!(on_code_page[0].contains('E') && on_code_page[0].contains('W'), "{phdrs}");
}

/// A LOAD's `AT` moves its sections' load addresses, so the PT_TLS and
/// PT_NOTE over them carry the moved address as p_paddr, as in GNU ld (BFD
/// tools derive `.tdata`'s load address from PT_TLS too).
#[test]
fn phdrs_at_moves_the_other_segments_over_its_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: ret\n\
         .section .note.x,\"a\",@note\n.long 4,4,1\n.ascii \"abc\\0\"\n.long 0\n\
         .data\n.long 7\n.section .tdata,\"awT\"\n.long 3\n",
    );
    let exe = link_ok(
        &t,
        "at",
        "PHDRS { text PT_LOAD FILEHDR PHDRS AT(0x1000000); data PT_LOAD AT(0x2000000);\n\
         note PT_NOTE; tls PT_TLS; }\n\
         SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } :text\n\
         .note : { *(.note.*) } :text :note . = ALIGN(0x1000);\n\
         .tdata : { *(.tdata) } :data :tls .data : { *(.data) } :data }\n",
        &[],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    let paddr = |kind: &str| {
        let line =
            (phdrs.lines()).find(|l| l.trim_start().starts_with(kind)).unwrap_or_else(|| panic!("no {kind}:\n{phdrs}"));
        let f: Vec<&str> = line.split_whitespace().collect();
        (
            u64::from_str_radix(f[2].trim_start_matches("0x"), 16).unwrap(),
            u64::from_str_radix(f[3].trim_start_matches("0x"), 16).unwrap(),
        )
    };
    let (vaddr, note) = paddr("NOTE");
    assert_eq!(note, 0x1000000 + (vaddr - 0x400000), "{phdrs}");
    assert_eq!(paddr("TLS"), (0x401000, 0x2000000), "{phdrs}");
}

/// `. = ALIGN(. != 0 ? x : 1)` and `. = 0` keep no empty output section, as
/// in GNU ld: `ld --verbose`'s `.ldata` tail must not leave an empty section
/// a page past `.bss` with `_end` after it.
#[test]
fn conditional_dot_alignment_keeps_no_empty_section() {
    let Some(t) = object_fixture() else { return };
    for body in ["*(.ldata) . = ALIGN(. != 0 ? 64 / 8 : 1);", "*(.ldata) . = 0;"] {
        let exe = link_ok(
            &t,
            "ldata",
            &format!(
                "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }} .data : {{ *(.data) }}\n\
                 .bss : {{ *(.bss) }} .ldata ALIGN(0x1000) + (. & 0xfff) :\n\
                 {{ {body} }} _end = .; }}\n"
            ),
            &[],
        );
        let sections = section_table(&exe);
        assert!(sections.iter().all(|(name, _, _)| name != ".ldata"), "{body}: {sections:?}");
        let (_, addr, size) = (sections.iter()).find(|(name, _, _)| name == ".bss").unwrap().clone();
        assert_eq!(sym(&exe, "_end"), addr + size, "{body}: {sections:?}");
    }
}

/// A `:phdr` on a section that comes out empty still says where the
/// sections after it go, and an orphan with nothing in it (the empty
/// `.data` and `.bss` every `as` object carries) joins no segment: GNU ld
/// drops both sections and keeps the assignment.
#[test]
fn empty_sections_keep_declared_segments_intact() {
    let Some(t) = object_fixture() else { return };
    let exe = link_ok(
        &t,
        "empty",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; data PT_LOAD; }\n\
         SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text*) } :text\n\
         .rodata : { *(.rodata*) } . = ALIGN(0x1000); .empty : { *(.nothing) } :data\n\
         .data : { *(.data) } .bss : { *(.bss) } }\n",
        &[],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    assert!(phdrs.contains("00     .text .rodata \n"), "{phdrs}");
    assert!(phdrs.contains("01     .data .bss \n"), "{phdrs}");
    let mut t = TestDir::new();
    t.add_source("t.s", ".globl _start\n_start: ret\n.section .tdata,\"awT\"\n.long 5\n");
    let exe = link_ok(
        &t,
        "tls",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; data PT_LOAD; tls PT_TLS; }\n\
         SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text*) } :text\n\
         . = ALIGN(0x1000); .tdata : { *(.tdata) } :data :tls }\n",
        &[],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    let line = |kind: &str| {
        let mut line = phdrs.lines().filter(|l| l.trim_start().starts_with(kind));
        line.next_back().unwrap().split_whitespace().collect::<Vec<_>>()
    };
    let (tls, data) = (line("TLS"), line("LOAD"));
    assert_eq!((tls[4], tls[5]), ("0x000004", "0x000004"), "{phdrs}");
    assert_eq!((data[4], data[5], data[6]), ("0x000004", "0x000004", "RW"), "{phdrs}");
}

/// `-Trodata-segment=` and `-Tldata-segment=` are what a script's
/// `SEGMENT_START("rodata-segment", ...)` and `("ldata-segment", ...)`
/// read, as in GNU ld.
#[test]
fn segment_options_reach_a_scripts_segment_start() {
    let Some(t) = object_fixture() else { return };
    let script = "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) }\n\
         x_seg = SEGMENT_START(\"rodata-segment\", 0x111000);\n\
         y_seg = SEGMENT_START(\"ldata-segment\", 0x222000); .data : { *(.data) } }\n";
    for (name, args, want) in [
        ("defaults", &[][..], [0x111000, 0x222000]),
        ("given", &["-Trodata-segment=0x500000", "-Tldata-segment=0x600000"], [0x500000, 0x600000]),
    ] {
        let exe = link_ok(&t, name, script, args);
        let got = ["x_seg", "y_seg"].map(|symbol| symbol_value(&exe, symbol).unwrap());
        assert_eq!(got, want, "{name}");
    }
}

/// The command line's addresses reach a script's layout as they do ld's:
/// `-Ttext=`/`-Tdata=`/`-Tbss=` place their section over the script's own
/// address, `-Ttext-segment=` is what `SEGMENT_START("text-segment", ...)`
/// reads, and a PIE without a script starts there too.
#[test]
fn command_line_addresses_reach_a_script_layout() {
    let Some(t) = object_fixture() else { return };
    let script = "SECTIONS { . = SEGMENT_START(\"text-segment\", 0x400000);\n\
         .text : { *(.text) } .rodata : { *(.rodata) } .data : { *(.data) }\n\
         .bss : { *(.bss) } }\n";
    let addresses = |exe: &Path| -> Vec<u64> {
        let secs = section_table(exe);
        [".text", ".rodata", ".data", ".bss"].map(|name| secs.iter().find(|s| s.0 == name).unwrap().1).to_vec()
    };
    let cases: [(&[&str], [u64; 4]); 5] = [
        (&[], [0x400000, 0x400001, 0x400009, 0x400011]),
        (&["-Ttext=0x500000"], [0x500000, 0x500001, 0x500009, 0x500011]),
        (&["-Tdata=0x600000"], [0x400000, 0x400001, 0x600000, 0x600008]),
        (&["-Tbss=0x700000"], [0x400000, 0x400001, 0x400009, 0x700000]),
        (&["-Ttext-segment=0x800000"], [0x800000, 0x800001, 0x800009, 0x800011]),
    ];
    for (i, (args, want)) in cases.into_iter().enumerate() {
        let exe = link_ok(&t, &format!("seg{i}"), script, args);
        assert_eq!(addresses(&exe), want, "{args:?}");
    }
    let (out, output) = t.link(&["-pie", "-Ttext-segment=0x800000"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let phdrs = readelf_ok(&["-lW"], &out);
    let load = phdrs.lines().find(|l| l.trim_start().starts_with("LOAD")).unwrap();
    assert!(load.contains("0x0000000000800000"), "{phdrs}");
}

/// A script's plain assignment defines a symbol a shared library exports,
/// as an object's definition would; HIDDEN and PROVIDE_HIDDEN define
/// hidden ones, kept out of .dynsym.
#[test]
fn script_symbols_take_their_visibility_into_dynamic_output() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("u.c", "extern int ph;\nlong f(void) { return (long)&ph; }\n", &["-fPIC"]);
    for (i, script) in [
        "HIDDEN(h = 3); PROVIDE_HIDDEN(ph = 4); g = 5;\n",
        "SECTIONS { .text : { *(.text) } .data : { *(.data) } }\n\
         HIDDEN(h = 3); g = 5; PROVIDE_HIDDEN(ph = 4);\n",
    ]
    .into_iter()
    .enumerate()
    {
        let lib = link_ok(&t, &format!("vis{i}.so"), script, &["-shared"]);
        let dynsym = readelf_ok(&["--dyn-syms", "-W"], &lib);
        let names: Vec<&str> = dynsym.lines().filter_map(|l| l.split_whitespace().nth(7)).collect();
        assert!(names.contains(&"g"), "{dynsym}");
        assert!(!names.contains(&"h") && !names.contains(&"ph"), "{dynsym}");
        let symtab = readelf_ok(&["-sW"], &lib);
        for hidden in ["h", "ph"] {
            let line = symtab
                .lines()
                .find(|l| l.split_whitespace().nth(7) == Some(hidden))
                .unwrap_or_else(|| panic!("no {hidden}:\n{symtab}"));
            let f: Vec<&str> = line.split_whitespace().collect();
            assert!(f[4] == "LOCAL" || f[5] == "HIDDEN", "{line}");
        }
    }
}

/// What ld refuses, bald refuses: the size of a section that does not
/// exist, and a section that runs the location counter past the top of
/// the address space (a wrap to the bottom, which is backwards).
/// An output section that ends up empty is dropped without moving `.`, as
/// GNU ld drops it, but `ADDR` and `ALIGNOF` read the address and alignment
/// it would have had: `.` aligned to its `ALIGN`, its inputs' alignment, or
/// that of the linker's own section, which GNU ld's x86-64 backend makes
/// with an alignment of 8 even when empty. Section names there may hold
/// `-`, as GNU ld reads them.
#[test]
fn empty_sections_have_an_address_and_alignment_but_take_no_room() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: ret\n.data\n.quad 2\n\
         .section .zs,\"aw\"\n.balign 16\n",
    );
    let exe = link_ok(
        &t,
        "empty",
        "SECTIONS { . = 0x400000; .text : { *(.text) } .got.plt : { *(.got.plt) }\n\
         .zs : { *(.zs) } .mine : ALIGN(32) { *(.mine) } .fixed 0x500000 : { *(.fixed) }\n\
         .data : { *(.data) } .after-data : { *(.after) }\n\
         got = ADDR(.got.plt); got_align = ALIGNOF(.got.plt);\n\
         zs = ADDR(.zs); zs_align = ALIGNOF(.zs); mine = ADDR(.mine); mine_align = ALIGNOF(.mine);\n\
         fixed = ADDR(.fixed); data = ADDR(.data); after = ADDR(.after-data);\n\
         after_size = SIZEOF(.after-data); }\n",
        &[],
    );
    let values: Vec<u64> =
        ["got", "got_align", "zs", "zs_align", "mine", "mine_align", "fixed", "data", "after", "after_size"]
            .iter()
            .map(|name| sym(&exe, name))
            .collect();
    assert_eq!(values, [0x400008, 8, 0x400010, 16, 0x400020, 32, 0x500000, 0x400001, 0x400009, 0]);
}

#[test]
fn undefined_sections_and_wrapping_dots_are_errors() {
    let Some(t) = object_fixture() else { return };
    for (name, script, want) in [
        ("sizeof", "SECTIONS { .text : { *(.text) } x = SIZEOF(.nonexistent); }\n", "undefined section `.nonexistent'"),
        (
            "alignof",
            "SECTIONS { .text : { *(.text) } x = ALIGNOF(.nonexistent); }\n",
            "undefined section `.nonexistent'",
        ),
        (
            "wrap",
            "SECTIONS { . = 0xfffffffffffffff0; .text : { *(.text) . += 0x20; } }\n",
            "cannot move location counter backwards",
        ),
        (
            "top",
            "SECTIONS { . = 0xfffffffffffffff0; .text : { *(.text) . += 0xf; } }\n",
            "cannot move location counter backwards",
        ),
    ] {
        let error = link_err(&t, name, script, &[]);
        assert!(error.contains(want), "{name}: {error}");
    }
    // A section the script describes is defined even when it ends up empty.
    let exe = link_ok(&t, "empty", "SECTIONS { .text : { *(.text) } .none : { *(.none) } x = SIZEOF(.none); }\n", &[]);
    assert_eq!(sym(&exe, "x"), 0);
    // So is a section GNU ld's x86-64 backend makes in every link, even a
    // static one that needs none: measuring it gives zero. One it makes
    // only when the link needs it (`.dynamic`, `.eh_frame_hdr`) is
    // undefined there, as in GNU ld and lld.
    let exe = link_ok(
        &t,
        "linker_made",
        "SECTIONS { .text : { *(.text) } .data : { *(.data) } }\n\
         ASSERT(SIZEOF(.got.plt) == 0, \"plt\");\n\
         x = SIZEOF(.got) + SIZEOF(.rela.dyn) + SIZEOF(.igot.plt);\n\
         y = ALIGNOF(.got.plt);\n",
        &[],
    );
    assert_eq!((sym(&exe, "x"), sym(&exe, "y")), (0, 8));
    for section in [".dynamic", ".eh_frame_hdr", ".plt"] {
        let script = format!("SECTIONS {{ .text : {{ *(.text) }} }}\nx = SIZEOF({section});\n");
        let error = link_err(&t, "unmade", &script, &[]);
        assert!(error.contains(&format!("undefined section `{section}'")), "{error}");
    }
    // ld reports an undefined section only where it evaluates the name: an
    // untaken `?:` arm and an unused PROVIDE may name anything.
    for (name, script) in [
        ("untaken", "SECTIONS { .text : { *(.text) } x = DEFINED(nope) ? SIZEOF(.gone) : 4; }\n"),
        ("dot", "SECTIONS { .text : { *(.text) . += DEFINED(nope) ? ALIGNOF(.gone) : 0; } }\n"),
        ("provide", "SECTIONS { .text : { *(.text) } PROVIDE(unused = ADDR(.gone)); }\n"),
    ] {
        link_ok(&t, name, script, &[]);
    }
    let error =
        link_err(&t, "taken", "SECTIONS { .text : { *(.text) } x = DEFINED(_start) ? LOADADDR(.gone) : 4; }\n", &[]);
    assert!(error.contains("undefined section `.gone'"), "{error}");
}

fn sym_entry(exe: &Path, name: &str) -> (u64, bool) {
    let symtab = readelf_ok(&["-sW"], exe);
    let line = symtab
        .lines()
        .find(|l| l.split_whitespace().nth(7) == Some(name))
        .unwrap_or_else(|| panic!("no symbol {name}:\n{symtab}"));
    let f: Vec<&str> = line.split_whitespace().collect();
    (u64::from_str_radix(f[1], 16).unwrap(), f[6] == "ABS")
}

/// A `--defsym`, its value given `dv`'s address, and whether it is absolute.
type DefsymCase = (&'static str, fn(u64) -> u64, bool);

/// `dv` is 8 bytes into a 16-byte `.data`.
const DEFSYM_OBJECT: &str = ".text\n.globl _start\n_start: ret\n\
    .data\n.quad 2\n.globl dv\ndv: .quad 3\n";

/// `--defsym name=expr` is the script assignment `name = expr;` outside
/// SECTIONS, with or without a `-T` script: symbol references in any order,
/// and a section-relative result only where GNU ld gives one (a bare
/// symbol, or one plus a size); arithmetic on a symbol is absolute. The
/// table is GNU ld 2.42's answers, checked against the system ld when there
/// is one.
#[test]
fn defsym_expressions_are_script_assignments() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.add_source("d.s", DEFSYM_OBJECT);
    // (name=expr, value from dv's address, absolute)
    let table: [DefsymCase; 11] = [
        ("a=dv+0x10", |dv| dv + 0x10, true),
        ("b=dv", |dv| dv, false),
        ("c=ABSOLUTE(dv)+4", |dv| dv + 4, true),
        ("n=-1", |_| u64::MAX, true),
        ("s=(1<<12)", |_| 0x1000, true),
        ("al=ALIGN(dv,16)", |dv| dv.next_multiple_of(16), true),
        ("f=g+1", |dv| dv + 1, true),
        ("g=dv", |dv| dv, false),
        ("z=dv-dv", |_| 0, true),
        ("r=dv+SIZEOF(.data)", |dv| dv + 16, false),
        ("h=a", |dv| dv + 0x10, true),
    ];
    let defsyms: Vec<String> = table.iter().map(|(d, _, _)| format!("--defsym={d}")).collect();
    let mut args: Vec<&str> = vec!["-e", "_start"];
    args.extend(defsyms.iter().map(String::as_str));
    let check = |exe: &Path, linker: &str| {
        let dv = sym(exe, "dv");
        for (defsym, value, absolute) in &table {
            let name = defsym.split('=').next().unwrap();
            assert_eq!(sym_entry(exe, name), (value(dv), *absolute), "{linker}: {defsym}");
        }
    };
    check(&t.link_ok(&args), "bald");
    let script = "SECTIONS { . = 0x500000; .text : { *(.text) } .data : { *(.data) } }\n";
    check(&link_ok(&t, "script", script, &args), "bald -T");
    if let Some(ld) = system_ld() {
        let exe = t.path("ld.out");
        Command::new(ld).args(&args).arg("-o").arg(&exe).arg(&object).checked_output();
        check(&exe, ld);
    }

    for (defsym, want) in [("x=nosuch+1", "undefined symbol `nosuch`"), ("x=dv+", "--defsym x=dv+")] {
        let (_, out) = t.link(&["-e", "_start", "--defsym", defsym]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && error.contains(want), "{defsym}: {error}");
    }
}

/// In a PIE, a `--defsym` whose value depends on where the image is loaded
/// is relocated (a RELATIVE relocation fixes up a pointer to it, and the
/// program reads the right address however it reaches the symbol), and one
/// that does not is left alone, as is an explicit `ABSOLUTE(dv)` (as in ld
/// and lld). The symbol table says what GNU ld's does:
/// `dv + 8` is absolute there. (ld then leaves the pointer unrelocated,
/// which breaks it at run time; Bald relocates it in both modes, as lld does.) A
/// PC-relative reference to any of them is accepted, as ld accepts one.
#[test]
fn defsym_expressions_in_pie_relocate_what_moves_with_the_image() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "p.s",
        ".text\n.globl _start\n_start: leaq x(%rip), %rax\nret\n\
         .data\n.globl dv\ndv: .quad x\n",
    );
    // (defsym, absolute in the symbol table, relocated)
    for (defsym, absolute, relocated) in [
        ("x=dv", false, true),
        ("x=dv+SIZEOF(.data)", false, true),
        ("x=dv+8", true, true),
        ("x=ABSOLUTE(dv)", true, false),
        ("x=dv-dv", true, false),
        ("x=SIZEOF(.data)+1", true, false),
    ] {
        let exe = t.link_ok(&["-pie", "--defsym", defsym]);
        let relocs = readelf_ok(&["-rW"], &exe);
        let (value, abs) = sym_entry(&exe, "x");
        assert_eq!(abs, absolute, "{defsym}");
        assert_eq!(relocs.contains("R_X86_64_RELATIVE"), relocated, "{defsym}: {relocs}");
        assert_eq!(contents(&exe, ".data")[..8], value.to_le_bytes(), "{defsym}");
    }
    // A script's own constant is fixed the same way.
    let exe = link_ok(&t, "abs", "x = 0x5000;\nSECTIONS { } INSERT AFTER .text;\n", &["-pie"]);
    assert!(!readelf_ok(&["-rW"], &exe).contains("R_X86_64_RELATIVE"));
    // A segment's start and a region's origin are addresses in the image:
    // GNU ld's default PIE script defines `__executable_start` this way.
    for (name, script) in [
        (
            "segment",
            "SECTIONS { PROVIDE (x = SEGMENT_START(\"text-segment\", 0));\n\
             . = SEGMENT_START(\"text-segment\", 0) + SIZEOF_HEADERS;\n\
             .text : { *(.text) } .data : { *(.data) } }\n",
        ),
        (
            "origin",
            "MEMORY { m : ORIGIN = 0x1000, LENGTH = 1M }\n\
             x = ORIGIN(m) + 0x10;\n\
             SECTIONS { .text : { *(.text) } > m .data : { *(.data) } > m }\n",
        ),
    ] {
        let exe = link_ok(&t, name, script, &["-pie"]);
        let relocs = readelf_ok(&["-rW"], &exe);
        assert!(relocs.contains("R_X86_64_RELATIVE"), "{name}: {relocs}");
    }
}

/// What a `--defsym` expression or alias reads survives `--gc-sections`, as
/// in lld: its value comes from that section. (GNU ld collects it and
/// leaves the expression reading a stale zero.)
#[test]
fn defsym_expressions_keep_what_they_read_under_gc_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "g.s",
        ".text\n.globl _start\n_start: ret\n\
         .section .data.kept,\"aw\"\n.globl kept\nkept: .quad 1\n\
         .section .data.alias,\"aw\"\n.globl aliased\naliased: .quad 2\n",
    );
    let exe = t.path("lld-gc");
    bald_ld()
        .args(["-flavor", "gnu", "--gc-sections", "--defsym", "x=kept+4", "--defsym", "y=aliased"])
        .args(&t.objects)
        .arg("-o")
        .arg(&exe)
        .checked_output();
    assert_eq!(sym_entry(&exe, "x"), (sym(&exe, "kept") + 4, false));
    assert_ne!(sym(&exe, "kept"), 0);
    assert_eq!(sym_entry(&exe, "y"), (sym(&exe, "aliased"), false));
    assert_ne!(sym(&exe, "aliased"), 0);
}

/// A `--defsym` alias may name a symbol the linker makes, which nothing
/// else references, as GNU ld allows: `__start_`/`__stop_` markers,
/// `__ehdr_start`, `_end` and the like, through another alias too. Under
/// `--gc-sections` the marker keeps the sections it bounds, as an alias
/// keeps what it reads.
#[test]
fn defsym_aliases_name_linker_made_symbols() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "m.s",
        ".text\n.globl _start\n_start: ret\n\
         .section foo,\"aw\"\n.quad 1\n.quad 2\n.data\n.quad 3\n.bss\n.zero 8\n",
    );
    let names = [
        ("a", "__start_foo"),
        ("b", "__stop_foo"),
        ("c", "_end"),
        ("d", "__ehdr_start"),
        ("e", "etext"),
        ("f", "__bss_start"),
        ("g", "_edata"),
        ("h", "a"),
    ];
    let defsyms: Vec<String> = (names.iter()).map(|(alias, target)| format!("--defsym={alias}={target}")).collect();
    for gc in [false, true] {
        let mut args: Vec<&str> = defsyms.iter().map(String::as_str).collect();
        if gc {
            args.extend(["--gc-sections", "--undefined=__start_foo"]);
        }
        let exe = t.link_ok(&args);
        let secs = section_table(&exe);
        let foo = secs.iter().find(|s| s.0 == "foo").expect("foo kept");
        assert_eq!(sym(&exe, "a"), foo.1, "gc={gc}");
        assert_eq!(sym(&exe, "b"), foo.1 + 16, "gc={gc}");
        for (alias, target) in names {
            assert_eq!(sym(&exe, alias), sym(&exe, target), "gc={gc}: {alias}={target}");
        }
    }
}

/// An expression may read the symbols the linker makes as well as alias
/// them, as in GNU ld and lld: `--defsym top=_end+0x100`, or a script's
/// `n = (__stop_foo - __start_foo) / 8;`, in an executable, a PIE (where
/// the value moves with the image) and under a replacing script.
#[test]
fn expressions_read_linker_made_symbols() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "m.s",
        ".text\n.globl _start\n_start: ret\n\
         .section foo,\"aw\"\n.quad 1\n.quad 2\n.data\n.quad 3\n.bss\n.zero 8\n\
         .section .init_array,\"aw\",@init_array\n.quad 0\n\
         .section .data.refs,\"aw\"\n.quad __start_foo, __stop_foo, _end, __ehdr_start\n\
         .quad _etext, __bss_start, _edata, __executable_start\n\
         .quad __init_array_start, __init_array_end\n",
    );
    let names = [
        ("a", "__start_foo", 1),
        ("b", "__stop_foo", 2),
        ("c", "_end", 3),
        ("d", "__ehdr_start", 4),
        ("e", "_etext", 5),
        ("f", "__bss_start", 6),
        ("g", "_edata", 7),
        ("h", "__executable_start", 8),
        ("i", "__init_array_start", 9),
        ("j", "__init_array_end", 10),
    ];
    let defsyms: Vec<String> =
        (names.iter()).map(|(name, target, add)| format!("--defsym={name}={target}+{add}")).collect();
    for pie in [false, true] {
        let mut args: Vec<&str> = defsyms.iter().map(String::as_str).collect();
        if pie {
            args.push("-pie");
        }
        let exe = t.link_ok(&args);
        let foo = section_table(&exe);
        let foo = foo.iter().find(|s| s.0 == "foo").expect("foo kept");
        assert_eq!(sym(&exe, "a"), foo.1 + 1, "pie={pie}");
        assert_eq!(sym(&exe, "b"), foo.1 + 18, "pie={pie}");
        for (name, target, add) in names {
            assert_eq!(sym(&exe, name), sym(&exe, target) + add, "pie={pie}: {name}={target}+{add}");
        }
    }
    // A replacing script leaves the standard bounds to its own assignments,
    // as GNU ld and lld do: reading `_end` there is an error.
    let script = "SECTIONS { . = 0x400000; .text : { *(.text) } foo : { *(foo) }\n\
         n = (__stop_foo - __start_foo) / 8;\n\
         .data : { *(.data) } .bss : { *(.bss) }\n\
         top = _end + 0x100; }\n";
    let err = link_err(&t, "unbounded", script, &[]);
    assert!(err.contains("_end"), "{err}");
    let bounds = "_etext = ADDR(.text) + SIZEOF(.text); __bss_start = ADDR(.bss);\n\
         _edata = __bss_start; _end = .;\n\
         __ehdr_start = 0; __executable_start = 0;\n\
         __init_array_start = ADDR(.init_array);\n\
         __init_array_end = ADDR(.init_array) + SIZEOF(.init_array);\n";
    let exe = link_ok(&t, "bounds", &script.replace("top =", &format!("{bounds} top =")), &[]);
    assert_eq!(sym(&exe, "n"), 2);
    assert_eq!(sym(&exe, "top"), sym(&exe, "_end") + 0x100);
}

/// A MEMORY region may start where an earlier one ends, as in ld and lld.
#[test]
fn memory_regions_read_earlier_regions() {
    let Some(t) = object_fixture() else { return };
    let exe = link_ok(
        &t,
        "regions",
        "MEMORY { a : ORIGIN = 0x400000, LENGTH = 0x10000\n\
         b : ORIGIN = ORIGIN(a) + LENGTH(a), LENGTH = 0x10000 }\n\
         SECTIONS { .text : { *(.text) } > a .data : { *(.data) } > b\n\
         x = ORIGIN(b); }\n",
        &[],
    );
    assert_eq!(sym(&exe, "x"), 0x410000);
    let data = section_table(&exe);
    let data = data.iter().find(|s| s.0 == ".data").unwrap();
    assert_eq!(data.1, 0x410000);
}

/// A MEMORY region declared twice is GNU ld's warning, and the second
/// ORIGIN and LENGTH are the ones it uses (lld refuses the script).
#[test]
fn memory_region_redeclaration_warns_and_takes_the_last() {
    let Some(t) = object_fixture() else { return };
    let (exe, out) = link(
        &t,
        "dupm",
        "MEMORY { ROM (rx) : ORIGIN = 0x400000, LENGTH = 1M }\n\
         MEMORY { ROM (rx) : ORIGIN = 0x800000, LENGTH = 1M }\n\
         SECTIONS { .text : { *(.text*) } > ROM }\n",
        &[],
    );
    assert_success(&out);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("warning: ") && stderr.contains("redeclaration of memory region `ROM`"), "{stderr}");
    let text = section_table(&exe);
    assert_eq!(text.iter().find(|s| s.0 == ".text").unwrap().1, 0x800000);
}

/// Redeclaring a region through a REGION_ALIAS name redeclares the region
/// it aliases: GNU ld warns, naming the alias, and moves the region.
#[test]
fn memory_region_redeclared_through_an_alias_moves_the_region() {
    let Some(t) = object_fixture() else { return };
    let (exe, out) = link(
        &t,
        "aliasm",
        "MEMORY { ROM (rx) : ORIGIN = 0x400000, LENGTH = 1M }\n\
         REGION_ALIAS(\"R2\", ROM)\n\
         MEMORY { R2 (rx) : ORIGIN = 0x900000, LENGTH = 1M }\n\
         SECTIONS { .text : { *(.text*) } > ROM }\n",
        &[],
    );
    assert_success(&out);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("redeclaration of memory region `R2`"), "{stderr}");
    let text = section_table(&exe);
    assert_eq!(text.iter().find(|s| s.0 == ".text").unwrap().1, 0x900000);
}

fn check_relocatable_object_reference(source: &str, expected: i32) {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("referenced.s", source);
    let script = t.write("reference.ld", "SECTIONS { .text : { *(.text) } .data : { *(.data) } } result = datum;");
    for linker in [PathBuf::from(ld), bald_bfd_executable()] {
        let partial = t.path("reference-partial.o");
        run_script(Command::new(&linker).arg("-r"), &script, &[&object], &partial);
        for consumer in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = t.path("reference.out");
            Command::new(consumer).arg("-o").arg(&output).arg(&partial).checked_output();
            assert_eq!(Command::new(output).status().unwrap().code(), Some(expected));
        }
    }
}

#[test]
fn relocatable_scripts_can_read_absolute_object_symbols() {
    check_relocatable_object_reference(
        ".text\n.globl _start\n_start: mov $result,%edi\n mov $60,%eax\n syscall\n.globl datum\n.set datum,67\n",
        67,
    );
}

#[test]
fn relocatable_scripts_keep_section_relative_object_references() {
    check_relocatable_object_reference(
        ".text\n.globl _start\n_start: mov result(%rip),%edi\n mov $60,%eax\n syscall\n.data\n.quad 0\n.globl datum\ndatum: .long 42\n",
        42,
    );
}

/// Both script evaluation and its alias's section association must follow
/// SHT_SYMTAB_SHNDX. Using the raw escape index can silently alias an unrelated
/// section, producing an executable that reads an unmapped address.
#[test]
fn scripts_read_object_symbols_with_extended_section_indices() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let mut source = String::new();
    for i in 0..65_536 {
        source.push_str(&format!(".section .pad{i},\"\"\n"));
    }
    source.push_str(
        ".section .last,\"aw\"\n.quad 0\n.globl datum\ndatum: .long 42\n\
         .text\n.globl _start\n_start: mov result(%rip),%edi\n\
         mov $60,%eax\nsyscall\n",
    );
    let object = t.object("extended.s", &source);
    let bald = bald_bfd_executable();
    for partial in [false, true] {
        let script = t.write(
            "extended.ld",
            if partial {
                "SECTIONS { .text : { *(.text) } .data : { *(.last) } result = datum; }"
            } else {
                "SECTIONS { .data : { *(.last) } result = datum; } INSERT AFTER .text;"
            },
        );
        for linker in [PathBuf::from(ld), bald.clone()] {
            let linked = t.path("extended-linked.o");
            let mut command = script_command(linker, false, partial);
            run_script(&mut command, &script, &[&object], &linked);
            assert_eq!(sym(&linked, "result"), sym(&linked, "datum"));
            if partial {
                for consumer in [PathBuf::from(ld), bald.clone()] {
                    let executable = t.path("extended.out");
                    Command::new(consumer).arg("-o").arg(&executable).arg(&linked).checked_output();
                    assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
                }
            } else {
                assert_eq!(Command::new(linked).status().unwrap().code(), Some(42));
            }
        }
    }
}

/// GNU ld's `-r` types an output section that only assigns symbols by its
/// name. As plain writable data a `.tbss` split the thread-local storage of
/// the final link: Bald refused it, and GNU ld could write a broken program.
#[test]
fn partial_scripts_type_symbol_only_sections_by_their_names() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let data = t.object("data.s", ".data\n.long 1\n");
    let bald = bald_bfd_executable();
    let shell = |t: &TestDir, linker: &Path, name: &str, body: &str| {
        let script = t.write("shell.ld", format!("SECTIONS {{ {name} : {{ {body} }} }}\n"));
        let output = t.path("shell.o");
        run_script(Command::new(linker).arg("-r"), &script, &[&data], &output);
        output
    };
    for name in [
        ".tbss",
        ".tbss.x",
        ".tdata",
        ".data.x",
        ".bss.x",
        ".noinit",
        ".lbss",
        ".ldata",
        ".init_array",
        ".init_array.5",
        ".text.x",
        ".rodata",
        ".foo",
        ".note.x",
    ] {
        for body in ["mark = .;", ". += 4;"] {
            let [expected, observed] = [Path::new(&ld), bald.as_path()].map(|linker| {
                let table = readelf_ok(&["-SW"], &shell(&t, linker, name, body));
                let line = table.lines().find_map(|line| line.split_once(&format!("] {name} "))).unwrap().1;
                let words: Vec<_> = line.split_whitespace().map(str::to_owned).collect();
                (words[0].clone(), words[5].clone())
            });
            assert_eq!(expected, observed, "{name} {{ {body} }}");
        }
    }
    let user = t.object(
        "user.s",
        ".section .tdata,\"awT\"\n.globl set\nset: .long 7\n.section .tbss,\"awT\",@nobits\n.globl zero\nzero: .skip 80\n\
         .text\n.globl _start\n_start: mov $60,%eax\nmov $42,%edi\nsyscall\n",
    );
    for linker in [PathBuf::from(ld), bald.clone()] {
        for (name, body) in [(".tbss", "mark = .;"), (".tbss.x", ". += 8;"), (".tdata", ". += 8;")] {
            let partial = shell(&t, &bald, name, body);
            let executable = t.path("tls.out");
            Command::new(&linker).arg("-o").arg(&executable).args([&partial, &user]).checked_output();
            assert_eq!(Command::new(&executable).status().unwrap().code(), Some(42), "{name} {{ {body} }}");
        }
    }
}

/// GNU ld gives an orphan to the first description of its name that holds its
/// class, or only assigns symbols. Under `-r` Bald chose the one an earlier
/// input had fed, so constructors changed order; and it skipped the latter.
#[test]
fn orphans_join_the_first_description_open_to_them() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let mut object = |tag: u8, extra: &str| {
        let source = format!(
            ".section .init_array,\"aw\",@init_array\n.quad {tag}\n\
             .section .init_array.200,\"aw\",@init_array\n.quad {tag}2\n{extra}"
        );
        t.object(&format!("orphan{tag}.s"), &source)
    };
    let (first, second) = (object(1, ".globl _start\n.text\n_start: ret\n"), object(2, ""));
    let bald = bald_bfd_executable();
    for body in [
        "{ *orphan2.o(.init_array .init_array.*) } .init_array : { *(.init_array.*) }",
        "{ *orphan2.o(.init_array) } .init_array : { *orphan1.o(.init_array.*) }",
        "{ mark = .; } .init_array : { *orphan1.o(.init_array.*) }",
        "{ *orphan1.o(.init_array.*) } .init_array : { mark = .; }",
        "{ *(.none) } .init_array : { *orphan1.o(.init_array.*) }",
    ] {
        let script = t.write("orphans.ld", format!("SECTIONS {{ .init_array : {body} }}\n"));
        for args in [&["-r"][..], &[]] {
            let [expected, observed] = [Path::new(&ld), bald.as_path()].map(|linker| {
                let output = t.path("orphans.out");
                run_script(Command::new(linker).args(args), &script, &[&first, &second], &output);
                let bytes = std::fs::read(&output).unwrap();
                let table = readelf_ok(&["-SW"], &output);
                let sections = table.lines().filter_map(|line| line.split_once("] .init_array "));
                sections
                    .map(|(_, line)| {
                        let field = |at| line.split_whitespace().nth(at).unwrap();
                        let [offset, size] = [2, 3].map(|at| usize::from_str_radix(field(at), 16).unwrap());
                        bytes[offset..][..size].iter().step_by(8).copied().collect::<Vec<u8>>()
                    })
                    .filter(|entries| !entries.is_empty())
                    .collect::<Vec<_>>()
            });
            assert_eq!(expected, observed, "{args:?} {body}");
        }
    }
}

/// GNU ld gives a section of data statements the type its name implies. Most
/// names imply none, and then the section takes no orphan. Bald took it for
/// ordinary data, and merged an orphan of two descriptions into it.
#[test]
fn orphans_join_described_data_only_of_the_type_its_name_implies() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let bald = bald_bfd_executable();
    for (name, kind) in [
        (".foo", "\"aw\""),
        (".foo", "\"ax\""),
        (".ctors", "\"aw\""),
        (".data", "\"aw\""),
        (".rodata.x", "\"a\""),
        (".note.x", "\"a\",@note"),
        (".init_array", "\"aw\",@init_array"),
        (".init_array.5", "\"aw\",@init_array"),
    ] {
        let source = format!(
            ".globl _start\n.text\n_start: ret\n.section {name},{kind}\n.quad 1\n\
             .section .claimed,{kind}\n.quad 2\n"
        );
        let input = t.object("described.s", &source);
        for (first, second) in [("BYTE(1)", "*(.claimed)"), ("BYTE(1)", "*(.none)"), ("*(.none)", "BYTE(1)")] {
            let script = t.write(
                "described.ld",
                format!("SECTIONS {{ .text : {{ *(.text) }} {name} : {{ {first} }} {name} : {{ {second} }} }}\n"),
            );
            for args in [&["-r"][..], &[]] {
                let [expected, observed] = [Path::new(&ld), bald.as_path()].map(|linker| {
                    let output = t.path("described.out");
                    run_script(Command::new(linker).args(args), &script, &[&input], &output);
                    let table = readelf_ok(&["-SW"], &output);
                    let mut sizes: Vec<_> = (table.lines())
                        .filter_map(|line| line.split_once(&format!("] {name} "))?.1.split_whitespace().nth(3))
                        .map(|size| u64::from_str_radix(size, 16).unwrap())
                        .collect();
                    sizes.sort_unstable();
                    sizes
                });
                assert_eq!(expected, observed, "{args:?} {name},{kind} {{ {first} }} {{ {second} }}");
            }
        }
    }
}

fn check_common_script(script: &str, reads_common: bool, partial: bool) {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let target = if reads_common { "result" } else { "datum" };
    let source = format!(
        ".text\n.globl _start\n_start: movl $42,datum(%rip)\n\
         mov {target}(%rip),%edi\nmov $60,%eax\nsyscall\n.comm datum,8,8\n"
    );
    let object = t.object("common.s", &source);
    let script = t.write("common.ld", script);
    let mut expected = None;
    for linker in [PathBuf::from(ld), bald_bfd_executable()] {
        let executable = t.path("common.out");
        let mut command = Command::new(linker);
        if partial {
            command.args(["-r", "-d"]);
        }
        run_script(&mut command, &script, &[&object], &executable);
        if reads_common {
            assert_eq!(sym(&executable, "result"), sym(&executable, "datum"));
        }
        let symbols = readelf_ok(&["-sW"], &executable);
        let datum = symbols.lines().find(|line| line.split_whitespace().nth(7) == Some("datum")).unwrap();
        assert!(
            datum.split_whitespace().nth(6).unwrap().parse::<u32>().is_ok(),
            "allocated COMMON must name a real section: {datum}"
        );
        // Compare the explicitly placed section's offset to GNU ld, catching
        // double rebasing even when both references use the same wrong value.
        if let Some(base) = symbol_value(&executable, "common_section") {
            let offset = sym(&executable, "datum") - if partial { 0 } else { base };
            if let Some(previous) = expected {
                assert_eq!(offset, previous);
            }
            expected = Some(offset);
        }
        if partial {
            let final_output = t.path("common-final.out");
            Command::new(ld).arg("-o").arg(&final_output).arg(&executable).checked_output();
            std::fs::rename(final_output, &executable).unwrap();
        }
        assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
    }
}

#[test]
fn insert_scripts_can_read_allocated_common_symbols() {
    check_common_script("SECTIONS { result = datum; } INSERT AFTER .text;", true, false);
}

#[test]
fn replacing_scripts_follow_common_block_alignment() {
    check_common_script(
        "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
         .bss 0x401003 : { BYTE(0); . = ALIGN(16); *(COMMON) }\n\
         common_section = ADDR(.bss); result = datum; }",
        true,
        false,
    );
}

#[test]
fn replacing_scripts_rebase_common_offsets_once() {
    check_common_script(
        "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
         .bss : { BYTE(0); *(COMMON) } common_section = ADDR(.bss); }",
        false,
        false,
    );
}

#[test]
fn partial_scripts_follow_allocated_common_block_alignment() {
    check_common_script(
        "SECTIONS { .text : { *(.text) }\n\
         .bss 0x1003 : { BYTE(0); . = ALIGN(16); *(COMMON) }\n\
         common_section = ADDR(.bss); result = datum; }",
        true,
        true,
    );
}

#[test]
fn partial_scripts_rebase_allocated_common_offsets_once() {
    check_common_script(
        "SECTIONS { .text : { *(.text) }\n\
         .bss 0x1003 : { BYTE(0); . = ALIGN(16); *(COMMON) }\n\
         common_section = ADDR(.bss); }",
        false,
        true,
    );
}

#[test]
fn common_symbols_belong_to_the_section_selected_by_the_script() {
    check_common_script(
        "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
         .storage : { *(COMMON) } result = datum; }",
        true,
        false,
    );
}

#[test]
fn partial_define_common_emits_allocated_symbols() {
    check_common_script("SECTIONS { }", false, true);
}

#[test]
fn common_blocks_follow_script_command_order() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "common-order.s",
        ".text\n.globl _start\n_start: ret\n.comm datum,8,16\n\
         .section .tail,\"aw\"\n.byte 0x6b\n",
    );
    for mode in ["replace", "insert", "partial"] {
        let prefix = if mode == "replace" { ". = 0x400000;" } else { "" };
        let suffix = if mode == "insert" { "INSERT AFTER .text;" } else { "" };
        let script = t.write(
            "common-order.ld",
            format!(
                "SECTIONS {{ {prefix} .text : {{ *(.text) }}\n\
                 .storage ALIGN(32) : {{ BYTE(0x11); . = ALIGN(16); begin = .;\n\
                 *(COMMON) end = .; . += 3; after = .; BYTE(0x5a);\n\
                 *(.tail) tail_end = .; *(COMMON) repeat_end = .;\n\
                 . = ALIGN(32); aligned = .; LONG(end - begin);\n\
                 LONG(datum - begin); finish = .; }}\n\
                 }} {suffix}"
            ),
        );
        let [expected, observed] = linker_snapshots(ld, |linker| {
            let mut command = Command::new(linker);
            if mode == "partial" {
                command.args(["-r", "-d"]);
            }
            let output = script_output(&mut command, &script, &[&object]);
            let begin = sym(&output, "begin");
            assert_eq!(sym(&output, "datum"), begin, "{mode}");
            assert_eq!(sym(&output, "end") - begin, 8, "{mode}");
            assert_eq!(sym(&output, "after") - begin, 11, "{mode}");
            assert_eq!(sym(&output, "tail_end") - begin, 13, "{mode}");
            assert_eq!(sym(&output, "repeat_end"), sym(&output, "tail_end"));
            let bytes = contents(&output, ".storage");
            let symbols: Vec<_> = ["begin", "end", "after", "tail_end", "aligned", "finish"]
                .into_iter()
                .map(|name| sym(&output, name) - begin)
                .collect();
            (symbols, bytes)
        });
        assert_eq!(observed, expected, "{mode}");
    }
}

#[test]
fn common_only_script_sections_keep_their_boundary_symbols() {
    for partial in [false, true] {
        check_common_script(
            "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
             .storage : { begin = .; *(COMMON) end = .; }\n\
             ASSERT(end - begin == 8, \"COMMON span\") result = datum; }",
            true,
            partial,
        );
    }
}

#[test]
fn common_placement_skips_dropped_script_descriptions() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object =
        t.object("common-constraint.s", ".text\n.globl _start\n_start: ret\n.data\n.quad 1\n.comm datum,8,8\n");
    let script = t.write(
        "common-constraint.ld",
        "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
         .bad : ONLY_IF_RO { *(.data) *(COMMON) }\n\
         .storage : { *(.data) . = ALIGN(8); begin = .; *(COMMON) end = .; } }",
    );
    for linker in [PathBuf::from(ld), bald_bfd_executable()] {
        let output = script_output(&mut Command::new(linker), &script, &[&object]);
        assert_eq!(sym(&output, "datum"), sym(&output, "begin"));
        assert_eq!(sym(&output, "end") - sym(&output, "begin"), 8);
        assert!(!section_table(&output).iter().any(|s| s.0 == ".bad"));
    }
}

#[test]
fn partial_script_data_commands_read_script_and_object_symbols() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("partial-data.s", ".data\n.long 0x1234\n.globl item\nitem: .long 0x5678\n");
    let script = t.write(
        "partial-data.ld",
        "SECTIONS { absolute = 0x12345678; .storage 0x2000 : {\n\
         begin = .; *(.data) end = .; LONG(end - begin); LONG(item - begin);\n\
         QUAD(ABSOLUTE(item)); LONG(absolute); LONG(. - begin); } }",
    );
    let [expected, observed] = script_snapshots(ld, &script, &object, &["-r"], |output| contents(&output, ".storage"));
    assert_eq!(observed, expected);
}

#[test]
fn common_symbols_count_as_writable_for_script_constraints() {
    skip_unless!(x86_64_host());
    let Some(ld) = system_ld() else { return };
    for (name, source) in [("common", ".comm datum,8,8\n"), ("empty", ""), ("overridden", ".comm datum,8,8\n")] {
        let mut t = TestDir::new();
        let object = t.object("constraint.s", &format!(".text\n.globl _start\n_start: ret\n{source}"));
        let override_object =
            (name == "overridden").then(|| t.object("override.s", ".data\n.globl datum\ndatum: .quad 0\n"));
        for constraint in ["ONLY_IF_RO", "ONLY_IF_RW"] {
            let script = t.write(
                "constraint.ld",
                format!(
                    "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }}\n\
                     .check : {constraint} {{ begin = .; *(COMMON) end = .; }}\n\
                     .fallback : {{ *(COMMON) }} }}"
                ),
            );
            let [expected, observed] = linker_snapshots(ld, |linker| {
                let output = t.path("constraint.out");
                Command::new(linker)
                    .arg("-T")
                    .arg(&script)
                    .arg("-o")
                    .arg(&output)
                    .arg(&object)
                    .args(override_object.as_ref())
                    .checked_output();
                ["begin", "end"].map(|symbol| symbol_value(&output, symbol))
            });
            assert_eq!(observed, expected, "{name} {constraint}");
        }
    }
}

#[test]
fn common_symbols_name_their_actual_output_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "common-section.s",
        ".text\n.globl _start\n_start: ret\n\
        .comm datum,8,8\n.bss\n.zero 3\n",
    );
    for args in [&[][..], &["-shared"][..]] {
        let output = link_ok(
            &t,
            "common-section",
            "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
         .storage : { *(COMMON) } .bss : { *(.bss) } }",
            args,
        );
        let headers = readelf_ok(&["-SW"], &output);
        let section = headers
            .lines()
            .find(|l| l.contains(" .storage "))
            .unwrap()
            .split_once(']')
            .unwrap()
            .0
            .trim()
            .trim_start_matches('[')
            .trim();
        let symbols = readelf_ok(&["-sW"], &output);
        let datum = symbols.lines().find(|l| l.split_whitespace().nth(7) == Some("datum")).unwrap();
        assert_eq!(datum.split_whitespace().nth(6), Some(section), "{symbols}\n{headers}");
        if !args.is_empty() {
            let dynamic = readelf_ok(&["--dyn-syms", "-W"], &output);
            let datum = dynamic.lines().find(|l| l.split_whitespace().nth(7) == Some("datum")).unwrap();
            assert_eq!(datum.split_whitespace().nth(6), Some(section), "{dynamic}");
        }
    }
}

#[test]
fn common_storage_makes_data_command_sections_writable() {
    check_common_script(
        "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
         . = ALIGN(4096); .storage : { BYTE(0); *(COMMON) } result = datum; }",
        true,
        false,
    );
    check_common_script(
        "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
         . = ALIGN(4096); .storage (NOLOAD) : { BYTE(0); *(COMMON) } result = datum; }",
        true,
        false,
    );
}

#[test]
fn input_section_flags_prefix_filters_ordinary_sections() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "filtered.s",
        ".text\n.globl _start\n_start: ret\n\
         .section .one,\"a\"\n.quad 17\n.section .two,\"aw\"\n.quad 34\n",
    );
    for spec in [
        "INPUT_SECTION_FLAGS(SHF_WRITE & !SHF_EXECINSTR) *(.one .two)",
        "KEEP(INPUT_SECTION_FLAGS(SHF_WRITE & !SHF_EXECINSTR) *(.one .two))",
    ] {
        let script = t.write(
            "filtered.ld",
            format!(
                "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }}\n\
                 .picked : {{ {spec} }} .rest : {{ *(.one .two) }} }}"
            ),
        );
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = script_output(&mut Command::new(linker), &script, &[&object]);
            assert_eq!(contents(&output, ".picked"), 34u64.to_le_bytes(), "{spec}");
            assert_eq!(contents(&output, ".rest"), 17u64.to_le_bytes(), "{spec}");
        }
    }
}

#[test]
fn scripts_discard_allocated_common_symbols() {
    skip_unless!(x86_64_host());
    let Some(ld) = system_ld() else { return };
    for (source, args, accepted, tentative) in [
        ("", &[][..], true, false),
        ("", &["-shared"][..], true, false),
        ("", &["-r", "-d"][..], true, false),
        (".data\n.quad datum\n", &["-shared", "--no-define-common"][..], true, false),
        (".text\n.quad datum\n", &[][..], false, false),
        (".text\n.quad datum\n", &["-r", "-d"][..], false, false),
        (".text\n.quad datum\n", &["-shared"][..], false, false),
        (".text\n.quad datum\n", &["-r"][..], true, true),
        (".section .debug_info,\"\"\n.quad datum+3\n", &[][..], true, false),
        (".section .debug_info,\"\"\n.quad datum+3\n", &["-r", "-d"][..], true, false),
        (".section .debug_info,\"\"\n.quad datum+3\n", &["--emit-relocs"][..], true, false),
        (".section .dead,\"a\"\n.quad datum\n", &["--gc-sections"][..], true, false),
    ] {
        let mut t = TestDir::new();
        let object =
            t.object("discard-common.s", &format!(".text\n.globl _start\n_start: ret\n.comm datum,8,8\n{source}"));
        let script = t.write(
            "discard-common.ld",
            "SECTIONS { . = 0x400000; .text : { *(.text) }\n\
             /DISCARD/ : { *(COMMON) } .storage : { *(COMMON) } }",
        );
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = t.path("discard-common.out");
            let result = Command::new(linker)
                .args(args)
                .args(["-e", "_start", "-T"])
                .arg(&script)
                .arg("-o")
                .arg(&output)
                .arg(&object)
                .output()
                .unwrap();
            assert_eq!(result.status.success(), accepted, "{source:?} {args:?}: {result:?}");
            if !accepted {
                let error = String::from_utf8_lossy(&result.stderr);
                assert!(error.contains("datum") && error.contains("discarded"), "{error}");
                continue;
            }
            assert!(!section_table(&output).iter().any(|s| s.0 == ".storage" && s.2 != 0));
            let symbols = readelf_ok(&["--symbols", "-W"], &output);
            let datum = symbols
                .split("Symbol table '.symtab'")
                .nth(1)
                .unwrap()
                .lines()
                .find(|l| l.split_whitespace().nth(7) == Some("datum"));
            if !args.contains(&"--no-define-common") {
                assert_eq!(datum.is_some(), tentative, "{symbols}");
            }
            if let Some(datum) = datum
                && tentative
            {
                assert_eq!(datum.split_whitespace().nth(6), Some("COM"));
            }
            if args.contains(&"-shared") {
                let symbols = readelf_ok(&["--dyn-syms", "-W"], &output);
                let datum = symbols.lines().find(|l| l.split_whitespace().nth(7) == Some("datum")).unwrap();
                let unallocated = args.contains(&"--no-define-common");
                assert_eq!(datum.split_whitespace().nth(6), Some(if unallocated { "UND" } else { "ABS" }), "{symbols}");
                assert_eq!(datum.split_whitespace().nth(1), Some("0000000000000000"));
                assert_eq!(datum.split_whitespace().nth(2), Some(if unallocated { "0" } else { "8" }));
            }
            if source.contains("debug_info") {
                assert!(readelf_ok(&["-x", ".debug_info"], &output).contains("00000000 00000000"));
                if !args.is_empty() {
                    assert!(readelf_ok(&["-Wr"], &output).contains("R_X86_64_NONE"));
                }
            }
        }
    }
}

#[test]
fn common_discards_preserve_prior_placements_and_nonmatching_specs() {
    for descriptions in [
        ".storage : { *(COMMON) } /DISCARD/ : { *(COMMON) }",
        "/DISCARD/ : { nonexistent*.o(COMMON) } .storage : { *(COMMON) }",
        "/DISCARD/ : { *(EXCLUDE_FILE(*common*) COMMON) } .storage : { *(COMMON) }",
    ] {
        for partial in [false, true] {
            check_common_script(
                &format!("SECTIONS {{ . = 0x400000; .text : {{ *(.text) }} {descriptions} result = datum; }}"),
                true,
                partial,
            );
        }
    }
}

#[test]
fn discarded_common_values_are_zero_in_script_expressions() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("zero-common.s", ".text\n.globl _start\n_start: ret\n.comm datum,8,8\n");
    let script = t.write("zero-common.ld", "SECTIONS { . = 0x400000; .text : { *(.text) } /DISCARD/ : { *(COMMON) } alias = datum; .values : { QUAD(datum) } ASSERT(alias == 0, \"discarded value\") }");
    for args in [&[][..], &["-r", "-d"][..], &["-shared"][..]] {
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = script_output(Command::new(linker).args(args), &script, &[&object]);
            assert_eq!(sym(&output, "alias"), 0);
            assert_eq!(contents(&output, ".values"), [0; 8]);
        }
    }
}

#[test]
fn discarded_common_does_not_satisfy_later_script_constraints() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("constraint-discard.s", ".text\n.globl _start\n_start: ret\n.comm datum,8,8\n");
    for prefix in ["", ".reject : ONLY_IF_RO { *(COMMON) }"] {
        for constraint in ["ONLY_IF_RO", "ONLY_IF_RW"] {
            let script = t.write("constraint-discard.ld", format!(
                    "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }} {prefix} /DISCARD/ : {{ *(COMMON) }} .after : {constraint} {{ begin = .; *(COMMON) end = .; }} }}"
                ));
            let [expected, observed] = script_snapshots(ld, &script, &object, &[], |output| {
                ["begin", "end"].map(|name| symbol_value(&output, name))
            });
            assert_eq!(observed, expected, "{prefix} {constraint}");
        }
    }
}

#[test]
fn common_discard_ignores_flag_filters_and_keeps_strong_overrides() {
    skip_unless!(x86_64_host());
    let Some(ld) = system_ld() else { return };
    for overridden in [false, true] {
        let mut t = TestDir::new();
        let common =
            t.object("discard-flags.s", ".text\n.globl _start\n_start: ret\n.comm datum,8,8\n.data\n.quad datum\n");
        let strong = overridden.then(|| t.object("strong.s", ".data\n.globl datum\ndatum: .quad 42\n"));
        for flags in ["SHF_WRITE", "!SHF_WRITE", "SHF_EXECINSTR", "!SHF_ALLOC"] {
            let script = t.write("discard-flags.ld", format!(
                    "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }} /DISCARD/ : {{ INPUT_SECTION_FLAGS({flags}) *(COMMON) }} .storage : {{ *(COMMON) }} }}"
                ));
            for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                let output = t.path("discard-flags.out");
                let result = Command::new(linker)
                    .arg("-T")
                    .arg(&script)
                    .arg("-o")
                    .arg(&output)
                    .arg(&common)
                    .args(strong.as_ref())
                    .output()
                    .unwrap();
                assert_eq!(result.status.success(), overridden, "{flags}: {result:?}");
                if overridden {
                    assert!(symbol_value(&output, "datum").is_some());
                }
            }
        }
    }
}

#[test]
fn partial_common_discards_write_debug_range_tombstones() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "ranges-common.s",
        ".text\n.globl _start\n_start: ret\n.comm datum,8,8\n.section .debug_ranges,\"\"\n.quad datum+3\n",
    );
    let script = t.write("ranges-common.ld", "SECTIONS { .text : { *(.text) } /DISCARD/ : { *(COMMON) } .debug_ranges : { BYTE(0x7f); *(.debug_ranges) BYTE(0x6e); } }");
    for linker in [PathBuf::from(ld), bald_bfd_executable()] {
        let output = script_output(Command::new(linker).args(["-r", "-d"]), &script, &[&object]);
        let bytes = readelf_ok(&["-x", ".debug_ranges"], &output);
        let hex: String = bytes
            .lines()
            .find(|line| line.trim_start().starts_with("0x"))
            .unwrap()
            .split_whitespace()
            .skip(1)
            .take(3)
            .collect();
        assert_eq!(hex, "7f01000000000000006e", "{bytes}");
        let relas = readelf_ok(&["-Wr"], &output);
        assert!(relas.contains("R_X86_64_NONE"), "{relas}");
    }
}

#[test]
fn partial_scripts_write_data_and_fill_in_nonallocated_sections() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object =
        t.object("debug-script.s", ".text\n.globl _start\n_start: ret\n.section .debug_info,\"\"\n.byte 0x11\n");
    let script = t.write("debug-script.ld", "SECTIONS { .text : { *(.text) } .debug_info : { BYTE(0xaa); *(.debug_info) FILL(0x65); . += 3; BYTE(0xbb); } }");
    for linker in [PathBuf::from(ld), bald_bfd_executable()] {
        let output = t.path("debug-script.out");
        run_script(Command::new(linker).arg("-r"), &script, &[&object], &output);
        let bytes = readelf_ok(&["-x", ".debug_info"], &output);
        assert!(bytes.contains("aa116565 65bb"), "{bytes}");
    }
}

/// `INPUT_SECTION_FLAGS(SHF_EXECINSTR) *(*)` took common symbols, which it does
/// not match, into the read-only code segment.
#[test]
fn flagged_wildcards_do_not_take_leftover_commons() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "wild-common.s",
        ".text\n.globl _start\n_start: movl $5, datum(%rip)\nmovl $60, %eax\nmovl datum(%rip), %edi\nsyscall\n\
         .comm datum,8,8\n.data\n.quad 1\n",
    );
    for bss in ["", ".bss : { *(.bss) }", ".bss : { *(.bss COMMON) }"] {
        let script = t.write(
            "wild-common.ld",
            format!(
                "ENTRY(_start) PHDRS {{ code PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); }} SECTIONS {{ . = 0x400000;
                 .code : {{ INPUT_SECTION_FLAGS(SHF_EXECINSTR) *(*) }} :code . = 0x500000;
                 .init : {{ INPUT_SECTION_FLAGS(SHF_WRITE) *(*) }} :data {bss} }}"
            ),
        );
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = script_output(&mut Command::new(linker), &script, &[&object]);
            assert!(symbol_value(&output, "datum").unwrap() >= 0x500000, "{bss}");
            assert_eq!(contents(&output, ".init"), 1u64.to_le_bytes(), "{bss}");
            assert_eq!(Command::new(&output).status().unwrap().code(), Some(5), "{bss}");
        }
    }
}

#[test]
fn common_placement_honors_input_section_flags() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("filtered-common.s", ".text\n.globl _start\n_start: ret\n.comm datum,8,8\n");
    for flags in ["SHF_WRITE", "SHF_ALLOC", "SHF_EXECINSTR", "!SHF_WRITE", "!SHF_ALLOC"] {
        // Without a pattern that takes them, commons go to the flagged one.
        let fallback = ".fallback : { BYTE(2); *(COMMON) }";
        for (args, fallback) in [(&[][..], fallback), (&["-r", "-d"][..], fallback), (&[][..], "")] {
            let script = t.write(
                "filtered-common.ld",
                format!(
                    "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }}\n\
                     .filtered : {{ BYTE(1); INPUT_SECTION_FLAGS({flags}) *(COMMON) }}\n\
                     {fallback} }}"
                ),
            );
            let [expected, observed] = script_snapshots(ld, &script, &object, args, |output| {
                let observed: Vec<_> =
                    section_table(&output).into_iter().filter(|s| s.0 == ".filtered" || s.0 == ".fallback").collect();
                observed
            });
            assert_eq!(observed, expected, "{flags} {args:?} {fallback}");
        }
    }
}

#[test]
fn common_blocks_follow_script_subalign() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object =
        t.object("subalign-common.s", ".text\n.globl _start\n_start: ret\n.comm datum,8,16\n.comm other,3,8\n");
    for alignment in [1, 2, 4, 8, 12, 32] {
        let script = t.write(
            "subalign-common.ld",
            format!(
                "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }}\n\
             .storage : SUBALIGN({alignment}) {{ BYTE(1); begin = .;\n\
             *(COMMON) end = .; BYTE(2); }} }}"
            ),
        );
        let [expected, observed] = script_snapshots(ld, &script, &object, &["--sort-common=descending"], |output| {
            let values = ["begin", "datum", "other", "end"].map(|name| sym(&output, name));
            (values, contents(&output, ".storage"))
        });
        assert_eq!(observed, expected, "SUBALIGN({alignment})");
    }
}

#[test]
fn script_data_survives_discarding_every_input_section() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("discard-input.s", ".text\n.byte 0\n");
    let script = t.write(
        "discard-input.ld",
        "SECTIONS { /DISCARD/ : { *(.text .data .bss) }\n\
         .storage 0x400000 : { begin = .; BYTE(0x11); . += 3; LONG(0x12345678); end = .; } }",
    );
    for args in [&[][..], &["-r"][..]] {
        let [expected, observed] = script_snapshots(ld, &script, &object, args, |output| {
            assert_eq!(sym(&output, "end") - sym(&output, "begin"), 8);
            let observed = contents(&output, ".storage");
            assert_eq!(observed, [0x11, 0, 0, 0, 0x78, 0x56, 0x34, 0x12]);
            observed
        });
        assert_eq!(observed, expected);
    }
}

#[test]
fn wildcard_script_patterns_claim_common_storage() {
    for pattern in ["COM*", "C?MMON", "[C]OMMON", "SORT_BY_NAME(COM*)"] {
        check_common_script(
            &format!(
                "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }}\n\
                .storage : {{ begin = .; *({pattern}) end = .; }}\n\
                ASSERT(end - begin == 8, \"COMMON wildcard\") result = datum; }}"
            ),
            true,
            false,
        );
    }
}

#[test]
fn partial_scripts_replay_nonallocated_symbols_and_alignment_in_order() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object =
        t.object("debug-order.s", ".text\n.globl _start\n_start: ret\n.section .debug_info,\"\"\n.byte 17,18,19\n");
    for (address, kind, body) in [
        ("", "", "*(.debug_info)"),
        ("0", "(INFO)", "BYTE(170); *(.debug_info) FILL(0x65); . = ALIGN(8);"),
        ("0x8001", "(INFO)", "BYTE(170); *(.debug_info) FILL(0x65); . = ALIGN(8);"),
    ] {
        let script = t.write(
            "debug-order.ld",
            format!(
                "SECTIONS {{ .text 0x1000 : {{ *(.text) }} \
                 .debug_info {address} {kind} : {{ begin = .; start = ABSOLUTE(.); \
                 {body} end = .; finish = ABSOLUTE(.); }} \
                 after = ABSOLUTE(.); .next : {{ next = ABSOLUTE(.); BYTE(3) }} }}"
            ),
        );
        let [expected, observed] = script_snapshots(ld, &script, &object, &["-r"], |output| {
            let values = ["begin", "end", "start", "finish", "after", "next"].map(|name| sym(&output, name));
            let dump = readelf_ok(&["-x", ".debug_info"], &output);
            let bytes: Vec<_> = dump
                .lines()
                .filter(|line| line.trim_start().starts_with("0x"))
                .map(|line| {
                    line.split_whitespace()
                        .skip(1)
                        .take_while(|word| {
                            word.len().is_multiple_of(2) && word.bytes().all(|byte| byte.is_ascii_hexdigit())
                        })
                        .collect::<String>()
                })
                .collect();
            (values, bytes)
        });
        assert_eq!(observed, expected, "{address} {kind} {body}");
    }
}

fn script_section_snapshot(path: &Path, name: &str) -> (String, u64, u64, String, Vec<String>) {
    let sections = readelf_ok(&["-SW"], path);
    let fields: Vec<_> = sections
        .lines()
        .find(|line| line.split_whitespace().any(|word| word == name))
        .unwrap_or_else(|| panic!("missing {name}: {sections}"))
        .split_whitespace()
        .collect();
    let start = fields.iter().position(|&word| word == name).unwrap();
    let flags = fields[start + 6];
    let flags = if flags.chars().all(|c| c.is_ascii_alphabetic()) { flags } else { "" };
    let bytes = section_hex_words(path, name);
    (
        fields[start + 1].into(),
        u64::from_str_radix(fields[start + 2], 16).unwrap(),
        u64::from_str_radix(fields[start + 4], 16).unwrap(),
        flags.into(),
        bytes,
    )
}

#[test]
fn output_section_types_and_script_data_match_gnu() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "section-types.s",
        ".text\n.globl _start\n_start: ret\n.section .payload,\"aw\"\n.byte 17,18,19\n\
         .section .debug_info,\"\"\n.byte 33,34,35\n.section .zero,\"aw\",@nobits\n.space 3\n",
    );
    for partial in [false, true] {
        for kind in ["", "(INFO)", "(COPY)", "(DSECT)", "(OVERLAY)", "(NOLOAD)"] {
            for input in [".payload", ".debug_info", ".zero", ""] {
                for writes_bytes in [false, true] {
                    if input.is_empty() && !writes_bytes {
                        continue;
                    }
                    let body = format!(
                        "{} {}",
                        if input.is_empty() { String::new() } else { format!("*({input})") },
                        if writes_bytes { "BYTE(170);" } else { "" }
                    );
                    let script = t.write(
                        "section-types.ld",
                        format!(
                            "SECTIONS {{ .text 0x400000 : {{ *(.text) }} .storage 0x8001 {kind} : {{\
                         begin = .; start = ABSOLUTE(.); {body} end = .; finish = ABSOLUTE(.); }}\
                         after = ABSOLUTE(.); /DISCARD/ : {{ *(.payload .debug_info .zero .data .bss) }} }}"
                        ),
                    );
                    // Bald keeps a non-allocated NOLOAD section's bytes; GNU ld zeroes them.
                    let kept = kind == "(NOLOAD)" && input == ".debug_info" && !writes_bytes;
                    let snapshots = linker_cases(ld, [false, true]).map(|(bald, linker)| {
                        let output = script_output(&mut script_command(linker, false, partial), &script, &[&object]);
                        let values = ["begin", "end", "start", "finish", "after"].map(|name| sym(&output, name));
                        let mut observed = (script_section_snapshot(&output, ".storage"), values);
                        if kept {
                            let zeros = if bald { ["212223"] } else { ["000000"] };
                            assert_eq!(std::mem::take(&mut observed.0.4), zeros, "partial={partial}, bald={bald}");
                        }
                        observed
                    });
                    assert_data_snapshot(
                        snapshots,
                        format_args!("partial={partial}, {kind}, {input}, data={writes_bytes}"),
                        |o| unwritable(&mut o.0.3),
                    );
                }
            }
        }
    }
}

#[test]
fn unused_section_provides_do_not_evaluate_their_expressions() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("unused-provide.s", ".text\n.globl _start\n_start: ret\n.globl overridden\n.set overridden,7\n.section .debug_info,\"\"\n.byte 33\n");
    for mode in ["final", "partial", "insert"] {
        for section in [".text", ".debug_info"] {
            let script = t.write(
                "unused-provide.ld",
                format!(
                    "SECTIONS {{ {section} {} : {{ PROVIDE(unused = missing_symbol);\
                 PROVIDE_HIDDEN(unused_hidden = missing_hidden_symbol); *({section})\
                 PROVIDE(overridden = another_missing_symbol);\
                 PROVIDE(used = ABSOLUTE(9)); PROVIDE(indirect = ABSOLUTE(used)); }} value = indirect; }} {}",
                    if mode == "insert" { "" } else { "0x400000" },
                    if mode == "insert" { "INSERT AFTER .data;" } else { "" }
                ),
            );
            for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                let mut command = Command::new(linker);
                if mode == "partial" {
                    command.arg("-r");
                }
                let output = script_output(&mut command, &script, &[&object]);
                assert_eq!(sym(&output, "overridden"), 7);
                assert_eq!(sym(&output, "value"), 9);
                assert!(symbol_value(&output, "unused").is_none());
                assert!(symbol_value(&output, "unused_hidden").is_none());
            }
        }
    }
}

#[test]
fn referenced_section_provides_still_evaluate_their_expressions() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("used-provide.s", ".text\n.globl _start\n_start: ret\n.quad used\n");
    let script =
        t.write("used-provide.ld", "SECTIONS { .text 0x400000 : { *(.text) PROVIDE(used = missing_symbol); } }");
    for partial in [false, true] {
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = t.path("used-provide.out");
            let mut command = script_command(linker, false, partial);
            let result = command.arg("-T").arg(&script).arg(&object).arg("-o").arg(&output).output().unwrap();
            assert!(!result.status.success());
            assert!(String::from_utf8_lossy(&result.stderr).contains("missing_symbol"));
        }
    }
}

#[test]
fn section_dot_cannot_move_before_its_start() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("backwards-section.s", ".text\n.globl _start\n_start: ret\n");
    for partial in [false, true] {
        for (prefix, movement) in [
            ("", ". = ABSOLUTE(0x7000);"),
            ("BYTE(1);", ". = ABSOLUTE(0x7000);"),
            ("", ". += -1;"),
            ("BYTE(1);", ". += -1;"),
        ] {
            let script = t.write("backwards-section.ld", format!(
                    "SECTIONS {{ .text 0x400000 : {{ *(.text) }} .storage 0x8000 : {{ {prefix} {movement} BYTE(170); }} }}"
                ));
            for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                let mut command = script_command(linker, false, partial);
                let result = command
                    .arg("-T")
                    .arg(&script)
                    .input_output(&object, t.path("backwards-section.out"))
                    .output()
                    .unwrap();
                assert!(!result.status.success(), "accepted a backwards dot: {prefix}");
                assert!(String::from_utf8_lossy(&result.stderr).contains("backwards"));
            }
        }
    }
}

#[test]
fn final_nonallocated_sections_replay_data_symbols_and_dynamic_padding() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object =
        t.object("nonalloc-final.s", ".text\n.globl _start\n_start: ret\n.section .debug_info,\"\"\n.byte 17,18,19\n");
    for partial in [false, true] {
        for address in ["0", "0x8001"] {
            let script = t.write(
                "nonalloc-final.ld",
                format!(
                    "SECTIONS {{ .text 0x400000 : {{ *(.text) }} .metadata {address} (INFO) : {{\
                 begin = .; BYTE(170); *(.debug_info) FILL(0x65); . = ALIGN(8); aligned = .;\
                 . += 3; . = aligned + 5; BYTE(187); LONG(end - begin); end = .; }}\
                 after = ABSOLUTE(.); .tail : {{ tail = ABSOLUTE(.); BYTE(204); }} }}"
                ),
            );
            let [expected, observed] = x86_snapshots(ld, &script, &object, false, partial, |output| {
                let values = ["begin", "aligned", "end", "after", "tail"].map(|name| sym(&output, name));
                (script_section_snapshot(&output, ".metadata"), values)
            });
            assert_eq!(observed, expected);
        }
    }
}

#[test]
fn nonallocated_section_types_keep_memory_region_selection() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "info-memory.s",
        ".text\n.globl _start\n_start: ret\n\
        .section .payload,\"aw\"\n.byte 17,18,19\n.section .ro_payload,\"a\"\n.byte 33,34,35\n\
        .section .debug_info,\"\"\n.byte 49,50,51\n",
    );
    for partial in [false, true] {
        for attributes in ["r", "a", "i"] {
            for input in [".payload", ".ro_payload", ".debug_info"] {
                for data in ["", "BYTE(170);"] {
                    for at in ["", "AT(0x700000)"] {
                        let script = t.write(
                            "info-memory.ld",
                            format!(
                                "MEMORY {{ ROM ({attributes}) : ORIGIN = 0x400000, LENGTH = 64K \
                             RAM (rw) : ORIGIN = 0x500000, LENGTH = 64K }}\
                             SECTIONS {{ .text 0x600000 : {{ *(.text) }}\
                             .metadata (INFO) : {at} {{ {data} *({input}) }}\
                             .tail : {{ BYTE(1) }} > RAM \
                             metadata_start = ABSOLUTE(ADDR(.metadata));\
                             metadata_load = ABSOLUTE(LOADADDR(.metadata));\
                             tail_start = ABSOLUTE(ADDR(.tail)); tail_load = ABSOLUTE(LOADADDR(.tail));\
                             /DISCARD/ : {{ *(.payload .ro_payload .debug_info .data .bss) }} }}"
                            ),
                        );
                        let [expected, observed] = x86_snapshots(ld, &script, &object, false, partial, |output| {
                            let values = ["metadata_start", "metadata_load", "tail_start", "tail_load"]
                                .map(|name| sym(&output, name));
                            (script_section_snapshot(&output, ".metadata"), values)
                        });
                        assert_eq!(observed, expected, "partial={partial}, ({attributes}), {input}, {data}, {at}");
                    }
                }
            }
        }
    }
}

#[test]
fn noload_sections_suppress_input_relocations_and_undefined_references() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "noload-relocs.s",
        ".text\n.globl _start\n_start: ret\n\
        .section .payload,\"aw\"\n.quad _start+3,missing+7,datum\n\
        .section .debug_info,\"\"\n.quad _start+3,missing+7,datum\n.comm datum,8,8\n",
    );
    for input in [".payload", ".debug_info"] {
        for args in [&[][..], &["--emit-relocs"][..], &["-r", "-d"][..]] {
            let script = t.write(
                "noload-relocs.ld",
                format!(
                    "SECTIONS {{ .text 0x400000 : {{ *(.text) }} .metadata 0x8000 (NOLOAD) : {{ *({input}) }}\
                 /DISCARD/ : {{ *(COMMON .payload .debug_info .data .bss) }} }}"
                ),
            );
            let mut expected = None;
            for (bald, linker) in [(false, PathBuf::from(ld)), (true, bald_bfd_executable())] {
                let output = t.path("noload-relocs.out");
                let result = Command::new(linker)
                    .args(args)
                    .arg("-T")
                    .arg(&script)
                    .input_output(&object, &output)
                    .output()
                    .unwrap();
                // Bald keeps and relocates a non-allocated NOLOAD input's
                // bytes, where GNU ld zeroes them, so a final link needs
                // what they reference defined, as outside NOLOAD.
                if bald && input == ".debug_info" && !args.contains(&"-r") {
                    let stderr = String::from_utf8_lossy(&result.stderr);
                    assert!(
                        !result.status.success() && stderr.contains("undefined reference to `missing'"),
                        "{stderr}"
                    );
                    continue;
                }
                assert_success(&result);
                let relas = readelf_ok(&["-Wr"], &output);
                assert!(!relas.contains(".rela.metadata"), "{relas}");
                let mut observed = script_section_snapshot(&output, ".metadata");
                if input == ".debug_info" {
                    let contents = std::mem::take(&mut observed.4).concat();
                    assert!(bald || contents.bytes().all(|byte| byte == b'0'), "{contents}");
                }
                if let Some(previous) = &expected {
                    assert_eq!(&observed, previous);
                }
                expected = Some(observed);
            }
        }
    }
}

#[test]
fn noload_only_excuses_references_in_its_own_inputs() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "noload-live-ref.s",
        ".text\n.globl _start\n_start: ret\n.quad missing\n\
        .section .payload,\"aw\"\n.quad missing\n",
    );
    let script = t
        .write("noload-live-ref.ld", "SECTIONS { .text 0x400000 : { *(.text) } .metadata (NOLOAD) : { *(.payload) } }");
    for linker in [PathBuf::from(ld), bald_bfd_executable()] {
        let result = Command::new(linker)
            .arg("-T")
            .arg(&script)
            .input_output(&object, t.path("noload-live-ref.out"))
            .output()
            .unwrap();
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("missing"));
    }
}

#[test]
fn discarded_input_references_do_not_keep_discarded_common_live() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "dead-common-ref.s",
        ".text\n.globl _start\n_start: ret\n\
        .section .junk,\"aw\"\n.quad datum\n.comm datum,8,8\n",
    );
    let script =
        t.write("dead-common-ref.ld", "SECTIONS { .text 0x400000 : { *(.text) } /DISCARD/ : { *(COMMON .junk) } }");
    for args in [&[][..], &["-r", "-d"][..]] {
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = t.path("dead-common-ref.out");
            run_script(Command::new(linker).args(args), &script, &[&object], &output);
            assert!(symbol_value(&output, "datum").is_none());
        }
    }
}

#[test]
fn script_body_overflow_is_a_diagnostic_instead_of_a_panic() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("overflow.s", ".text\n.globl _start\n_start: ret\n");
    for args in [&[][..], &["-r"][..]] {
        for command in [". += 3;", "QUAD(0);", ". = ALIGN(16);", ". = ALIGN(12);"] {
            let script = t.write("overflow.ld", format!(
                    "SECTIONS {{ .text : {{ *(.text) . += 0x7fffffffffffffff; . += 0x7fffffffffffffff; {command} }} /DISCARD/ : {{ *(*) }} }}"
                ));
            for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                let result = Command::new(&linker)
                    .args(args)
                    .arg("-T")
                    .arg(&script)
                    .input_output(&object, t.path("overflow.out"))
                    .output()
                    .unwrap();
                assert!(!result.status.success(), "{linker:?} accepted overflowing {command}");
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert!(!stderr.contains("panicked"), "{stderr}");
                if linker == bald_bfd_executable() {
                    assert!(stderr.contains("address space"), "{stderr}");
                    assert!(!stderr.contains("internal"), "{stderr}");
                }
            }
        }
    }
}

#[test]
fn discarded_local_references_in_noload_and_discarded_inputs_are_ignored() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "discard-local.s",
        ".text\n.globl _start\n_start: ret\n\
        .section .drop,\"aw\"\nlocal: .byte 1\n.section .payload,\"aw\"\n.quad local\n",
    );
    for args in [&[][..], &["-r"][..], &["--emit-relocs"][..]] {
        for noload in [true, false] {
            let body = if noload { ".payload (NOLOAD) : { *(.payload) }" } else { "/DISCARD/ : { *(.payload) }" };
            let mut expected = None;
            for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                let bald = linker == bald_bfd_executable();
                let discard = if bald { "" } else { "/DISCARD/ : { *(.drop) }" };
                let script = t.write(
                    "discard-local.ld",
                    format!("SECTIONS {{ .text 0x400000 : {{ *(.text) }} {body} {discard} }}"),
                );
                let mut command = Command::new(linker);
                if bald {
                    command.arg("--discard-section=.drop");
                }
                let output = script_output(command.args(args), &script, &[&object]);
                assert!(!readelf_ok(&["-SW"], &output).contains(".drop"));
                if noload {
                    let observed = script_section_snapshot(&output, ".payload");
                    if let Some(previous) = &expected {
                        assert_eq!(&observed, previous);
                    }
                    expected = Some(observed);
                    assert!(!readelf_ok(&["-Wr"], &output).contains(".rela.payload"));
                }
            }
        }
    }
}

#[test]
fn discarded_local_references_in_live_inputs_remain_errors() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "discard-live-local.s",
        ".text\n.globl _start\n_start: ret\n\
        .section .drop,\"aw\"\nlocal: .byte 1\n.section .payload,\"aw\"\n.quad local\n",
    );
    let script =
        t.write("discard-live-local.ld", "SECTIONS { .text 0x400000 : { *(.text) } .payload : { *(.payload) } }");
    let result = bald_ld()
        .arg("--discard-section=.drop")
        .arg("-T")
        .arg(script)
        .input_output(object, t.path("discard-live-local.out"))
        .output()
        .unwrap();
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("defined in discarded section"));
}

/// A live reference to a global whose section `/DISCARD/` removed is an
/// error, as in GNU ld and lld, not a silent address zero.
#[test]
fn script_discarded_global_definitions_refuse_live_references() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let caller = t.object("discard-global-caller.s", ".section .text.s,\"ax\"\n.globl _start\n_start: call g\n");
    let callee = t.object("discard-global-callee.s", ".section .text.g,\"ax\"\n.globl g\ng: ret\n");
    let script =
        t.write("discard-global.ld", "SECTIONS { /DISCARD/ : { *discard-global-callee.o(*) } .text : { *(.text*) } }");
    // --noinhibit-exec reports the reference and writes the output anyway,
    // as GNU ld does.
    for noinhibit in [false, true] {
        let output = t.path(&format!("discard-global-{noinhibit}.out"));
        let result = bald_ld()
            .arg("-T")
            .arg(&script)
            .arg(&caller)
            .arg(&callee)
            .args(noinhibit.then_some("--noinhibit-exec"))
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap();
        assert_eq!(result.status.success(), noinhibit);
        assert_eq!(output.exists(), noinhibit);
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(
            stderr.contains("`g' referenced in section `.text.s'")
                && stderr.contains("defined in discarded section `.text.g'"),
            "{stderr}"
        );
    }
}

#[test]
fn insert_nonallocated_bodies_replay_at_their_actual_addresses() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "insert-metadata.s",
        ".text\n.globl _start\n_start: ret\n\
        .section .debug_info\n.byte 1,2\n.global marker\nmarker: .byte 3\n",
    );
    for kind in ["INFO", "COPY", "DSECT", "OVERLAY"] {
        for address in ["", "0", "0x8001"] {
            for direction in ["AFTER", "BEFORE"] {
                if address.is_empty() && direction == "BEFORE" {
                    continue;
                }
                let script = t.write("insert-metadata.ld", format!(
                        "SECTIONS {{ .metadata {address} ({kind}) : {{ begin = .; BYTE(0xaa) . = ALIGN(4); *(.debug_info) \
                    FILL(0x65) . = ALIGN(8); aligned = .; . += 3; . = aligned + 5; \
                    LONG(end - begin); LONG(marker - begin); end = .; }} \
                    after = ABSOLUTE(.); .tail (INFO) : {{ BYTE(0xcc) }} }} INSERT {direction} .text;"
                    ));
                let [expected, observed] =
                    script_snapshots(ld, &script, &object, &["--section-start=.text=0x401001"], |output| {
                        (
                            script_section_snapshot(&output, ".metadata"),
                            script_section_snapshot(&output, ".tail"),
                            ["begin", "aligned", "end", "marker", "after"].map(|name| sym(&output, name)),
                        )
                    });
                assert_eq!(
                    observed,
                    expected,
                    "{kind} {address} {direction} {linker:?}",
                    linker = bald_bfd_executable()
                );
            }
        }
    }
}

#[test]
fn insert_trailing_commands_run_before_the_following_allocated_sections() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("insert-command-order.s", ".text\n.globl _start\n_start: ret\n.data\n.quad 1\n");
    for body in ["", ".metadata (INFO) : { BYTE(1) }"] {
        let script = t.write("insert-command-order.ld", format!(
                "SECTIONS {{ {body} observed = ABSOLUTE(.); \
            ASSERT(observed == ADDR(.text) + SIZEOF(.text) + {extra}, \"trailing commands ran too late\") }} INSERT AFTER .text;",
                extra = usize::from(!body.is_empty()),
            ));
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            script_output(Command::new(linker).arg("--section-start=.text=0x401001"), &script, &[&object]);
        }
    }
}

#[test]
fn script_only_storage_with_data_is_read_only_whatever_comes_first() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("script-only-flags.s", ".text\n.globl _start\n_start: ret\n");
    for args in [&[][..], &["-r"][..]] {
        for kind in ["", "(INFO)", "(COPY)", "(DSECT)", "(OVERLAY)", "(NOLOAD)"] {
            for prefix in
                ["", "*(.absent)", "first = .;", ". += 0;", "FILL(0x65);", "PROVIDE(unused = .);", "ASSERT(1, \"ok\");"]
            {
                let script = t.write("script-only-flags.ld", format!(
                        "SECTIONS {{ .text 0x400000 : {{ *(.text) }} .storage 0x8001 {kind} : {{ {prefix} BYTE(0xaa); last = .; }} /DISCARD/ : {{ *(.data .bss) }} }}"
                    ));
                let snapshots = linker_snapshots(ld, |linker| {
                    let output = t.path("script-only-flags.out");
                    run_script(Command::new(&linker).args(args), &script, &[&object], &output);
                    script_section_snapshot(&output, ".storage")
                });
                assert_data_snapshot(
                    snapshots,
                    format_args!("{args:?} {kind} {prefix} {linker:?}", linker = bald_bfd_executable()),
                    |o| unwritable(&mut o.3),
                );
            }
        }
    }
}

#[test]
fn common_allocation_keeps_nonallocated_types_and_replays_insert_offsets() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("common-info.s", ".text\n.globl _start\n_start: ret\n.comm datum,8,8\n");
    for mode in ["final", "partial", "insert"] {
        for kind in ["INFO", "COPY", "DSECT", "OVERLAY"] {
            for address in ["0", "0x8001"] {
                for data in ["", "BYTE(0xaa);"] {
                    let text = if mode == "insert" { "" } else { ".text 0x400000 : { *(.text) }" };
                    let insert = if mode == "insert" { "INSERT AFTER .text;" } else { "" };
                    let script = t.write("common-info.ld", format!(
                            "SECTIONS {{ {text} .metadata {address} ({kind}) : {{ begin = .; {data} *(COMMON) end = .; }} \
                        observed = ABSOLUTE(datum); after = ABSOLUTE(.); \
                        .tail (INFO) : {{ LONG(datum - begin); }} /DISCARD/ : {{ *(.data .bss) }} }} {insert}"
                        ));
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let mut command = Command::new(&linker);
                        if mode == "partial" {
                            command.args(["-r", "-d"]);
                        }
                        let output = script_output(&mut command, &script, &[&object]);
                        (
                            script_section_snapshot(&output, ".metadata"),
                            script_section_snapshot(&output, ".tail"),
                            ["begin", "end", "datum", "observed", "after"].map(|name| sym(&output, name)),
                        )
                    });
                    assert_eq!(
                        observed,
                        expected,
                        "{mode} {kind} {address} {data} {linker:?}",
                        linker = bald_bfd_executable()
                    );
                }
            }
        }
    }
}

#[test]
fn insert_nonallocated_fixed_offsets_keep_data_and_fill_sites() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "insert-static-metadata.s",
        ".text\n.globl _start\n_start: ret\n\
        .section .debug_info\n.byte 1,2\n.global marker\nmarker: .byte 3\n",
    );
    let script = t.write(
        "insert-static-metadata.ld",
        "SECTIONS { \
        .metadata (INFO) : { begin = .; BYTE(0xaa); *(.debug_info) FILL(0x65); . += 3; \
        LONG(end - begin); LONG(marker - begin); end = .; } after = ABSOLUTE(.); } INSERT AFTER .text;",
    );
    let [expected, observed] = script_snapshots(ld, &script, &object, &["--section-start=.text=0x401001"], |output| {
        (
            script_section_snapshot(&output, ".metadata"),
            ["begin", "end", "marker", "after"].map(|name| sym(&output, name)),
        )
    });
    assert_eq!(observed, expected);
}

type SectionSnapshot = (String, u64, u64, String, u64, Vec<String>);

/// Snapshot every section bearing a name, including each distinct contents block.
fn repeated_section_snapshots(path: &Path, name: &str) -> Vec<SectionSnapshot> {
    let table = readelf_ok(&["-SW"], path);
    let mut result: Vec<_> = table
        .lines()
        .filter_map(|line| {
            let close = line.find(']')?;
            let fields: Vec<_> = line[close + 1..].split_whitespace().collect();
            if fields.first().copied() != Some(name) {
                return None;
            }
            let index = line[..close].trim().trim_start_matches('[').trim();
            let flags = fields[6];
            let flags = if flags.chars().all(|c| c.is_ascii_alphabetic()) { flags } else { "" };
            let bytes = section_hex_words(path, index);
            Some((
                fields[1].into(),
                u64::from_str_radix(fields[2], 16).unwrap(),
                u64::from_str_radix(fields[4], 16).unwrap(),
                flags.into(),
                fields.last().unwrap().parse().unwrap(),
                bytes,
            ))
        })
        .collect();
    result.sort();
    result
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct NoteSection {
    kind: u32,
    address: u64,
    size: u64,
    flags: u64,
    alignment: u64,
    bytes: Vec<u8>,
}

/// Read each image once in the wildcard-sort matrices, keeping every section
/// with the requested name, including repeated output sections.
fn sorted_note_snapshot(path: &Path, host: &str, names: [&str; 5]) -> (Vec<NoteSection>, Vec<NoteSection>, [u64; 5]) {
    let image = Image::read(path);
    let sections = |name: &str| {
        let mut matches: Vec<_> = image
            .sections
            .iter()
            .filter(|section| section.name == name)
            .map(|section| NoteSection {
                kind: section.kind,
                address: section.addr,
                size: section.size,
                flags: section.flags,
                alignment: section.align,
                bytes: image.contents(section).to_vec(),
            })
            .collect();
        matches.sort();
        matches
    };
    let symbols = image.symbols();
    (sections(host), sections(".tail"), names.map(|name| symbols[name]))
}

/// Compare a symbol's actual section identity, allowing unrelated section indices to differ.
fn script_symbol_snapshot(path: &Path, name: &str) -> (u64, String, String, String) {
    let symbols = readelf_ok(&["-sW"], path);
    let fields: Vec<_> =
        symbols.lines().find(|line| line.split_whitespace().last() == Some(name)).unwrap().split_whitespace().collect();
    let section = if let Ok(index) = fields[6].parse::<usize>() {
        let sections = readelf_ok(&["-SW"], path);
        let names: Vec<_> = sections
            .lines()
            .filter_map(|line| {
                let close = line.find(']')?;
                let index = line[..close].trim().trim_start_matches('[').trim().parse::<usize>().ok()?;
                let name = line[close + 1..].split_whitespace().next()?;
                Some((index, name))
            })
            .collect();
        let section_name = names.iter().find(|&&(i, _)| i == index).unwrap().1;
        let description = ["begin1", "begin2"]
            .into_iter()
            .find(|name| {
                symbols.lines().any(|line| {
                    let fields: Vec<_> = line.split_whitespace().collect();
                    fields.last().copied() == Some(*name)
                        && fields.get(6).is_some_and(|field| field.parse::<usize>() == Ok(index))
                })
            })
            .unwrap_or("");
        format!("{section_name}:{description}")
    } else {
        fields[6].into()
    };
    (u64::from_str_radix(fields[1], 16).unwrap(), fields[4].into(), fields[5].into(), section)
}

#[test]
fn repeated_live_output_descriptions_preserve_boundaries_and_symbol_sections() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    // Reverse input order ensures identities come from the script, not encounter order.
    let object = t.object("repeated.s", ".text\n.global _start\n_start: ret\n.section .two,\"aw\"\n.global marker2\nmarker2: .byte 4,5\n.section .one,\"aw\"\n.global marker1\nmarker1: .byte 1,2,3\n");
    let common_object = t.object("repeated-common.s", ".comm arena,5,4\n");
    for partial in [false, true] {
        for (kind1, kind2, address1, address2, common1, common2) in [
            ("", "", "", "", "", ""),
            ("", "", "0x9001", "0xa003", "", ""),
            ("(INFO)", "(INFO)", "0x9001", "0xa003", "", ""),
            ("(NOLOAD)", "", "", "", "", ""),
            ("", "(NOLOAD)", "", "", "", ""),
            ("(INFO)", "", "", "", "", ""),
            ("", "(INFO)", "", "", "", ""),
            ("", "", "", "", "*(COMMON)", ""),
            ("", "", "", "", "", "*(COMMON)"),
            ("", "", "", "", "BYTE(0xaa);", "BYTE(0xbb);"),
        ] {
            let script = t.write("repeated.ld", format!(
                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .storage {address1} {kind1} : {{ begin1 = .; *(.one) {common1} end1 = .; }} middle = ABSOLUTE(.); .storage {address2} {kind2} : {{ begin2 = .; *(.two) {common2} end2 = .; }} finish = ABSOLUTE(.); distance = end2 - begin2; /DISCARD/ : {{ *(.data .bss) }} }}"
                ));
            let [expected, observed] = linker_snapshots(ld, |linker| {
                let output = t.path("repeated.out");
                let mut command = Command::new(&linker);
                command.args(partial.then_some("-r"));
                command.arg("-T").arg(&script).arg(&object);
                if common1 == "*(COMMON)" || common2 == "*(COMMON)" {
                    command.arg(&common_object);
                }
                command.arg("-o").arg(&output).checked_output();
                (
                    repeated_section_snapshots(&output, ".storage"),
                    ["begin1", "end1", "middle", "begin2", "end2", "finish", "distance", "marker1", "marker2"]
                        .map(|name| script_symbol_snapshot(&output, name)),
                )
            });
            assert_eq!(observed, expected, "{partial} {kind1} {kind2} {address1} {address2} {common1} {common2}");
        }
    }
}

#[test]
fn repeated_descriptions_keep_relocation_targets_and_noload_routes_distinct() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("repeated-relocs.s", ".text\n.global _start\n_start: ret\n.section .one,\"aw\"\n.global marker1\nmarker1: .quad marker2,alias2\n.section .two,\"aw\"\n.global marker2\nmarker2: .quad marker1\n");
    let script = t.write("repeated-relocs.ld", "SECTIONS { .text 0x8000 : { *(.text) } .storage : { begin1 = .; *(.one) end1 = .; } middle = ABSOLUTE(.); .storage : { begin2 = .; *(.two) alias2 = marker2; end2 = .; } finish = ABSOLUTE(.); named = ADDR(.storage); named_size = SIZEOF(.storage); named_load = LOADADDR(.storage); }");
    for (partial, override_address) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut expected = None;
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let mut command = Command::new(&linker);
            if override_address {
                command.arg("--section-start=.storage=0x9001");
            }
            command.args(partial.then_some("-r"));
            let output = script_output(&mut command, &script, &[&object]);
            let observed = (
                repeated_section_snapshots(&output, ".storage"),
                ["marker1", "marker2", "alias2", "named", "named_size", "named_load"]
                    .map(|name| script_symbol_snapshot(&output, name)),
            );
            if let Some(previous) = &expected {
                assert_eq!(&observed, previous);
            }
            expected = Some(observed);
            if partial {
                let final_output = t.path("repeated-relocs-final.out");
                Command::new(ld).arg(&output).arg("-o").arg(&final_output).checked_output();
                assert_eq!(sym(&final_output, "alias2"), sym(&final_output, "marker2"));
                let bytes = contents(&final_output, ".storage");
                assert_eq!(u64::from_le_bytes(bytes[..8].try_into().unwrap()), sym(&final_output, "marker2"));
                assert_eq!(u64::from_le_bytes(bytes[8..16].try_into().unwrap()), sym(&final_output, "alias2"));
                assert_eq!(u64::from_le_bytes(bytes[16..24].try_into().unwrap()), sym(&final_output, "marker1"));
            }
        }
    }
    let undefined = t.object("repeated-undefined.s", ".text\n.global _start\n_start: ret\n.section .one,\"aw\"\n.quad missing_one\n.section .two,\"aw\"\n.quad missing_two\n");
    for suppressed in ["one", "two"] {
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let script = t.write("repeated-undefined.ld", format!(
                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .storage {} : {{ *(.one) }} .storage {} : {{ *(.two) }} }}",
                    if suppressed == "one" { "(NOLOAD)" } else { "" },
                    if suppressed == "two" { "(NOLOAD)" } else { "" }
                ));
            let result = Command::new(linker)
                .arg("-T")
                .arg(script)
                .input_output(&undefined, t.path("undefined.out"))
                .output()
                .unwrap();
            assert!(!result.status.success());
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(!error.contains(&format!("missing_{suppressed}")), "{error}");
            assert!(error.contains(if suppressed == "one" { "missing_two" } else { "missing_one" }), "{error}");
        }
    }
}

#[test]
fn repeated_descriptions_preserve_load_addresses_and_declared_segments() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "repeated-regions.s",
        ".text\n.global _start\n_start: ret\n.section .two,\"aw\"\n.byte 4,5\n.section .one,\"aw\"\n.byte 1,2,3\n",
    );
    let script = t.write("repeated-regions.ld", "MEMORY { rom (rx) : ORIGIN = 0x8000, LENGTH = 0x1000 ram1 (rw) : ORIGIN = 0x9000, LENGTH = 0x1000 ram2 (rw) : ORIGIN = 0xa000, LENGTH = 0x1000 } PHDRS { code PT_LOAD FLAGS(5); first PT_LOAD FLAGS(4); second PT_LOAD FLAGS(6); } SECTIONS { .text : { *(.text) } >rom :code .storage : { begin1 = .; *(.one) end1 = .; } >ram1 AT>rom :first middle = ABSOLUTE(.); .storage : { begin2 = .; *(.two) end2 = .; } >ram2 AT>rom :second finish = ABSOLUTE(.); load1 = LOADADDR(.storage); }");
    let [expected, observed] = script_snapshots(ld, &script, &object, &[], |output| {
        let headers = readelf_ok(&["-lW"], &output);
        let segments: Vec<Vec<String>> = headers
            .lines()
            .filter(|line| line.trim_start().starts_with("LOAD "))
            .map(|line| line.split_whitespace().skip(2).map(str::to_owned).collect())
            .collect();
        (
            repeated_section_snapshots(&output, ".storage"),
            ["begin1", "end1", "middle", "begin2", "end2", "finish", "load1"]
                .map(|name| script_symbol_snapshot(&output, name)),
            segments,
        )
    });
    assert_eq!(observed, expected);
}

#[test]
fn parallel_binning_preserves_repeated_output_description_identity() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let mut source = String::from(".text\n.global _start\n_start: ret\n");
    for family in ["two", "one"] {
        for index in 0..4096 {
            source.push_str(&format!(".section .{family}.{index},\"aw\"\n.byte {}\n", index % 256));
        }
    }
    let object = t.object("parallel-repeated.s", &source);
    for insert in [false, true] {
        let script = t.write("parallel-repeated.ld", format!(
                "SECTIONS {{ {} .storage : {{ begin1 = .; *(.one.*) end1 = .; }} middle = ABSOLUTE(.); .storage : {{ begin2 = .; *(.two.*) end2 = .; }} finish = ABSOLUTE(.); }} {}",
                if insert { "" } else { ".text 0x8000 : { *(.text) }" },
                if insert { "INSERT AFTER .text;" } else { "" }
            ));
        let [expected, observed] = script_snapshots(ld, &script, &object, &["-z", "noseparate-code"], |output| {
            (
                repeated_section_snapshots(&output, ".storage")
                    .into_iter()
                    .map(|(ty, _, size, flags, align, bytes)| (ty, size, flags, align, bytes))
                    .collect::<Vec<_>>(),
                [
                    sym(&output, "end1") - sym(&output, "begin1"),
                    sym(&output, "end2") - sym(&output, "begin2"),
                    sym(&output, "begin2") - sym(&output, "begin1"),
                    sym(&output, "middle") - sym(&output, "begin1"),
                    sym(&output, "finish") - sym(&output, "begin1"),
                ],
            )
        });
        assert_eq!(observed, expected);
    }
}

#[test]
fn repeated_array_descriptions_keep_their_runtime_section_type() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "repeated-array.s",
        ".text\n.global _start\n_start: ret\n.section .one,\"aw\"\n.quad 1\n.section .two,\"aw\"\n.quad 2\n",
    );
    for name in [".init_array", ".fini_array", ".preinit_array"] {
        for partial in [false, true] {
            let script = t.write(
                "repeated-array.ld",
                format!("SECTIONS {{ .text 0x8000 : {{ *(.text) }} {name} : {{ *(.one) }} {name} : {{ *(.two) }} }}"),
            );
            let [expected, observed] =
                x86_snapshots(ld, &script, &object, false, partial, |output| repeated_section_snapshots(&output, name));
            assert_eq!(observed, expected);
        }
    }
}

#[test]
fn adjacent_nonallocated_sections_resume_the_counter_unless_a_command_commits_it() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object =
        t.object("nonallocated-cursors.s", ".text\n.global _start\n_start: ret\n.section .debug_info\n.byte 1,2,3\n");
    for insert in [false, true] {
        for partial in [false, true].into_iter().filter(|partial| !insert || !partial) {
            for address in ["", "0x9001"] {
                for separator in [
                    "",
                    "after = ABSOLUTE(.);",
                    "constant = 5;",
                    "ASSERT(1, \"okay\")",
                    ". = .;",
                    "PROVIDE(unused = .);",
                    "/DISCARD/ : { *(.none) }",
                    ".empty : { *(.none) }",
                ] {
                    let script = t.write("nonallocated-cursors.ld", format!(
                            "SECTIONS {{ {} .metadata {address} (INFO) : {{ begin = .; *(.debug_info) end = .; }} {separator} .tail (INFO) : {{ tail_start = .; BYTE(0xcc); }} finish = ABSOLUTE(.); /DISCARD/ : {{ *(.data .bss) }} }} {}",
                            if insert { "" } else { ".text 0x401001 : { *(.text) }" },
                            if insert { "INSERT AFTER .text;" } else { "" }
                        ));
                    let snapshots = linker_snapshots(ld, |linker| {
                        let mut command = script_command(linker, false, partial);
                        command.args(insert.then_some("--section-start=.text=0x401001"));
                        let output = script_output(&mut command, &script, &[&object]);
                        (
                            ["begin", "end", "tail_start", "finish"].map(|name| sym(&output, name)),
                            script_section_snapshot(&output, ".metadata"),
                            script_section_snapshot(&output, ".tail"),
                        )
                    });
                    assert_data_snapshot(snapshots, format_args!("{insert} {partial} {address} {separator}"), |o| {
                        unwritable(&mut o.1.3);
                        unwritable(&mut o.2.3);
                    });
                }
            }
        }
    }
}

#[test]
fn empty_descriptions_evaluate_symbols_at_their_declared_address() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("empty-cursors.s", ".text\n.global _start\n_start: ret\n.section .zero,\"aw\"\n.balign 16\n");
    for partial in [false, true] {
        for address in ["", "0x9001", "ALIGN(32)"] {
            for alignment in ["", "ALIGN(8)"] {
                for inputs in ["", "*(.zero)"] {
                    let script = t.write("empty-cursors.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .empty {address} : {alignment} {{ {inputs} a = ABSOLUTE(.); b = ABSOLUTE(ADDR(.empty)); }} after = ABSOLUTE(.); .tail : {{ tail_start = ABSOLUTE(.); BYTE(0xcc); }} /DISCARD/ : {{ *(.data .bss .zero) }} }}"
                        ));
                    let [expected, observed] = x86_snapshots(ld, &script, &object, false, partial, |output| {
                        ["a", "b", "after", "tail_start"].map(|name| sym(&output, name))
                    });
                    assert_eq!(observed, expected, "{partial} {address} {alignment} {inputs}");
                }
            }
        }
    }
}

#[test]
fn partial_empty_descriptions_retain_relative_symbol_sections() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("empty-partial.s", ".text\n.global _start\n_start: ret\n");
    for body in ["a = .; b = 5;", "FILL(0x78); a = .; b = 5;"] {
        let script = t.write("empty-partial.ld", format!(
                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .empty 0x9001 : ALIGN(8) {{ {body} }} after = ABSOLUTE(.); /DISCARD/ : {{ *(.data .bss) }} }}"
            ));
        let [expected, observed] = script_snapshots(ld, &script, &object, &["-r"], |output| {
            (
                script_section_snapshot(&output, ".empty"),
                ["a", "b", "after"].map(|name| script_symbol_snapshot(&output, name)),
            )
        });
        assert_eq!(observed, expected);
    }
}

#[test]
fn noload_dynamic_sources_do_not_initialize_discarded_words() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let provider = t.object("noload-provider.s", ".text\n.global external_function\n.type external_function,@function\nexternal_function: ret\n.data\n.global external_data,external_got\n.type external_data,@object\n.size external_data,8\nexternal_data: .quad 1\n.type external_got,@object\n.size external_got,8\nexternal_got: .quad 2\n");
    let library = t.path("noload-provider.so");
    Command::new(ld).arg("-shared").arg(&provider).arg("-o").arg(&library).checked_output();
    for scripted in [false, true] {
        for keep_absolute in [false, true] {
            for args in [
                &["-shared"][..],
                &["-shared", "-Bsymbolic"][..],
                &["-pie"][..],
                &["-pie", "-z", "pack-relative-relocs"][..],
            ] {
                let object = t.object("noload-dynamic.s", &format!(".text\n.global _start,live\n_start:\nlive: ret\n.section .payload,\"awx\"\n.quad external_data,live\ncall external_function@PLT\nmov external_got@GOTPCREL(%rip),%rax\n.section .bss,\"aw\",@nobits\nbss_word: .zero 8\n.reloc bss_word,R_X86_64_64,external_data\nbss_relative: .zero 8\n.reloc bss_relative,R_X86_64_64,live\n.section .kept,\"aw\"\n{}\n", if keep_absolute { ".quad external_data,live" } else { "" }));

                let script = t.write("noload-dynamic.ld", "SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } .storage : { *(.kept) } .storage (NOLOAD) : { *(.payload) } }");
                let [(expected, _), (observed, relocations)] = linker_snapshots(ld, |linker| {
                    let output = t.path("noload-dynamic.out");
                    let mut command = Command::new(linker);
                    command.args(args);
                    if scripted {
                        command.arg("-T").arg(&script);
                    }
                    command.arg(&object).arg(&library).arg("-o").arg(&output).checked_output();
                    let relocations = readelf_ok(&["-rW"], &output);
                    let mut active: Vec<_> = relocations
                        .lines()
                        .filter_map(|line| {
                            let fields: Vec<_> = line.split_whitespace().collect();
                            let kind = *fields.get(2)?;
                            (kind.starts_with("R_") && !kind.ends_with("_NONE")).then(|| {
                                (kind.to_owned(), if fields.len() >= 6 { fields[4].to_owned() } else { String::new() })
                            })
                        })
                        .collect();
                    active.sort();
                    let dynamic_symbols = readelf_ok(&["--dyn-syms", "-W"], &output);
                    let mut imports: Vec<_> = dynamic_symbols
                        .lines()
                        .filter_map(|line| {
                            let fields: Vec<_> = line.split_whitespace().collect();
                            (fields.get(6) == Some(&"UND") && fields.len() == 8).then(|| fields[7].to_owned())
                        })
                        .collect();
                    imports.sort();
                    ((active, imports), relocations)
                });
                assert_eq!(observed, expected, "{scripted} {keep_absolute} {args:?}\n{relocations}");
            }
        }
    }
}

#[test]
fn insert_addresses_are_validated_after_input_allocation_is_known() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t
        .object("insert-natural-metadata.s", ".text\n.global _start\n_start: ret\n.section .debug_info\n.byte 1,2,3\n");
    for address in ["0x9001", "0xa003"] {
        let script = t.write("insert-natural-metadata.ld", format!(
                "SECTIONS {{ .metadata {address} : {{ begin = .; *(.debug_info) end = .; }} after = ABSOLUTE(.); }} INSERT AFTER .text;"
            ));
        let [expected, observed] = script_snapshots(ld, &script, &object, &[], |output| {
            (script_section_snapshot(&output, ".metadata"), ["begin", "end", "after"].map(|name| sym(&output, name)))
        });
        assert_eq!(observed, expected);
    }
    let script =
        t.write("insert-allocated-address.ld", "SECTIONS { .payload 0x9001 : { *(.text) } } INSERT AFTER .data;");
    let [expected, observed] =
        linker_cases(ld, ["insert-allocated-gnu.out", "insert-allocated.out"]).map(|(name, linker)| {
            let output = t.path(name);
            run_script(&mut Command::new(linker), &script, &[&object], &output);
            (script_section_snapshot(&output, ".payload"), sym(&output, "_start"))
        });
    assert_eq!(observed, expected, "explicit allocated INSERT address");
}

#[test]
fn file_selected_common_preserves_ownership_and_each_script_position() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let a = t.object("common-owner-a.s", ".text\n.global _start\n_start: ret\n.comm aa,3,1\n.comm merged,4,4\n");
    let b = t.object("common-owner-b.s", ".comm bb,5,8\n.comm merged,16,16\n");
    for body in [
        ".a : { *common-owner-a.o(COMMON) } .b : { *common-owner-b.o(COMMON) }",
        ".a : { EXCLUDE_FILE(*common-owner-b.o) *(COMMON) } .b : { *(COMMON) }",
        ".a : { first = .; *common-owner-a.o(COMMON) middle = .; *common-owner-b.o(COMMON) last = .; }",
        ".a : { BYTE(1); *common-owner-a.o(COMMON) BYTE(2); *common-owner-b.o(COMMON) BYTE(3); }",
        ".a : { *common-owner-a.o(COMMON) } .a : { *common-owner-b.o(COMMON) }",
        "/DISCARD/ : { *common-owner-a.o(COMMON) } .b : { *(COMMON) }",
        ".a : { INPUT_SECTION_FLAGS(SHF_WRITE) *common-owner-a.o(COMMON) } .b : { *(COMMON) }",
        ".a : { *common-owner-a.o(COMMON) }",
        ".a : { first = .; *common-owner-a.o(COMMON) last = .; BYTE(2); }",
        ".a : SUBALIGN(1) { BYTE(1); *common-owner-a.o(COMMON) BYTE(2); *common-owner-b.o(COMMON) BYTE(3); }",
        ".a : SUBALIGN(8) { BYTE(1); *common-owner-a.o(COMMON) BYTE(2); *common-owner-b.o(COMMON) BYTE(3); }",
        ".a : SUBALIGN(32) { BYTE(1); *common-owner-a.o(COMMON) BYTE(2); *common-owner-b.o(COMMON) BYTE(3); }",
        ".a (NOLOAD) : { BYTE(1); *common-owner-a.o(COMMON) } .b : { *common-owner-b.o(COMMON) }",
        ".a (INFO) : { *common-owner-a.o(COMMON) } .b : { *common-owner-b.o(COMMON) }",
        ".a : ONLY_IF_RW { *common-owner-a.o(COMMON) } .b : ONLY_IF_RW { *common-owner-b.o(COMMON) } .fallback : { *(COMMON) }",
        ".a : ONLY_IF_RW { *common-owner-a.o(COMMON) } .b : ONLY_IF_RO { *common-owner-b.o(COMMON) } .fallback : { *(COMMON) }",
        ".a : ONLY_IF_RW { INPUT_SECTION_FLAGS(SHF_WRITE) *common-owner-a.o(COMMON) } .b : ONLY_IF_RW { *common-owner-b.o(COMMON) } .fallback : { *(COMMON) }",
        ".a 0x8003 : { *common-owner-a.o(COMMON) }",
    ] {
        for args in [&[][..], &["-r", "-d"][..], &["--sort-common=ascending"][..], &["--sort-common=descending"][..]] {
            for inputs in [[&a, &b], [&b, &a]] {
                let script = t.write(
                    "selected-common.ld",
                    format!("SECTIONS {{ /DISCARD/ : {{ *(.data .bss) }} .text 0x8000 : {{ *(.text) }} {body} }}"),
                );
                let [expected, observed] = linker_snapshots(ld, |linker| {
                    let output = script_output(Command::new(linker).args(args), &script, &inputs);
                    let mut sections: Vec<_> = section_table(&output)
                        .into_iter()
                        .filter(|s| [".a", ".b", ".bss", ".fallback"].contains(&s.0.as_str()))
                        .collect();
                    sections.sort();
                    (
                        sections,
                        ["aa", "bb", "merged", "first", "middle", "last"].map(|name| symbol_value(&output, name)),
                    )
                });
                assert_eq!(observed, expected, "{body} {args:?} {inputs:?}");
            }
        }
    }
}

#[test]
fn equal_size_common_owners_keep_the_first_input_declaration() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for (a_size, a_align, b_size, b_align) in [(8, 4, 8, 16), (4, 16, 8, 1), (8, 4, 8, 4), (0, 1, 0, 16)] {
        let a = t.object(
            "tie-common-a.s",
            &format!(".text\n.global _start\n_start: ret\n.comm merged,{a_size},{a_align}\n"),
        );
        let b = t.object("tie-common-b.s", &format!(".comm merged,{b_size},{b_align}\n"));
        for body in [
            ".a : { *tie-common-a.o(COMMON) } .b : { *tie-common-b.o(COMMON) }",
            "/DISCARD/ : { *tie-common-a.o(COMMON) } .b : { *(COMMON) }",
        ] {
            for inputs in [[&a, &b], [&b, &a]] {
                let script = t.write(
                    "tie-common.ld",
                    format!("SECTIONS {{ /DISCARD/ : {{ *(.data .bss) }} .text 0x8000 : {{ *(.text) }} {body} }}"),
                );
                let [expected, observed] = linker_snapshots(ld, |linker| {
                    let output = script_output(&mut Command::new(linker), &script, &inputs);
                    let mut sections: Vec<_> =
                        section_table(&output).into_iter().filter(|s| [".a", ".b"].contains(&s.0.as_str())).collect();
                    sections.sort();
                    (sections, symbol_value(&output, "merged"))
                });
                assert_eq!(observed, expected, "{body} {:?} {inputs:?}", (a_size, a_align, b_size, b_align));
            }
        }
    }
}

#[test]
fn file_selected_common_survives_gc_and_relocation_rewriting() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let a = t.object("live-common-a.s", ".text\n.global _start\n_start:\nmovb $2,aa(%rip)\nmovb $3,bb(%rip)\nmovb $35,merged(%rip)\nmovzbl payload(%rip),%edi\nmovzbl aa(%rip),%eax\nadd %eax,%edi\nmovzbl bb(%rip),%eax\nadd %eax,%edi\nmovzbl merged(%rip),%eax\nadd %eax,%edi\nmov $60,%eax\nsyscall\n.comm aa,3,1\n.comm merged,4,4\n.section .payload,\"aw\"\npayload: .byte 2\n");
    let b = t.object("live-common-b.s", ".comm bb,5,8\n.comm merged,16,16\n");
    let script = t.write("live-common.ld", "SECTIONS { .text 0x400000 : { *(.text) } .a : { *live-common-a.o(.payload COMMON) } .b : { *live-common-b.o(COMMON) } }");
    for args in [&[][..], &["--gc-sections"][..], &["-r", "-d"][..]] {
        let mut expected = None;
        for linker in [PathBuf::from(ld), bald_bfd_executable()] {
            let output = script_output(Command::new(linker).args(["-e", "_start"]).args(args), &script, &[&a, &b]);
            let observed = ["aa", "bb", "merged"].map(|name| sym(&output, name));
            if let Some(previous) = expected {
                assert_eq!(observed, previous, "{args:?}");
            }
            expected = Some(observed);
            if args.contains(&"-r") {
                let final_output = t.path("live-common-final.out");
                Command::new(ld).arg(&output).arg("-o").arg(&final_output).checked_output();
                std::fs::rename(final_output, &output).unwrap();
            }
            assert_eq!(Command::new(&output).status().unwrap().code(), Some(42));
        }
    }
}

#[test]
fn outer_exclude_file_prefix_applies_to_the_following_input_spec() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let a = t.object(
        "excluded-a.s",
        ".text\n.global _start\n_start: ret\n.section .payload,\"aw\"\n.global payload_a\npayload_a: .byte 1\n",
    );
    let b = t.object("excluded-b.s", ".section .payload,\"aw\"\n.global payload_b\npayload_b: .byte 2\n");
    for input in [
        "EXCLUDE_FILE(*excluded-b.o) *(.payload)",
        "KEEP(EXCLUDE_FILE(*excluded-b.o) *(.payload))",
        "*(EXCLUDE_FILE(*excluded-b.o) .payload)",
    ] {
        for args in [&[][..], &["-r"][..]] {
            let script = t.write("excluded.ld", format!(
                    "SECTIONS {{ /DISCARD/ : {{ *(.data .bss) }} .text 0x8000 : {{ *(.text) }} .a : {{ {input} }} .b : {{ *(.payload) }} }}"
                ));
            let [expected, observed] = linker_snapshots(ld, |linker| {
                let output = script_output(Command::new(linker).args(args), &script, &[&a, &b]);
                (
                    contents(&output, ".a"),
                    contents(&output, ".b"),
                    ["payload_a", "payload_b"].map(|name| sym(&output, name)),
                )
            });
            assert_eq!(observed, expected, "{input} {args:?}");
        }
    }
}

#[test]
fn partial_subalign_retains_natural_section_header_alignment() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for source in [
        ".section .payload,\"aw\"\n.balign 16\n.global datum\ndatum: .quad 1,2\n",
        ".section .payload,\"aw\",@nobits\n.balign 16\n.global datum\ndatum: .zero 16\n",
        ".comm datum,16,16\n",
    ] {
        let object = t.object("subalign-kind.s", &format!(".text\n.global _start\n_start: ret\n{source}"));
        for alignment in [8, 32, 64] {
            for args in [&[][..], &["-r", "-d"][..], &["-r"][..]] {
                let script = t.write("subalign-kind.ld", format!(
                        "SECTIONS {{ /DISCARD/ : {{ *(.data .bss) }} .text 0x8000 : {{ *(.text) }} .a : SUBALIGN({alignment}) {{ BYTE(1); *(.payload COMMON) BYTE(2); }} }}"
                    ));
                let [expected, observed] = script_snapshots(ld, &script, &object, args, |output| {
                    let headers = readelf_ok(&["-SW"], &output);
                    let header: Vec<_> = headers
                        .lines()
                        .filter_map(|line| {
                            line.split_once(']').map(|(_, rest)| rest.split_whitespace().collect::<Vec<_>>())
                        })
                        .find(|fields| fields.first() == Some(&".a"))
                        .unwrap();
                    (
                        section_table(&output).into_iter().find(|s| s.0 == ".a").unwrap(),
                        header[9].to_owned(),
                        sym(&output, "datum"),
                        contents(&output, ".a"),
                    )
                });
                assert_eq!(observed, expected, "{source} {alignment} {args:?}");
            }
        }
    }
}

#[test]
fn parallel_binning_keeps_file_selected_common_and_fallback_groups_distinct() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let mut source = ".text\n.global _start\n_start: ret\n.comm aa,3,1\n.comm merged,4,4\n".to_owned();
    for index in 0..8193 {
        source.push_str(&format!(".section .padding{index:05},\"aw\"\n.byte 1\n"));
    }
    let a = t.object("parallel-common-a.s", &source);
    let b = t.object("parallel-common-b.s", ".comm bb,5,8\n.comm merged,16,16\n");
    for body in [
        ".a : { *parallel-common-a.o(COMMON) } .a : { *parallel-common-b.o(COMMON) }",
        ".a : { first = .; *parallel-common-a.o(COMMON) last = .; BYTE(2); }",
    ] {
        for args in [&[][..], &["-r", "-d"][..]] {
            let script = t.write("parallel-common.ld", format!(
                    "SECTIONS {{ /DISCARD/ : {{ *(.data .bss) }} .text 0x8000 : {{ *(.text) }} {body} .padding : {{ *(.padding*) }} }}"
                ));
            let [expected, observed] = linker_snapshots(ld, |linker| {
                let output = script_output(Command::new(linker).args(args), &script, &[&a, &b]);
                let mut sections: Vec<_> =
                    section_table(&output).into_iter().filter(|s| [".a", ".padding"].contains(&s.0.as_str())).collect();
                sections.sort();
                (sections, ["aa", "bb", "merged", "first", "last"].map(|name| symbol_value(&output, name)))
            });
            assert_eq!(observed, expected, "{body} {args:?}");
        }
    }
}

#[test]
fn common_file_selectors_match_archive_member_owners() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let a = t.object("archive-common-a.s", ".comm aa,3,1\n.comm merged,4,4\n");
    let b = t.object("archive-common-b.s", ".comm bb,5,8\n.comm merged,16,16\n");
    let start = t.object("archive-common-start.s", ".text\n.global _start\n_start: ret\n.data\n.quad aa,bb,merged\n");
    let archive = t.path("lib-common.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&a).arg(&b).checked_output();
    for body in [
        ".a : { *archive-common-a.o(COMMON) } .b : { *archive-common-b.o(COMMON) }",
        ".a : { EXCLUDE_FILE(*archive-common-a.o) *(COMMON) } .b : { *(COMMON) }",
    ] {
        let script = t.write(
            "archive-common.ld",
            format!("SECTIONS {{ .text 0x8000 : {{ *(.text) }} .data : {{ *(.data) }} {body} }}"),
        );
        for whole in [false, true] {
            let [expected, observed] = linker_snapshots(ld, |linker| {
                let output = t.path("archive-common.out");
                let mut command = Command::new(linker);
                command.arg("-T").arg(&script).arg(&start);
                command.args(whole.then_some("--whole-archive"));
                command.arg(&archive);
                command.args(whole.then_some("--no-whole-archive"));
                command.arg("-o").arg(&output).checked_output();
                (
                    section_table(&output)
                        .into_iter()
                        .filter(|s| [".a", ".b"].contains(&s.0.as_str()))
                        .collect::<Vec<_>>(),
                    ["aa", "bb", "merged"].map(|name| sym(&output, name)),
                    contents(&output, ".data"),
                )
            });
            assert_eq!(observed, expected, "{body} {whole}");
        }
    }
}

#[test]
fn bare_file_specs_route_their_common_symbols() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let start = t.object("bare-common-start.s", ".text\n.global _start\n_start: ret\n");
    let a = t.object("bare-common-a.s", ".comm aa,3,1\n.comm merged,4,4\n");
    let b = t.object("bare-common-b.s", ".comm bb,5,8\n.comm merged,16,16\n");
    for body in [
        ".a : { *bare-common-a.o } .b : { *bare-common-b.o }",
        ".a : { *bare-common-a.o(*) } .b : { *bare-common-b.o(*) }",
    ] {
        for args in [&[][..], &["-r", "-d"][..]] {
            for owners in [[&a, &b], [&b, &a]] {
                let script = t.write("bare-common.ld", format!(
                        "SECTIONS {{ /DISCARD/ : {{ *bare-common-a.o(.text .data .bss) *bare-common-b.o(.text .data .bss) }} .text 0x8000 : {{ *(.text) }} {body} }}"
                    ));
                let [expected, observed] = linker_snapshots(ld, |linker| {
                    let output =
                        script_output(Command::new(linker).args(args), &script, &[&start, owners[0], owners[1]]);
                    let mut sections: Vec<_> =
                        section_table(&output).into_iter().filter(|s| [".a", ".b"].contains(&s.0.as_str())).collect();
                    sections.sort();
                    (sections, ["aa", "bb", "merged"].map(|name| sym(&output, name)))
                });
                assert_eq!(observed, expected, "{body} {args:?} {owners:?}");
            }
        }
    }
}

fn rejected_symbol_view(image: &Path, name: &str, dynamic: bool) -> Option<(u64, String, String, String)> {
    let table = readelf_ok(if dynamic { &["--dyn-syms", "-W"] } else { &["-sW"] }, image);
    let fields: Vec<_> =
        table.lines().find(|line| line.split_whitespace().last() == Some(name))?.split_whitespace().collect();
    Some((
        u64::from_str_radix(fields[1], 16).unwrap(),
        fields[4].into(),
        fields[5].into(),
        match fields[6] {
            "UND" | "ABS" => fields[6].into(),
            _ => "section".into(),
        },
    ))
}

#[test]
fn rejected_constraints_evaluate_body_assignments_and_temporary_counters() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("rejected-symbols.s", ".text\n.global _start\n_start: ret\n.data\n.global existing\nexisting: .byte 2\n.quad supplied\n.weak weak_symbol\n.quad weak_symbol\n.section .rodata,\"a\"\n.byte 1\n");
    for (constraint, input) in [("ONLY_IF_RO", ".data"), ("ONLY_IF_RW", ".rodata")] {
        for body in [
            "a = .; b = 7; c = ABSOLUTE(.); HIDDEN(h = 9); PROVIDE(unused = missing); PROVIDE(supplied = 17); weak_symbol = 18;",
            "supplied = 17; weak_symbol = 18; existing = ABSOLUTE(23); a = existing;",
            "supplied = 17; weak_symbol = 18; existing = 7; a = existing; c = ABSOLUTE(existing);",
            "supplied = 17; weak_symbol = 18; existing = existing; a = existing;",
            "supplied = 17; weak_symbol = 18; existing = ADDR(.text); a = existing;",
            "HIDDEN(supplied = 17); weak_symbol = 18; HIDDEN(h = ABSOLUTE(9));",
            "supplied = 17; weak_symbol = 18; BYTE(1); QUAD(0); a = .; c = ABSOLUTE(.);",
            "PROVIDE(supplied = ABSOLUTE(17)); PROVIDE(weak_symbol = 18);",
        ] {
            for args in [&[][..], &["-r"][..], &["--emit-relocs"][..]] {
                let script = t.write("rejected-symbols.ld", format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .rejected 0x9000 : {constraint} {{ *({input}) {body} }} after = ABSOLUTE(.); .rodata : {{ *(.rodata) }} .data : {{ *(.data) }} }}"
                    ));
                let mut previous = None;
                for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                    let out = script_output(Command::new(linker).args(args), &script, &[&object]);
                    let symbols = ["a", "b", "c", "h", "unused", "supplied", "weak_symbol", "existing", "after"]
                        .map(|n| rejected_symbol_view(&out, n, false));
                    assert!(!section_table(&out).iter().any(|s| s.0 == ".rejected"));
                    let bytes = (!args.contains(&"-r")).then(|| contents(&out, ".data"));
                    if let Some(expected) = &previous {
                        assert_eq!(&(symbols.clone(), bytes.clone()), expected, "{constraint} {body} {args:?}");
                    }
                    previous = Some((symbols, bytes));
                }
            }
        }
    }
}

#[test]
fn rejected_constraints_reject_dot_assignments_and_evaluate_data_expressions() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("rejected-errors.s", OBJECT);
    for (constraint, input) in [("ONLY_IF_RO", ".data"), ("ONLY_IF_RW", ".rodata")] {
        for body in [". = .;", ". += 0;", ". += 5;", ". = ABSOLUTE(.);", "BYTE(missing);"] {
            for args in [&[][..], &["-r"][..], &["-shared"][..]] {
                let script = t.write("rejected-errors.ld", format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .rejected : {constraint} {{ *({input}) {body} }} .rodata : {{ *(.rodata) }} .data : {{ *(.data) }} }}"
                    ));
                for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                    let output = Command::new(linker)
                        .args(args)
                        .arg("-T")
                        .arg(&script)
                        .input_output(&object, t.path("rejected-errors.out"))
                        .output()
                        .unwrap();
                    assert!(!output.status.success(), "{constraint} {body} {args:?}");
                    let diagnostic = String::from_utf8_lossy(&output.stderr);
                    assert!(
                        diagnostic.contains(if body.contains("missing") {
                            "undefined symbol"
                        } else {
                            "invalid assignment to location counter"
                        }),
                        "{diagnostic}"
                    );
                }
            }
        }
    }
}

#[test]
fn rejected_constraints_keep_existing_dynamic_exports_and_bindings() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("rejected-dynamic.s", ".text\n.global _start\n_start: ret\n.data\n.global existing\nexisting: .byte 2\n.quad supplied\n.weak weak_symbol\n.quad weak_symbol\n");
    for body in [
        "a = 7; supplied = 17; weak_symbol = 18; existing = 23;",
        "a = ABSOLUTE(7); supplied = ABSOLUTE(17); weak_symbol = ABSOLUTE(18); existing = ABSOLUTE(23);",
        "a = ADDR(.text); supplied = ADDR(.text); weak_symbol = ADDR(.text); existing = ADDR(.text);",
        "HIDDEN(a = ABSOLUTE(7)); HIDDEN(supplied = 17); weak_symbol = 18; existing = 23;",
        "a = 7; supplied = 1 ? 17 : ABSOLUTE(4); weak_symbol = 18; existing = 23;",
        "a = 7; supplied = 0 ? 17 : ABSOLUTE(4); weak_symbol = ABSOLUTE(18); existing = 23;",
    ] {
        for opts in [&["-shared"][..], &["-shared", "-Bsymbolic"][..]] {
            let script = t.write("rejected-dynamic.ld", format!(
                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .rejected : ONLY_IF_RO {{ *(.data) {body} }} .data : {{ *(.data) }} }}"
                ));
            let [expected, observed] = script_snapshots(ld, &script, &object, opts, |out| {
                let observed = ["a", "supplied", "weak_symbol", "existing"]
                    .map(|n| (rejected_symbol_view(&out, n, true), rejected_symbol_view(&out, n, false)));
                let mut relocations: Vec<_> = readelf_ok(&["-rW"], &out)
                    .lines()
                    .filter_map(|line| {
                        let fields: Vec<_> = line.split_whitespace().collect();
                        if fields.get(2) == Some(&"R_X86_64_64") {
                            Some((fields[2].to_owned(), fields[4].to_owned()))
                        } else if fields.get(2) == Some(&"R_X86_64_RELATIVE") {
                            Some((fields[2].to_owned(), fields.last().unwrap().to_string()))
                        } else {
                            None
                        }
                    })
                    .collect();
                relocations.sort();
                (observed, relocations)
            });
            assert_eq!(observed, expected, "{body} {opts:?}");
        }
    }
}

#[test]
fn rejected_temporary_counters_resume_before_outputs_and_outer_dot_assignments() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("rejected-counters.s", OBJECT);
    for data in ["BYTE(1);", "SHORT(2);", "QUAD(3);"] {
        for between in ["", "after = ABSOLUTE(.);", ". += 5;", "after = ABSOLUTE(.); . += 5;"] {
            for opts in [&[][..], &["-r"][..]] {
                let script = t.write("rejected-counters.ld", format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .rejected 0x9000 : ONLY_IF_RO {{ *(.data) {data} a = .; }} {between} .data : {{ start = ABSOLUTE(.); *(.data) }} .rodata : {{ *(.rodata) }} }}"
                    ));
                let [expected, observed] = script_snapshots(ld, &script, &object, opts, |out| {
                    ["a", "after", "start"].map(|n| rejected_symbol_view(&out, n, false))
                });
                assert_eq!(observed, expected, "{data} {between} {opts:?}");
            }
        }
    }
}

#[test]
fn rejected_self_aliases_converge_when_gc_collects_the_original_definition() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object =
        t.object("rejected-self.s", ".text\n.global _start\n_start: ret\n.data\n.global existing\nexisting: .byte 2\n");
    for expression in ["existing", "existing + 4"] {
        for opts in [&[][..], &["--gc-sections"][..]] {
            let script = t.write("rejected-self.ld", format!(
                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .rejected : ONLY_IF_RO {{ *(.data) existing = {expression}; a = existing; }} .data : {{ *(.data) }} }}"
                ));
            let [expected, observed] = linker_snapshots(ld, |linker| {
                let out = script_output(Command::new(linker).args(opts).args(["-e", "_start"]), &script, &[&object]);
                ["a", "existing"].map(|n| rejected_symbol_view(&out, n, false))
            });
            assert_eq!(observed, expected, "{expression} {opts:?}");
        }
    }
}

fn synthetic_header(path: &Path, name: &str) -> (String, u64, String, u64) {
    let headers = readelf_ok(&["-SW"], path);
    let line = headers
        .lines()
        .find(|line| line.split_whitespace().any(|word| word == name))
        .unwrap_or_else(|| panic!("missing {name}: {headers}"));
    let fields: Vec<_> = line[line.find(']').unwrap() + 1..].split_whitespace().collect();
    let flags = fields[6];
    (
        fields[1].into(),
        u64::from_str_radix(fields[4], 16).unwrap(),
        if flags.chars().all(|c| c.is_ascii_alphabetic()) { flags.into() } else { String::new() },
        fields.last().unwrap().parse().unwrap(),
    )
}

#[test]
fn file_selected_linker_storage_belongs_to_the_first_regular_input() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let a = t.obj(
        "linker-owner-a.s",
        ".text\n.global _start\n_start: mov foo@GOTPCREL(%rip), %rax\nret\n",
        &["-Wa,-mrelax-relocations=no"],
    );
    let b = t.object("linker-owner-b.s", ".data\n.global foo\nfoo: .quad 42\n");
    for reversed in [false, true] {
        for symbolic in [false, true] {
            for selector in [
                "*linker-owner-a.o(.got)",
                "*linker-owner-b.o(.got)",
                "*(.got)",
                "*(EXCLUDE_FILE(*linker-owner-a.o) .got)",
                "*(EXCLUDE_FILE(*linker-owner-b.o) .got)",
                "KEEP(*linker-owner-a.o(.got))",
                "EXCLUDE_FILE(*linker-owner-a.o) *(.got)",
                "*linker-owner-?.o(.got)",
            ] {
                let script = t.write("synthetic-owner.ld", format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {{ begin = .; {selector} end = .; LONG(0x12345678) tail = .; }} .data : {{ *(.data) }} }}"
                    ));
                let snapshots = linker_snapshots(ld, |linker| {
                    let mut command = Command::new(linker);
                    command.arg("-shared");
                    command.args(symbolic.then_some("-Bsymbolic"));
                    let inputs = if reversed { [&b, &a] } else { [&a, &b] };
                    let output = script_output(&mut command, &script, &inputs);
                    let observed = (
                        sym(&output, "end") - sym(&output, "begin"),
                        sym(&output, "tail") - sym(&output, "end"),
                        synthetic_header(&output, ".host"),
                    );
                    let bytes = contents(&output, ".host");
                    assert_eq!(&bytes[bytes.len() - 4..], &0x12345678u32.to_le_bytes());
                    observed
                });
                assert_data_snapshot(snapshots, format_args!("{reversed} {symbolic} {selector}"), |o| {
                    unwritable(&mut o.2.2)
                });
            }
        }
    }
}

#[test]
fn synthetic_inputs_participate_in_output_constraints() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("synthetic-constraints.s", ".text\n.global _start\n_start: ret\n", x86_flags(elf32));
        for mode in ["static", "shared", "partial"] {
            for name in [
                ".got",
                ".got.plt",
                ".igot.plt",
                ".iplt",
                ".plt",
                ".dynsym",
                ".dynstr",
                ".dynamic",
                ".note.gnu.build-id",
            ] {
                for writable in [false, true] {
                    let constraint = if writable { "ONLY_IF_RW" } else { "ONLY_IF_RO" };
                    let script = t.write("synthetic-constraints.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {constraint} {{ *synthetic-constraints.o({name}) LONG(0x12345678) }} }}"
                        ));
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let mut command = Command::new(linker);
                        // Compare constraints with the same synthetic tables,
                        // independent of the system linker's hash default.
                        command.arg("--hash-style=both").args(x86_emulation(elf32));
                        if mode == "shared" {
                            command.arg("-shared");
                        }
                        if mode == "partial" {
                            command.arg("-r");
                        }
                        if name == ".note.gnu.build-id" {
                            command.arg("--build-id=sha1");
                        }
                        let output = script_output(&mut command, &script, &[&object]);
                        let present = section_table(&output).iter().any(|(n, _, _)| n == ".host");
                        present.then(|| synthetic_header(&output, ".host"))
                    });
                    assert_eq!(observed, expected, "elf32={elf32} {mode} {name} {constraint}");
                }
            }
        }
    }
}

#[test]
fn empty_backend_inputs_keep_permissions_alignment_and_do_not_pad_data() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("empty-backend.s", ".text\n.global _start\n_start: ret\n", x86_flags(elf32));
        for shared in [false, true] {
            for name in [".got", ".plt", ".igot.plt", ".iplt"] {
                for prefix in ["", "BYTE(0x11)"] {
                    let script = t.write("empty-backend.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {{ {prefix} begin = .; *empty-backend.o({name}) end = .; LONG(0x12345678) }} }}"
                        ));
                    let snapshots = linker_snapshots(ld, |linker| {
                        let mut command = script_command(linker, elf32, false);
                        command.args(shared.then_some("-shared"));
                        let output = script_output(&mut command, &script, &[&object]);
                        (
                            synthetic_header(&output, ".host"),
                            sym(&output, "end") - sym(&output, "begin"),
                            contents(&output, ".host"),
                        )
                    });
                    assert_data_snapshot(
                        snapshots,
                        format_args!("elf32={elf32} shared={shared} {name} {prefix}"),
                        |o| unwritable(&mut o.0.2),
                    );
                }
            }
        }
    }
}

#[test]
fn build_id_notes_take_the_type_of_the_first_input_or_data_command() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("synthetic-note.s", ".text\n.global _start\n_start: ret\n");
    for shared in [false, true] {
        for prefix in ["", "begin = .;", "LONG(0x11223344)", "begin = .; LONG(0x11223344)"] {
            for suffix in ["", "LONG(0x55667788)"] {
                let script = t.write("synthetic-note.ld", format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {{ {prefix} *synthetic-note.o(.note.gnu.build-id) {suffix} }} }}"
                    ));
                let [expected, observed] = linker_snapshots(ld, |linker| {
                    let mut command = Command::new(linker);
                    command.args(shared.then_some("-shared"));
                    let output = script_output(command.arg("--build-id=sha1"), &script, &[&object]);
                    synthetic_header(&output, ".host")
                });
                assert_eq!(observed, expected, "{shared} {prefix} {suffix}");
            }
        }
    }
}

fn got_inputs(t: &mut TestDir, name: &str, elf32: bool) -> (PathBuf, PathBuf) {
    let a = t.obj(
        &format!("{name}-a.s"),
        if elf32 {
            ".text\n.global _start\n_start: mov foo@GOT(%ebx), %eax\nret\n"
        } else {
            ".text\n.global _start\n_start: mov foo@GOTPCREL(%rip), %rax\nret\n"
        },
        if elf32 { &["-m32", "-Wa,-mrelax-relocations=no"] } else { &["-Wa,-mrelax-relocations=no"] },
    );
    let b = t.obj(&format!("{name}-b.s"), ".data\n.global foo\nfoo: .quad 42\n", x86_flags(elf32));
    (a, b)
}

#[test]
fn script_selected_got_plt_keeps_reserved_loader_words_without_call_entries() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let (a, b) = got_inputs(&mut t, "reserved-got", elf32);
        for reversed in [false, true] {
            for selector in ["*(.got.plt)", "*reserved-got-a.o(.got.plt)", "*reserved-got-b.o(.got.plt)"] {
                for prefix in ["", "BYTE(0x11)"] {
                    let script = t.write("reserved-got.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {{ {prefix} begin = .; {selector} end = .; LONG(0x12345678) }} .data : {{ *(.data) }} table = _GLOBAL_OFFSET_TABLE_; }}"
                        ));
                    let snapshots = linker_snapshots(ld, |linker| {
                        let mut command = script_command(linker, elf32, false);
                        let inputs = if reversed { [&b, &a] } else { [&a, &b] };
                        let output = script_output(command.arg("-shared"), &script, &inputs);
                        let span = sym(&output, "end") - sym(&output, "begin");
                        let observed = (span, synthetic_header(&output, ".host"));
                        let bytes = contents(&output, ".host");
                        assert_eq!(&bytes[bytes.len() - 4..], &0x12345678u32.to_le_bytes());
                        if span != 0 {
                            let word = if elf32 { 4 } else { 8 };
                            let start = bytes.len() - 4 - 3 * word;
                            if elf32 {
                                assert_eq!(sym(&output, "table"), sym(&output, "end") - 3 * word as u64);
                            }
                            let value = if elf32 {
                                u32::from_le_bytes(bytes[start..start + word].try_into().unwrap()) as u64
                            } else {
                                u64::from_le_bytes(bytes[start..start + word].try_into().unwrap())
                            };
                            let dynamic =
                                section_table(&output).into_iter().find(|(name, _, _)| name == ".dynamic").unwrap().1;
                            assert_eq!(value, dynamic);
                            assert!(bytes[start + word..start + 3 * word].iter().all(|&byte| byte == 0));
                        }
                        observed
                    });
                    assert_data_snapshot(
                        snapshots,
                        format_args!("elf32={elf32} {reversed} {selector} {prefix}"),
                        |o| unwritable(&mut o.1.2),
                    );
                }
            }
        }
    }
}

#[test]
fn scripts_read_got_and_dynamic_symbols_as_their_storage_moves() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let (a, b) = got_inputs(&mut t, "backend-values", elf32);
        for reversed in [false, true] {
            for inside_section in [false, true] {
                for selector in ["*(.got.plt)", "*backend-values-a.o(.got.plt)"] {
                    let aliases = "got_alias = _GLOBAL_OFFSET_TABLE_; dynamic_alias = _DYNAMIC;";
                    let script = t.write("backend-values.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {{ BYTE(0x11) {} begin = .; {selector} end = .; LONG(_DYNAMIC) }} .data : {{ *(.data) }} .dynamic : {{ *(.dynamic) }} {} }}",
                            if inside_section { aliases } else { "" },
                            if inside_section { "" } else { aliases }
                        ));
                    let mut expected_span = None;
                    for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                        let mut command = script_command(linker, elf32, false);
                        let inputs = if reversed { [&b, &a] } else { [&a, &b] };
                        let output = script_output(command.arg("-shared"), &script, &inputs);
                        assert_eq!(sym(&output, "got_alias"), sym(&output, "_GLOBAL_OFFSET_TABLE_"));
                        let dynamic =
                            section_table(&output).into_iter().find(|(name, _, _)| name == ".dynamic").unwrap().1;
                        assert_eq!(sym(&output, "dynamic_alias"), dynamic);
                        if let Some(value) = symbol_value(&output, "_DYNAMIC") {
                            assert_eq!(value, dynamic);
                        }
                        let bytes = contents(&output, ".host");
                        assert_eq!(u32::from_le_bytes(bytes[bytes.len() - 4..].try_into().unwrap()) as u64, dynamic);
                        let span = sym(&output, "end") - sym(&output, "begin");
                        if let Some(previous) = expected_span {
                            assert_eq!(span, previous);
                        }
                        expected_span = Some(span);
                    }
                }
            }
        }
    }
}

#[test]
fn shared_script_aliases_keep_their_declared_section_outside_its_address_range() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object =
            t.obj("relative-alias.s", ".text\n.global _start\n_start: ret\n.data\n.quad 42\n", x86_flags(elf32));
        for symbolic in [false, true] {
            for stripped in [false, true] {
                for expression in ["7", "0x10000", ". + 0x10000", ". - 0x1000"] {
                    let script = t.write(
                        "relative-alias.ld",
                        format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {{ *(.data) alias = {expression}; }} }}"
                        ),
                    );
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let output = t.path("relative-alias.so");
                        let mut command = Command::new(linker);
                        command.arg("-shared").args(x86_emulation(elf32));
                        command.args(symbolic.then_some("-Bsymbolic"));
                        command.args(stripped.then_some("-s"));
                        run_script(&mut command, &script, &[&object], &output);
                        let mut observed = script_symbol_snapshot(&output, "alias");
                        let host = section_table(&output).into_iter().find(|(name, _, _)| name == ".host").unwrap().1;
                        observed.0 = observed.0.wrapping_sub(host);
                        observed
                    });
                    assert_eq!(observed, expected, "{elf32} {symbolic} {stripped} {expression}");
                }
            }
        }
    }
}

#[test]
fn dlopen_relocates_out_of_range_script_aliases() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object(
        "loader-alias.s",
        ".data\n.global pointer\npointer: .quad alias\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let script =
        t.write("loader-alias.ld", "SECTIONS { . = SIZEOF_HEADERS; .host : { * (.data) alias = 0x10000; } }\n");
    let source = t.write(
        "loader-alias.c",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 3) return 1;
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    struct link_map *map;
    if (dlinfo(h, RTLD_DI_LINKMAP, &map)) return 3;
    uintptr_t expected = map->l_addr + strtoull(argv[2], 0, 16);
    uintptr_t actual = (uintptr_t)dlsym(h, "alias");
    uintptr_t *pointer = dlsym(h, "pointer");
    return actual != expected || !pointer || *pointer != expected;
}
"#,
    );
    let executable = t.path("loader-alias");
    Command::new("cc").arg(&source).args(["-ldl", "-o"]).arg(&executable).checked_output();
    for symbolic in [false, true] {
        for stripped in [false, true] {
            for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                let library = t.path("loader-alias.so");
                let mut command = Command::new(linker);
                command.arg("-shared");
                command.args(symbolic.then_some("-Bsymbolic"));
                command.args(stripped.then_some("-s"));
                run_script(&mut command, &script, &[&object], &library);
                Command::new(&executable).arg(&library).arg(format!("{:x}", sym(&library, "alias"))).checked_output();
            }
        }
    }
}

#[test]
fn empty_backend_headers_cursors_and_boundary_owners_match_gnu() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("backend-empty.s", ".text\n.global _start\n_start: ret\n", x86_flags(elf32));
        for args in [&[][..], &["-shared"][..], &["-r"][..]] {
            for name in [".got", ".got.plt", ".plt", ".igot.plt", ".iplt"] {
                for keep in [false, true] {
                    for assignments in [false, true] {
                        let input = format!("*backend-empty.o({name})");
                        let input = if keep { format!("KEEP({input})") } else { input };
                        let script = t.write("backend-empty.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .dynamic : {{ *(.dynamic) }} .host : {{ {} {input} {} }} before = ABSOLUTE(.); alignment = ALIGNOF(.host); address = ADDR(.host); extent = SIZEOF(.host); .after : {{ LONG(123) }} }}",
                                if assignments { "begin = .; fixed = 123; far = . + 0x10000;" } else { "" },
                                if assignments { "end = .;" } else { "" }
                            ));
                        let [expected, observed] = linker_snapshots(ld, |linker| {
                            let mut command = Command::new(linker);
                            // Hash defaults differ: GNU on this host emits only GNU hash,
                            // while Bald emits both. Match dynamic-table sizes before
                            // comparing padding to the empty backend's aligned address.
                            command.args(args).arg("--hash-style=both").args(x86_emulation(elf32));
                            let output = script_output(&mut command, &script, &[&object]);
                            let headers = readelf_ok(&["-SW"], &output);
                            let host =
                                headers.lines().any(|line| line.split_whitespace().any(|field| field == ".host"));
                            let after =
                                section_table(&output).into_iter().find(|(name, _, _)| name == ".after").unwrap().1;
                            let address = sym(&output, "address");
                            (
                                host.then(|| synthetic_header(&output, ".host")),
                                sym(&output, "alignment"),
                                sym(&output, "extent"),
                                sym(&output, "before").wrapping_sub(address),
                                after.wrapping_sub(address),
                                assignments.then(|| {
                                    ["begin", "end", "fixed", "far", "address"].map(|name| {
                                        let mut symbol = script_symbol_snapshot(&output, name);
                                        symbol.0 = symbol.0.wrapping_sub(address);
                                        symbol
                                    })
                                }),
                            )
                        });
                        assert_eq!(observed, expected, "{elf32} {args:?} {name} {keep} {assignments}");
                    }
                }
            }
        }
    }
}

#[test]
fn empty_counter_commands_keep_only_explicit_dot_identity_headers() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("empty-counter.s", ".text\n.global _start\n_start: ret\n");
    for start in ["0x8001", "0x8008"] {
        for body in [
            ". = .;",
            ". += 0;",
            ". = . + 0;",
            ". = ALIGN(1);",
            ". = ALIGN(8);",
            ". = ALIGN(16);",
            ". = MAX(., .);",
            ". = MIN(., .);",
            ". = ABSOLUTE(.);",
            ". = . - 0;",
            ". = . * 1;",
            "FILL(1);",
            "a = 123;",
        ] {
            let script = t.write("empty-counter.ld", format!(
                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} . = {start}; .host : {{ {body} }} .after : {{ LONG(123) }} }}"
                ));
            let [expected, observed] = script_snapshots(ld, &script, &object, &[], |output| {
                let header = readelf_ok(&["-SW"], &output);
                header
                    .lines()
                    .any(|line| line.split_whitespace().any(|field| field == ".host"))
                    .then(|| script_section_snapshot(&output, ".host"))
            });
            assert_eq!(observed, expected, "{body}");
        }
    }
}

#[test]
fn empty_regular_and_common_inputs_require_a_matching_keep_to_retain_headers() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        for flags in ["a", "aw", "ax", "common"] {
            let input = if flags == "common" {
                ".comm zero,0,16\n".into()
            } else {
                format!(".section .raw,\"{flags}\"\n.balign 16\n")
            };
            let object =
                t.obj("regular-empty.s", &format!(".text\n.global _start\n_start: ret\n{input}"), x86_flags(elf32));
            for args in [&[][..], &["-shared"][..], &["-r"][..]] {
                for keeper in [0, 1, 2] {
                    for assignments in [false, true] {
                        let name = if flags == "common" { "COMMON" } else { ".raw" };
                        let selector = format!("*({name})");
                        let selector = match keeper {
                            1 => format!("KEEP({selector})"),
                            2 => format!("KEEP(*(.missing)) {selector}"),
                            _ => selector,
                        };
                        let script = t.write("regular-empty.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .dynamic : {{ *(.dynamic) }} .host : {{ {} {selector} {} }} address = ADDR(.host); alignment = ALIGNOF(.host); .after : {{ LONG(123) }} }}",
                                if assignments { "begin = .; fixed = 123; far = . + 0x10000;" } else { "" },
                                if assignments { "end = .;" } else { "" }
                            ));
                        let [expected, observed] = linker_snapshots(ld, |linker| {
                            let output = script_output(
                                Command::new(linker).args(args).args(x86_emulation(elf32)),
                                &script,
                                &[&object],
                            );
                            let headers = readelf_ok(&["-SW"], &output);
                            let header =
                                headers.lines().any(|line| line.split_whitespace().any(|field| field == ".host"));
                            let address = sym(&output, "address");
                            (
                                header,
                                sym(&output, "alignment"),
                                assignments.then(|| {
                                    ["begin", "end", "fixed", "far", "address"].map(|name| {
                                        let mut symbol = script_symbol_snapshot(&output, name);
                                        symbol.0 = symbol.0.wrapping_sub(address);
                                        symbol
                                    })
                                }),
                            )
                        });
                        assert_eq!(observed, expected, "{elf32} {flags} {args:?} {keeper} {assignments}");
                    }
                }
            }
        }
    }
}

#[test]
fn repeated_empty_descriptions_use_their_own_header_retention_rules() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t
        .object("empty-repeated.s", ".text\n.global _start\n_start: ret\n.section .one,\"aw\"\n.section .two,\"aw\"\n");
    for (first, second) in [
        (". = .;", "begin2 = .; *(.two) end2 = .;"),
        ("begin1 = .; *(.one) end1 = .;", ". = .;"),
        ("KEEP(*(.one))", "*(.two)"),
        ("*(.one)", "KEEP(*(.two))"),
    ] {
        let script = t.write("empty-repeated.ld", format!(
                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host : {{ {first} }} .host : {{ {second} }} .after : {{ LONG(123) }} }}"
            ));
        let [expected, observed] =
            script_snapshots(ld, &script, &object, &[], |output| repeated_section_snapshots(&output, ".host"));
        assert_eq!(observed, expected, "{first} / {second}");
    }
}

#[test]
fn subalign_does_not_raise_empty_backend_input_alignment() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("backend-subalign.s", ".text\n.global _start\n_start: ret\n", x86_flags(elf32));
        for shared in [false, true] {
            for name in [".got", ".got.plt", ".plt", ".igot.plt", ".iplt"] {
                for subalign in [4, 32, 64] {
                    for bytes in [false, true] {
                        for keep in [false, true] {
                            let input = format!("*({name})");
                            let input = if keep { format!("KEEP({input})") } else { input };
                            let script = t.write("backend-subalign.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .dynamic : {{ *(.dynamic) }} .host : SUBALIGN({subalign}) {{ {} begin = .; {input} end = .; {} }} alignment = ALIGNOF(.host); address = ADDR(.host); .after : {{ LONG(123) }} }}",
                                    if bytes { "BYTE(0x11);" } else { "" },
                                    if bytes { "LONG(0x12345678);" } else { "" }
                                ));
                            let [expected, observed] = linker_snapshots(ld, |linker| {
                                let mut command = Command::new(linker);
                                command.args(shared.then_some("-shared"));
                                command.args(x86_emulation(elf32));
                                let output = script_output(&mut command, &script, &[&object]);
                                let address = sym(&output, "address");
                                let headers = readelf_ok(&["-SW"], &output);
                                let header =
                                    headers.lines().any(|line| line.split_whitespace().any(|field| field == ".host"));
                                (
                                    sym(&output, "alignment"),
                                    sym(&output, "begin").wrapping_sub(address),
                                    sym(&output, "end").wrapping_sub(address),
                                    header.then(|| synthetic_header(&output, ".host")),
                                )
                            });
                            assert_eq!(observed, expected, "{elf32} {shared} {name} {subalign} {bytes} {keep}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn discarded_empty_inputs_leave_memory_and_load_region_cursors_unchanged() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj(
            "empty-region.s",
            ".text\n.global _start\n_start: ret\n.section .raw,\"aw\"\n.balign 16\n",
            x86_flags(elf32),
        );
        for name in [".got", ".got.plt", ".raw"] {
            for keep in [false, true] {
                for assignments in [false, true] {
                    for load_region in [false, true] {
                        let input = format!("*({name})");
                        let input = if keep { format!("KEEP({input})") } else { input };
                        let script = t.write("empty-region.ld", format!(
                                "MEMORY {{ ROM (rx) : ORIGIN = 0x8000, LENGTH = 0x1000 RAM (rw) : ORIGIN = 0x9001, LENGTH = 0x1000 LOAD (r) : ORIGIN = 0xa003, LENGTH = 0x1000 }} SECTIONS {{ .text : {{ *(.text) }} >ROM .host : {{ {} {input} {} }} >RAM {} address = ADDR(.host); load = LOADADDR(.host); .after : {{ BYTE(1) }} >RAM {} tail = ADDR(.after); tail_load = LOADADDR(.after); /DISCARD/ : {{ *(.raw) }} }}",
                                if assignments { "begin = .;" } else { "" },
                                if assignments { "end = .;" } else { "" },
                                if load_region { "AT>LOAD" } else { "" },
                                if load_region { "AT>LOAD" } else { "" }
                            ));
                        let [expected, observed] = x86_snapshots(ld, &script, &object, elf32, false, |output| {
                            ["address", "load", "tail", "tail_load"].map(|name| sym(&output, name))
                        });
                        assert_eq!(observed, expected, "{elf32} {name} {keep} {assignments} {load_region}");
                    }
                }
            }
        }
    }
}

#[test]
fn kept_empty_inputs_own_pending_outer_dot_symbols() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj(
            "kept-empty-dot.s",
            ".text\n.global _start\n_start: ret\n.section .raw,\"aw\"\n.balign 16\n",
            x86_flags(elf32),
        );
        for args in [&[][..], &["-shared"][..], &["-r"][..]] {
            for name in [".got", ".raw", ".plt"] {
                for keep in [false, true] {
                    let input = if keep { format!("KEEP(*({name}))") } else { format!("KEEP(*(.missing)) *({name})") };
                    let script = t.write("kept-empty-dot.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .dynamic : {{ *(.dynamic) }} . = ALIGN(32); before = .; .host : {{ {input} }} address = ADDR(.host); .after : {{ LONG(123) }} /DISCARD/ : {{ *(.raw) }} }}"
                        ));
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let output = script_output(
                            Command::new(linker).args(args).args(x86_emulation(elf32)),
                            &script,
                            &[&object],
                        );
                        let mut observed = script_symbol_snapshot(&output, "before");
                        observed.0 = observed.0.wrapping_sub(sym(&output, "address"));
                        observed
                    });
                    assert_eq!(observed, expected, "{elf32} {args:?} {name} {keep}");
                }
            }
        }
    }
}

#[test]
fn partial_links_create_unavailable_backend_headers_only_when_addresses_are_read() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("partial-backend.s", ".text\n.global _start\n_start: ret\n", x86_flags(elf32));
        for name in [".got", ".got.plt", ".plt", ".iplt", ".igot.plt", ".dynamic", ".dynsym", ".hash"] {
            for query in [
                "",
                "address = ADDR(.host);",
                "address = LOADADDR(.host);",
                "extent = SIZEOF(.host);",
                "alignment = ALIGNOF(.host);",
            ] {
                let script = t.write(
                    "partial-backend.ld",
                    format!(
                        "SECTIONS {{ .text : {{ *(.text) }} .host : {{ *({name}) }} {query} .after : {{ BYTE(1) }} }}"
                    ),
                );
                let [expected, observed] = linker_snapshots(ld, |linker| {
                    let output =
                        script_output(Command::new(linker).arg("-r").args(x86_emulation(elf32)), &script, &[&object]);
                    let headers = readelf_ok(&["-SW"], &output);
                    let header = headers.lines().any(|line| line.split_whitespace().any(|field| field == ".host"));
                    header.then(|| synthetic_header(&output, ".host"))
                });
                assert_eq!(observed, expected, "{elf32} {name} {query}");
            }
        }
    }
}

#[test]
fn partial_link_note_headers_require_actual_requested_notes() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("partial-notes.s", START, x86_flags(elf32));
        for input in [
            "*(.note.gnu.build-id)",
            "*(.note.package)",
            "*(.note.gnu.property)",
            "*(.note.android.memtag)",
            "*(.note.*)",
            "missing*.o(.note.*)",
        ] {
            for args in [&[][..], &["--build-id=0x11223344"][..], &["--package-metadata={}"][..], &["-z", "ibt"][..]] {
                for query in [
                    "",
                    "address = ADDR(.host);",
                    "address = LOADADDR(.host);",
                    "extent = SIZEOF(.host);",
                    "alignment = ALIGNOF(.host);",
                ] {
                    let script = t.write(
                        "partial-notes.ld",
                        format!(
                            "SECTIONS {{ .text : {{ *(.text) }} .host : {{ {input} }} {query} .tail : {{ BYTE(1) }} }}"
                        ),
                    );
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let output = script_output(
                            Command::new(linker).arg("-r").args(args).args(x86_emulation(elf32)),
                            &script,
                            &[&object],
                        );
                        [".host", ".note.gnu.build-id", ".note.package", ".note.gnu.property", ".note.android.memtag"]
                            .map(|name| repeated_section_snapshots(&output, name))
                    });
                    assert_eq!(observed, expected, "{elf32} {input} {args:?} {query}");
                }
            }
        }
    }
}

#[test]
fn requested_build_id_and_package_notes_obey_script_discard_order() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("discard-notes.s", START, x86_flags(elf32));
        for args in [&[][..], &["-r"][..], &["-shared"][..]] {
            for name in [".note.gnu.build-id", ".note.package"] {
                for selector in
                    [format!("*({name})"), format!("missing*.o({name})"), format!("*discard-notes.o({name})")]
                {
                    for discard_first in [false, true] {
                        let discard = format!("/DISCARD/ : {{ {selector} }}");
                        let script = t.write("discard-notes.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {} .host : {{ *({name}) }} {} .tail : {{ BYTE(1) }} }}",
                                if discard_first { &discard } else { "" },
                                if discard_first { "" } else { &discard }
                            ));
                        let [expected, observed] = linker_snapshots(ld, |linker| {
                            let mut command = Command::new(linker);
                            command.args(args).args(["--build-id=0x11223344", "--package-metadata={}"]);
                            command.args(x86_emulation(elf32));
                            let output = script_output(&mut command, &script, &[&object]);
                            [".host", name].map(|name| {
                                repeated_section_snapshots(&output, name)
                                    .into_iter()
                                    .map(|(kind, _, size, flags, align, bytes)| (kind, size, flags, align, bytes))
                                    .collect::<Vec<_>>()
                            })
                        });
                        assert_eq!(observed, expected, "{elf32} {args:?} {name} {selector} {discard_first}");
                    }
                }
            }
        }
    }
}

#[test]
fn partial_note_payloads_follow_body_commands_and_noload() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("note-bodies.s", START, x86_flags(elf32));
        for (name, args) in [
            (".note.gnu.build-id", &["--build-id=0x11"][..]),
            (".note.package", &["--package-metadata={}"][..]),
            (".note.gnu.property", &["-z", "ibt"][..]),
        ] {
            for own_name in [false, true] {
                for noload in [false, true] {
                    for (before, after) in [
                        ("BYTE(0xee);", ""),
                        ("FILL(0xdeadbeef); BYTE(0xaa);", ""),
                        (". += 3;", ""),
                        (". = MAX(., ADDR(.text) + 0x40);", ""),
                        ("", "BYTE(0xdd);"),
                    ] {
                        let output_name = if own_name { name } else { ".host" };
                        let script = t.write("note-bodies.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {output_name} 0x8001 {} : {{ begin = .; {before} *({name}) {after} end = .; }} .tail : {{ LONG(0x12345678) }} }}",
                                if noload { "(NOLOAD)" } else { "" }
                            ));
                        let [expected, observed] = linker_snapshots(ld, |linker| {
                            let linker_is_bald = linker == bald_bfd_executable();
                            let mut command = Command::new(linker);
                            command.arg("-r").args(args).args(x86_emulation(elf32));
                            let output = script_output(&mut command, &script, &[&object]);
                            let header = repeated_section_snapshots(&output, output_name);
                            let tail = repeated_section_snapshots(&output, ".tail");
                            let dots = ["begin", "end"].map(|name| script_symbol_snapshot(&output, name));
                            // GNU 2.42 corrupts following data/symbols when writing NOLOAD
                            // notes. Compare headers, and independently check Bald's intact data.
                            if noload {
                                if linker_is_bald {
                                    assert_eq!(tail[0].5, vec!["78563412".to_owned()]);
                                    assert_eq!(dots[1].0, header[0].2);
                                    assert_eq!(dots[1].1, "GLOBAL");
                                }
                                (header, Vec::new(), None)
                            } else {
                                (header, tail, Some(dots))
                            }
                        });
                        assert_eq!(observed, expected, "{elf32} {name} {own_name} {noload} {before} / {after}");
                    }
                }
            }
        }
    }
}

#[test]
fn partial_build_id_hashes_are_written_after_complete_output() {
    let Some(mut t) = TestDir::x86_64() else { return };
    for elf32 in [false, true] {
        let object = t.obj("hash-notes.s", START, x86_flags(elf32));
        for (style, length) in [("sha1", 40), ("md5", 32)] {
            for name in [".note.gnu.build-id", ".host"] {
                let mut ids = Vec::new();
                for byte in [17, 17, 23] {
                    let script = t.write("hash-notes.ld", format!(
                            "SECTIONS {{ .text : {{ *(.text) }} {name} : {{ *(.note.gnu.build-id) }} .changed : {{ BYTE({byte}) }} }}"
                        ));
                    let mut command = bald_ld();
                    command.arg("-r").arg(format!("--build-id={style}"));
                    command.args(x86_emulation(elf32));
                    let output = script_output(&mut command, &script, &[&object]);
                    let notes = readelf_ok(&["-n"], &output);
                    let id = notes
                        .lines()
                        .find_map(|line| line.trim().strip_prefix("Build ID: "))
                        .unwrap_or_else(|| panic!("missing build ID: {notes}"));
                    assert_eq!(id.len(), length);
                    assert!(id.bytes().all(|b| b.is_ascii_hexdigit()));
                    assert!(id.bytes().any(|b| b != b'0'));
                    ids.push(id.to_owned());
                    assert_eq!(repeated_section_snapshots(&output, name).len(), 1);
                }
                assert_eq!(ids[0], ids[1], "same contents must produce the same ID");
                assert_ne!(ids[1], ids[2], "late script data must affect the ID");
            }
        }
    }
}

#[test]
fn partial_section_headers_describe_the_actual_address_alignment() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj(
            "header-alignment.s",
            ".text\n.globl _start\n_start: ret\n.section .payload,\"aw\"\n.p2align 5\n.byte 7\n",
            x86_flags(elf32),
        );
        for args in [&[][..], &["-r"][..], &["-shared"][..]] {
            for address in [0x8001, 0x8002, 0x8004, 0x8008, 0x8010, 0x8020] {
                for body in ["*(.payload)", "BYTE(0x11); *(.payload)"] {
                    let script = t.write("header-alignment.ld", format!(
                            "SECTIONS {{ .text 0x7000 : {{ *(.text) }} .host {address} : {{ {body} }} measured = ALIGNOF(.host); }}"
                        ));
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let output = script_output(
                            Command::new(linker).args(args).args(x86_emulation(elf32)),
                            &script,
                            &[&object],
                        );
                        (repeated_section_snapshots(&output, ".host"), script_symbol_snapshot(&output, "measured"))
                    });
                    assert_eq!(observed, expected, "{elf32} {args:?} {address} {body}");
                }
            }
        }
    }
}

#[test]
fn requested_android_notes_obey_discard_and_have_valid_partial_payloads() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("android-notes.s", ".text\n.globl _start\n_start: ret\n");
    for args in [&[][..], &["-r"][..], &["-shared"][..]] {
        for mode in ["none", "sync", "async"] {
            for discard in [false, true] {
                let script = t.write(
                    "android-notes.ld",
                    format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {} .host : {{ *(.note.android.memtag) }} }}",
                        if discard { "/DISCARD/ : { *(.note.android.memtag) }" } else { "" }
                    ),
                );
                let output = script_output(
                    bald_ld()
                        .args(args)
                        .args(["--android-memtag-heap", "--android-memtag-stack"])
                        .arg(format!("--android-memtag-mode={mode}")),
                    &script,
                    &[&object],
                );
                let headers = readelf_ok(&["-SW"], &output);
                assert!(
                    !headers.contains(".note.android.memtag"),
                    "backend note must not keep a duplicate header: {headers}"
                );
                let host = repeated_section_snapshots(&output, ".host");
                // LLD 18 and 21 write no note for mode none, whatever else is asked.
                if discard || mode == "none" {
                    assert!(host.is_empty(), "{args:?} {mode} {discard}");
                } else {
                    assert_eq!(host.len(), 1);
                    assert_eq!(host[0].0, "NOTE");
                    assert_eq!(host[0].2, 24);
                    let notes = readelf_ok(&["-n"], &output);
                    assert!(notes.contains("Android"), "invalid Android payload: {notes}");
                }
            }
        }
    }
}

#[test]
fn literal_build_id_payload_sizes_match_gnu_without_padding() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("literal-note.s", START, x86_flags(elf32));
        for args in [&[][..], &["-r"][..], &["-shared"][..]] {
            for id in ["11", "112233", "1122334455", "11223344556677"] {
                for renamed in [false, true] {
                    let script = t.write(
                        "literal-note.ld",
                        if renamed {
                            "SECTIONS { .text 0x8000 : { *(.text) } .host : { *(.note.gnu.build-id) } }"
                        } else {
                            "SECTIONS { .text 0x8000 : { *(.text) } }"
                        },
                    );
                    let name = if renamed { ".host" } else { ".note.gnu.build-id" };
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let mut command = Command::new(linker);
                        command.args(args).arg(format!("--build-id=0x{id}"));
                        command.args(x86_emulation(elf32));
                        let output = script_output(&mut command, &script, &[&object]);
                        let observed: Vec<_> = repeated_section_snapshots(&output, name)
                            .into_iter()
                            .map(|(kind, _, size, flags, align, bytes)| (kind, size, flags, align, bytes))
                            .collect();
                        observed
                    });
                    assert_eq!(observed, expected, "{elf32} {args:?} {id} {renamed}");
                }
            }
        }
    }
}

#[test]
fn final_note_payloads_follow_their_own_patterns_and_keep_types() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("final-note-body.s", START, x86_flags(elf32));
        for mode in [&[][..], &["-shared"][..]] {
            for (name, args) in [
                (".note.gnu.build-id", &["--build-id=0x112233"][..]),
                (".note.package", &["--package-metadata={}"][..]),
                (".note.gnu.property", &["-z", "ibt"][..]),
            ] {
                for own in [false, true] {
                    for (before, after) in [
                        ("BYTE(0xee);", ""),
                        ("FILL(0xdeadbeef); BYTE(0xaa);", ""),
                        (". += 3;", ""),
                        (". = MAX(., ADDR(.text) + 0x1040);", ""),
                        ("", "BYTE(0xdd);"),
                        ("", ""),
                    ] {
                        let host = if own { name } else { ".host" };
                        let script = t.write("final-note-body.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 : {{ begin = .; {before} *({name}) {after} end = .; }} }}"
                            ));
                        let [expected, observed] = linker_snapshots(ld, |linker| {
                            let output = script_output(
                                Command::new(linker).args(mode).args(args).args(x86_emulation(elf32)),
                                &script,
                                &[&object],
                            );
                            let headers = readelf_ok(&["-lW"], &output);
                            let mut notes: Vec<_> = headers
                                .lines()
                                .filter_map(|line| {
                                    let fields: Vec<_> = line.split_whitespace().collect();
                                    matches!(fields.first().copied(), Some("NOTE" | "GNU_PROPERTY")).then(|| {
                                        fields
                                            .iter()
                                            .enumerate()
                                            .filter(|(index, _)| *index != 1)
                                            .map(|(_, field)| (*field).to_owned())
                                            .collect::<Vec<_>>()
                                    })
                                })
                                .collect();
                            notes.sort();
                            (
                                repeated_section_snapshots(&output, host),
                                ["begin", "end"].map(|name| sym(&output, name)),
                                notes,
                            )
                        });
                        assert_eq!(observed, expected, "{elf32} {mode:?} {name} {own} {before} / {after}");
                    }
                }
            }
        }
    }
}

#[test]
fn rebuilt_property_notes_preserve_the_input_section_type() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        for input_type in ["note", "progbits"] {
            let object = t.obj("typed-property.s", &format!(".text\n.globl _start\n_start: ret\n.section .note.gnu.property,\"a\",@{input_type}\n.p2align {}\n.long 4, {}, 5\n.asciz \"GNU\"\n.long 0xc0000002, 4, 1{}\n", if elf32 { 2 } else { 3 }, if elf32 { 12 } else { 16 }, if elf32 { "" } else { ",0" }), x86_flags(elf32));
            for mode in [&[][..], &["-shared"][..], &["-r"][..]] {
                for own in [false, true] {
                    for before in ["", "BYTE(0xee);"] {
                        let host = if own { ".note.gnu.property" } else { ".host" };
                        let script = t.write("typed-property.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9000 : {{ {before} *(.note.gnu.property) }} }}"
                            ));
                        let [expected, observed] = linker_snapshots(ld, |linker| {
                            let output = script_output(
                                Command::new(linker).args(mode).args(x86_emulation(elf32)),
                                &script,
                                &[&object],
                            );
                            repeated_section_snapshots(&output, host)
                        });
                        assert_eq!(observed, expected, "{elf32} {input_type} {mode:?} {own} {before}");
                    }
                }
            }
        }
    }
}

#[test]
fn final_noload_notes_do_not_write_past_the_file_contents() {
    let Some(mut t) = TestDir::x86_64() else { return };
    for elf32 in [false, true] {
        let object = t.obj("noload-note.s", START, x86_flags(elf32));
        for mode in [&[][..], &["-shared"][..]] {
            for (name, args) in [
                (".note.gnu.build-id", &["--build-id=0x112233"][..]),
                (".note.gnu.build-id", &["--build-id=sha1"][..]),
                (".note.package", &["--package-metadata={}"][..]),
                (".note.gnu.property", &["-z", "ibt"][..]),
                (".note.android.memtag", &["--android-memtag-mode=sync"][..]),
            ] {
                for own in [false, true] {
                    for tail in ["", ".tail 0x9100 : { LONG(0x12345678) }"] {
                        let host = if own { name } else { ".host" };
                        let script = t.write("noload-note.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9000 (NOLOAD) : {{ begin = .; *({name}) end = .; }} {tail} }}"
                            ));
                        let mut command = bald_ld();
                        command.args(mode).args(args).args(x86_emulation(elf32));
                        let exe = t.path("noload-note.out");
                        command.arg("-T").arg(&script).arg(&object).arg("-o").arg(&exe).checked_output();
                        let section = repeated_section_snapshots(&exe, host);
                        assert_eq!(section.len(), 1);
                        assert_eq!(section[0].0, "NOBITS");
                        assert_eq!(sym(&exe, "end") - sym(&exe, "begin"), section[0].2);
                        assert_eq!(repeated_section_snapshots(&exe, ".text")[0].5, vec!["c3".to_owned()]);
                        if !tail.is_empty() {
                            assert_eq!(repeated_section_snapshots(&exe, ".tail")[0].5, vec!["78563412".to_owned()]);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn final_build_id_hashes_preserve_script_prefixes() {
    let Some(mut t) = TestDir::x86_64() else { return };
    for elf32 in [false, true] {
        let object = t.obj("prefixed-hash.s", START, x86_flags(elf32));
        for own in [false, true] {
            let host = if own { ".note.gnu.build-id" } else { ".host" };
            let mut previous = None;
            for data in [17, 17, 23] {
                let script = t.write("prefixed-hash.ld", format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9000 : {{ BYTE(0xee); *(.note.gnu.build-id) LONG({data}); }} }}"
                    ));
                let exe = t.path("prefixed-hash.out");
                let mut command = bald_ld();
                command.arg("--build-id=sha1").args(x86_emulation(elf32));
                run_script(&mut command, &script, &[&object], &exe);
                let section = repeated_section_snapshots(&exe, host);
                let payload = section[0].5.concat();
                assert_eq!(section[0].2, 44);
                assert!(payload.starts_with("ee000000040000001400000003000000474e5500"), "{payload}");
                let hash = &payload[40..80];
                assert_ne!(hash, "0".repeat(40));
                if let Some(old) = &previous {
                    if data == 17 {
                        assert_eq!(hash, old);
                    } else {
                        assert_ne!(hash, old);
                    }
                }
                previous = Some(hash.to_owned());
            }
        }
    }
}

#[test]
fn cancelled_property_notes_drop_partial_headers_unless_addresses_are_read() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let flags = x86_flags(elf32);
        let property = t.obj("cancel-property.s", &format!(".text\n.globl _start\n_start: ret\n.section .note.gnu.property,\"a\",@note\n.p2align {}\n.long 4, {}, 5\n.asciz \"GNU\"\n.long 0xc0000002,4,1{}\n", if elf32 { 2 } else { 3 }, if elf32 { 12 } else { 16 }, if elf32 { "" } else { ",0" }), flags);
        let plain = t.obj("cancel-plain.s", ".text\n.globl extra\nextra: ret\n", flags);
        for own in [false, true] {
            for query in ["", "ADDR", "LOADADDR", "SIZEOF", "ALIGNOF"] {
                for keep in [false, true] {
                    let host = if own { ".note.gnu.property" } else { ".host" };
                    let selector = if keep { "KEEP(*(.note.gnu.property))" } else { "*(.note.gnu.property)" };
                    let read = if query.is_empty() { String::new() } else { format!("probe = {query}({host});") };
                    let script = t.write("cancelled-property.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9000 : {{ {selector} }} .tail : {{ BYTE(0xee); }} here = ADDR(.tail); {read} }}"
                        ));
                    let [expected, observed] = linker_snapshots(ld, |linker| {
                        let output = script_output(
                            Command::new(linker).arg("-r").args(x86_emulation(elf32)),
                            &script,
                            &[&property, &plain],
                        );
                        (
                            repeated_section_snapshots(&output, host),
                            repeated_section_snapshots(&output, ".tail"),
                            sym(&output, "here"),
                            if query.is_empty() { None } else { Some(sym(&output, "probe")) },
                        )
                    });
                    assert_eq!(observed, expected, "{elf32} {own} {query} {keep}");
                }
            }
        }
    }
}

#[test]
fn empty_partial_note_descriptions_have_name_derived_types() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("empty-note-type.s", ".text\n.globl _start\n_start: ret\n");
    for name in [".note.gnu.build-id", ".note.package", ".note.foo", ".notefoo", ".note", "note.foo"] {
        for query in ["ADDR", "LOADADDR"] {
            for body in ["*(missing)", "boundary = .; *(missing)", "FILL(0x11); *(missing)"] {
                let script = t.write(
                    "empty-note-type.ld",
                    format!("SECTIONS {{ {name} : {{ {body} }} probe = {query}({name}); }}"),
                );
                let [expected, observed] =
                    script_snapshots(ld, &script, &object, &["-r"], |output| repeated_section_snapshots(&output, name));
                assert_eq!(observed, expected, "{name} {query} {body}");
            }
        }
    }
}

#[test]
fn absent_property_padding_preserves_following_section_addresses() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let flags = x86_flags(elf32);
        let property = t.obj("absent-padding-property.s", &format!(".text\n.globl _start\n_start: ret\n.section .note.gnu.property,\"a\",@note\n.p2align {}\n.long 4, {}, 5\n.asciz \"GNU\"\n.long 0xc0000002,4,1{}\n", if elf32 { 2 } else { 3 }, if elf32 { 12 } else { 16 }, if elf32 { "" } else { ",0" }), flags);
        let plain = t.obj("absent-padding-plain.s", ".text\n.globl extra\nextra: ret\n", flags);
        for own in [false, true] {
            let host = if own { ".note.gnu.property" } else { ".host" };
            for mode in ["-r", ""] {
                for padding in [
                    ". += 7;",
                    ". = ALIGN(8);",
                    ". += SIZEOF(.text);",
                    ". = . + late;",
                    ". += 0;",
                    ". = ALIGN(1);",
                    "FILL(0x1234); . += 7;",
                    "begin = .; . += 7; end = .;",
                    ". = MAX(., ADDR(.text) + 0x1040);",
                    ". += 7; BYTE(0xee);",
                    "BYTE(0xee); . += 7;",
                    "LONG(0x12345678);",
                ] {
                    let script = t.write("absent-padding.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 : {{ *(.note.gnu.property) {padding} }} .tail : {{ BYTE(0x5a); }} here = ADDR(.tail); probe = ALIGNOF({host}); late = 7; }}"
                        ));
                    let snapshots = linker_cases(ld, [false, true]).map(|(bald, linker)| {
                        let mut command = Command::new(linker);
                        if !mode.is_empty() {
                            command.arg(mode);
                        }
                        command.args(x86_emulation(elf32));
                        let output = script_output(&mut command, &script, &[&property, &plain]);
                        let mut host_snapshot = repeated_section_snapshots(&output, host);
                        if own && mode == "-r" && padding.starts_with("FILL") {
                            if bald {
                                assert_eq!(host_snapshot[0].5.concat(), "12341234123412");
                            }
                            host_snapshot[0].5.clear();
                        }
                        (
                            host_snapshot,
                            repeated_section_snapshots(&output, ".tail"),
                            sym(&output, "here"),
                            sym(&output, "probe"),
                        )
                    });
                    assert_data_snapshot(snapshots, format_args!("{elf32} {own} {mode} {padding}"), |o| {
                        o.0.iter_mut().chain(o.1.iter_mut()).for_each(|s| unwritable(&mut s.3))
                    });
                }
            }
        }
    }
}

#[test]
fn rebuilt_riscv_attributes_follow_script_patterns() {
    skip_unless!(x86_64_host());
    let Some(t) = attributes_fixture() else { return };
    for elf32 in [false, true] {
        let object = assemble_attributes(&t, "placed-attributes", RISCV_START_SPACED, elf32);
        for partial in [false, true] {
            let (payload, length) = reference_attributes(&t, "attributes-reference.out", &object, partial);
            for own in [false, true] {
                let host = if own { ".riscv.attributes" } else { ".attrs" };
                for (before, after) in [
                    ("", ""),
                    ("BYTE(0xee);", ""),
                    (". += 3;", ""),
                    ("", "LONG(0x12345678);"),
                    ("BYTE(0xee);", "LONG(0x12345678);"),
                ] {
                    let script = t.write("placed-attributes.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9000 : {{ {before} begin = .; *(.riscv.attributes) end = .; {after} }} .tail : {{ BYTE(0x5a); }} }}"
                        ));
                    let mut command = bald_ld();
                    command.args(partial.then_some("-r"));
                    let output = script_output(&mut command, &script, &[&object]);
                    let snapshots = repeated_section_snapshots(&output, host);
                    assert_eq!(snapshots.len(), 1, "{elf32} {partial} {own} {before} {after}");
                    let prefix = match before {
                        "BYTE(0xee);" => "ee",
                        ". += 3;" => "000000",
                        _ => "",
                    };
                    let suffix = if after.is_empty() { "" } else { "78563412" };
                    assert_eq!(
                        snapshots[0].5.concat(),
                        format!("{prefix}{payload}{suffix}"),
                        "{elf32} {partial} {own} {before} {after}"
                    );
                    assert_eq!(snapshots[0].2, length + (prefix.len() + suffix.len()) as u64 / 2);
                    assert_eq!(sym(&output, "end") - sym(&output, "begin"), length);
                    if !own {
                        assert!(repeated_section_snapshots(&output, ".riscv.attributes").is_empty());
                    }
                    // GNU overwrites script data in own-name attribute descriptions.
                    // Renamed descriptions and unadorned own-name descriptions are valid oracles.
                    if !own || (before.is_empty() && after.is_empty()) {
                        let oracle = t.path("placed-attributes-gnu.out");
                        let mut command = Command::new("riscv64-linux-gnu-ld");
                        if elf32 {
                            command.args(["-m", "elf32lriscv"]);
                        }
                        command.args(partial.then_some("-r"));
                        command.arg("-T").arg(&script).arg(&object).arg("-o").arg(&oracle).checked_output();
                        assert_eq!(
                            snapshots,
                            repeated_section_snapshots(&oracle, host),
                            "{elf32} {partial} {own} {before} {after}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn counter_operands_wait_for_section_and_symbol_values() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj(
            "counter-operands.s",
            ".text\n.p2align 3\n.globl _start\n_start: .byte 0xc3,0x90\n",
            x86_flags(elf32),
        );
        for partial in [false, true] {
            for operand in [
                "SIZEOF(.text)",
                "ALIGNOF(.text)",
                "DEFINED(_start)",
                "SIZEOF_HEADERS",
                "ADDR(.text)",
                "LOADADDR(.text)",
                "ALIGN(4)",
                "(1 ? SIZEOF(.text) : 0)",
                "(1 + 2) * 3",
                "CONSTANT(COMMONPAGESIZE)",
            ] {
                let script = t.write("counter-operands.ld", format!(
                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .pad 0x9001 : {{ before = .; . += {operand}; after = .; }} .tail 0x20000 : {{ BYTE(0x5a); }} }}"
                    ));
                for linker in [PathBuf::from(ld), bald_bfd_executable()] {
                    let output = script_output(&mut script_command(linker, elf32, partial), &script, &[&object]);
                    let size = match operand {
                        "SIZEOF(.text)" | "(1 ? SIZEOF(.text) : 0)" => 2,
                        "ALIGNOF(.text)" => 8,
                        "DEFINED(_start)" => 1,
                        "ADDR(.text)" => 0x11001,
                        "LOADADDR(.text)" => 0x11001,
                        "ALIGN(4)" => 3,
                        "(1 + 2) * 3" => 9,
                        "CONSTANT(COMMONPAGESIZE)" => 0x1000,
                        "SIZEOF_HEADERS" => {
                            let bytes = std::fs::read(&output).unwrap();
                            let (header, phdr, field) = if elf32 { (52, 32, 44) } else { (64, 56, 56) };
                            header + phdr * u16::from_le_bytes([bytes[field], bytes[field + 1]]) as u64
                        }
                        _ => unreachable!(),
                    };
                    let observed = repeated_section_snapshots(&output, ".pad");
                    assert_eq!(observed[0].2, size, "{elf32} {partial} {operand}");
                    assert_eq!(sym(&output, "after") - sym(&output, "before"), size, "{elf32} {partial} {operand}");
                }
            }
        }
    }
}

#[test]
fn script_only_note_storage_uses_name_derived_types() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("script-only-note.s", START, x86_flags(elf32));
        for partial in [false, true] {
            for name in [".note", ".notefoo", ".note.foo", ".note.gnu.build-id", ".note.package", "note.foo"] {
                for (kind, body) in [
                    ("", "BYTE(0xee); LONG(0x12345678);"),
                    ("", ". += 7;"),
                    ("", ". += 0;"),
                    ("(INFO)", "BYTE(0xee); LONG(0x12345678);"),
                    ("(NOLOAD)", "BYTE(0xee); LONG(0x12345678);"),
                ] {
                    let script = t.write("script-only-note.ld", format!(
                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {name} 0x9001 {kind} : {{ begin = .; {body} end = .; }} .tail 0xa000 : {{ BYTE(0x5a); }} }}"
                        ));
                    let snapshots = linker_snapshots(ld, |linker| {
                        let output = t.path("script-only-note.out");
                        run_script(&mut script_command(linker, elf32, partial), &script, &[&object], &output);
                        (repeated_section_snapshots(&output, name), sym(&output, "begin"), sym(&output, "end"))
                    });
                    assert_data_snapshot(snapshots, format_args!("{elf32} {partial} {name} {kind} {body}"), |o| {
                        o.0.iter_mut().for_each(|s| unwritable(&mut s.3))
                    });
                }
            }
        }
    }
}

#[test]
fn nonallocated_notes_preserve_script_data_and_metadata() {
    let Some(mut t) = TestDir::x86_64() else { return };
    for elf32 in [false, true] {
        let object = t.obj("nonallocated-note.s", START, x86_flags(elf32));
        for partial in [false, true] {
            for (name, args, align) in [
                (".note.gnu.build-id", &["--build-id=0x112233"][..], 4u64),
                (".note.package", &["--package-metadata={}"][..], 4),
                (".note.gnu.property", &["-z", "ibt"][..], if elf32 { 4 } else { 8 }),
                (".note.android.memtag", &["--android-memtag-mode=sync"][..], 4),
            ] {
                let reference = t.path("nonallocated-note-reference.out");
                let mut command = bald_ld();
                command.args(partial.then_some("-r"));
                command.args(x86_emulation(elf32));
                command.args(args).arg(&object).arg("-o").arg(&reference).checked_output();
                let reference = repeated_section_snapshots(&reference, name);
                let payload = reference[0].5.concat();
                let length = reference[0].2;
                for own in [false, true] {
                    let host = if own { name } else { ".host" };
                    for kind in ["INFO", "COPY", "DSECT"] {
                        for prefix in [false, true] {
                            let before = if prefix { "LONG(0x12345678);" } else { "" };
                            let script = t.write("nonallocated-note.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 ({kind}) : {{ {before} begin = .; *({name}) end = .; LONG(0x87654321); }} .tail 0xa000 : {{ BYTE(0x5a); }} }}"
                                ));
                            let mut command = bald_ld();
                            command.args(partial.then_some("-r"));
                            command.args(x86_emulation(elf32));
                            let output = script_output(command.args(args), &script, &[&object]);
                            let observed = repeated_section_snapshots(&output, host);
                            let prefix_size = if prefix { 4 } else { 0 };
                            let start = ((0x9001 + prefix_size + align - 1) & !(align - 1)) - 0x9001;
                            let expected = format!(
                                "{}{}{}21436587",
                                if prefix { "78563412" } else { "" },
                                "00".repeat((start - prefix_size) as usize),
                                payload
                            );
                            assert_eq!(
                                observed[0].5.concat(),
                                expected,
                                "{elf32} {partial} {name} {own} {kind} {prefix}"
                            );
                            assert_eq!(observed[0].2, start + length + 4);
                            assert!(!observed[0].3.contains('A'));
                            assert_eq!(sym(&output, "end") - sym(&output, "begin"), start - prefix_size + length);
                            if !own {
                                assert!(repeated_section_snapshots(&output, name).is_empty());
                            }
                            if !partial {
                                let headers = readelf_ok(&["-lW"], &output);
                                assert!(
                                    !headers.lines().any(|line| line.trim_start().starts_with("GNU_PROPERTY")
                                        || line.trim_start().starts_with("NOTE ")),
                                    "{headers}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn nonallocated_allocated_inputs_advance_following_sections() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("typed-counter.s", ".text\n.globl _start\n_start: ret\n.section .payload,\"a\"\n.byte 1,2,3\n.section .note.sample,\"a\",@note\n.long 4,4,1\n.asciz \"GNU\"\n.long 1234\n.section .init_array,\"aw\",@init_array\n.long 0\n.comm shared_common,8,8\n.section .debug_info,\"\"\n.byte 4,5,6\n", x86_flags(elf32));
        for partial in [false, true] {
            for kind in ["INFO", "COPY", "DSECT", "OVERLAY"] {
                for input in [".payload", ".note.sample", ".init_array", ".debug_info", "COMMON"] {
                    for (before, after) in [("", ""), ("BYTE(0xee);", ""), ("", "BYTE(0xee);")] {
                        for commit in [false, true] {
                            let script = t.write("typed-counter.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .host 0x9001 ({kind}) : {{ {before} begin = .; *({input}) end = .; {after} }} {} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.payload .note.sample .init_array .debug_info COMMON) }} }}",
                                    if commit { "observed = ABSOLUTE(.);" } else { "" }
                                ));
                            let [expected, observed] = linker_snapshots(ld, |linker| {
                                let mut command = script_command(linker, false, partial);
                                if partial && input == "COMMON" {
                                    command.arg("-d");
                                }
                                command.args(x86_emulation(elf32));
                                let output = script_output(&mut command, &script, &[&object]);
                                with_tail(
                                    &output,
                                    repeated_section_snapshots(&output, ".host"),
                                    ["begin", "end", "tail"],
                                )
                            });
                            assert_eq!(
                                observed, expected,
                                "{elf32} {partial} {kind} {input} {before} {after} {commit}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn ordinary_typed_inputs_obey_script_section_kinds() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("data-types.s", ".text\n.globl _start\n_start: ret\n.section .note.sample,\"a\",@note\n.long 4,4,1\n.asciz \"GNU\"\n.long 1234\n.section .init_array,\"aw\",@init_array\n.long 0\n.section .fini_array,\"aw\",@fini_array\n.long 0\n.section .preinit_array,\"aw\",@preinit_array\n.long 0\n", x86_flags(elf32));
        for partial in [false, true] {
            for input in [".note.sample", ".init_array", ".fini_array", ".preinit_array"] {
                for host in [".host", ".note.host", ".init_array", ".fini_array"] {
                    for kind in ["", "(INFO)", "(COPY)", "(NOLOAD)"] {
                        for (before, after) in [("", ""), ("BYTE(0xee);", ""), ("", "BYTE(0xee);")] {
                            let script = t.write("data-types.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9000 {kind} : {{ {before} begin = .; *({input}) end = .; {after} }} /DISCARD/ : {{ *(.note.sample .init_array .fini_array .preinit_array) }} }}"
                                ));
                            let [expected, observed] = x86_snapshots(ld, &script, &object, elf32, partial, |output| {
                                repeated_section_snapshots(&output, host)
                            });
                            assert_eq!(observed, expected, "{elf32} {partial} {input} {host} {kind} {before} {after}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn attribute_section_kinds_preserve_types_and_following_addresses() {
    skip_unless!(x86_64_host());
    let Some(t) = attributes_fixture() else { return };
    for elf32 in [false, true] {
        let object = assemble_attributes(&t, "attribute-kinds", RISCV_START_SPACED, elf32);
        for partial in [false, true] {
            let (payload, length) = reference_attributes(&t, "attribute-kinds-reference.out", &object, partial);
            for own in [false, true] {
                let host = if own { ".riscv.attributes" } else { ".attrs" };
                for kind in ["", "(INFO)", "(COPY)", "(DSECT)", "(OVERLAY)", "(NOLOAD)"] {
                    for (before, prefix, bytes) in [
                        ("", 0, ""),
                        ("BYTE(0xee);", 1, "ee"),
                        (". += 3;", 3, "000000"),
                        (". += SIZEOF(.text);", 4, "00000000"),
                        (". += 0;", 0, ""),
                    ] {
                        let script = t.write("attribute-kinds.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 {kind} : {{ {before} begin = .; *(.riscv.attributes) end = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); }}"
                            ));
                        let [expected, observed] = attribute_snapshots(
                            &script,
                            &object,
                            elf32,
                            partial,
                            host,
                            ["begin", "end", "tail"],
                            |candidate, section| {
                                if candidate {
                                    assert_eq!(section[0].2, length + prefix);
                                    let contents = expected_payload(&section[0], kind, || format!("{bytes}{payload}"));
                                    assert_eq!(
                                        section[0].5.concat(),
                                        contents,
                                        "{elf32} {partial} {own} {kind} {before}"
                                    );
                                }
                                // GNU truncates own-name attribute payloads with data/padding.
                                if own && prefix != 0 {
                                    section[0].2 = 0;
                                    section[0].5.clear();
                                }
                            },
                        );
                        assert_eq!(observed, expected, "{elf32} {partial} {own} {kind} {before}");
                    }
                }
            }
        }
    }
}

#[test]
fn readonly_noload_blocks_do_not_capture_writable_orphans() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("readonly-noload.s", ".text\n.globl _start\n_start: ret\n.section .payload,\"a\"\n.byte 1,2,3\n.section .instructions,\"ax\"\n.byte 0x90,0x90,0x90\n.section .writable,\"aw\"\n.byte 4,5,6\n.section .note.sample,\"a\",@note\n.long 4,4,1\n.asciz \"GNU\"\n.long 1234\n.section .tailw,\"aw\"\n.byte 7\n", x86_flags(elf32));
        for partial in [false, true] {
            for input in [".payload", ".instructions", ".writable", ".note.sample"] {
                for own in [false, true] {
                    let host = if own { input } else { ".host" };
                    for prefix in ["", "BYTE(0xee);", ". += 3;"] {
                        for writable_tail in [false, true] {
                            // A writable input makes the tail writable.
                            let marker = if writable_tail { "*(.tailw)" } else { "" };
                            let script = t.write("readonly-noload.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 (NOLOAD) : {{ {prefix} begin = .; *({input}) end = .; }} .tail : {{ {marker} BYTE(0x5a); }} /DISCARD/ : {{ *(.payload .instructions .writable .note.sample .tailw) }} }}"
                                ));
                            let [expected, observed] = x86_snapshots(ld, &script, &object, elf32, partial, |output| {
                                with_tail(&output, repeated_section_snapshots(&output, host), ["begin", "end"])
                            });
                            assert_eq!(observed, expected, "{elf32} {partial} {input} {own} {prefix} {writable_tail}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn attribute_hosts_preserve_ordinary_input_permissions() {
    skip_unless!(x86_64_host());
    let Some(t) = attributes_fixture() else { return };
    for elf32 in [false, true] {
        let object = assemble_attributes(
            &t,
            "mixed-attributes",
            ".attribute stack_align,16\n.text\n.globl _start\n_start: ret\n.section .ro_payload,\"a\"\n.byte 1,2,3\n.section .rw_payload,\"aw\"\n.byte 1,2,3\n.section .debug_payload,\"\"\n.byte 1,2,3\n",
            elf32,
        );
        for partial in [false, true] {
            let (payload, length) = reference_attributes(&t, "mixed-attributes-reference.out", &object, partial);
            for own in [false, true] {
                let host = if own { ".riscv.attributes" } else { ".attrs" };
                for input in [".ro_payload", ".rw_payload", ".debug_payload"] {
                    for kind in ["", "(INFO)", "(COPY)", "(NOLOAD)"] {
                        for first in [false, true] {
                            let body = if first {
                                format!("*({input}) middle = .; *(.riscv.attributes)")
                            } else {
                                format!("*(.riscv.attributes) middle = .; *({input})")
                            };
                            let script = t.write("mixed-attributes.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 {kind} : {{ begin = .; {body} end = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.ro_payload .rw_payload .debug_payload) }} }}"
                                ));
                            let [expected, observed] = attribute_snapshots(
                                &script,
                                &object,
                                elf32,
                                partial,
                                host,
                                ["begin", "middle", "end", "tail"],
                                |candidate, sections| {
                                    if candidate {
                                        assert_eq!(sections[0].2, length + 3);
                                        let bytes = expected_payload(&sections[0], kind, || {
                                            if first { format!("010203{payload}") } else { format!("{payload}010203") }
                                        });
                                        assert_eq!(
                                            sections[0].5.concat(),
                                            bytes,
                                            "{elf32} {partial} {own} {input} {kind} {first}"
                                        );
                                    }
                                    // GNU overwrites/truncates mixed own-name attribute contents.
                                    if own {
                                        sections[0].2 = 0;
                                        sections[0].5.clear();
                                    }
                                },
                            );
                            assert_eq!(observed, expected, "{elf32} {partial} {own} {input} {kind} {first}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn rebuilt_notes_honor_subalignment() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        for property in [false, true] {
            let name = if property { ".note.gnu.property" } else { ".note.gnu.build-id" };
            let source = format!("{START}{}", property_note(elf32, property));
            let object = t.obj("subalign-notes.s", &source, x86_flags(elf32));
            let args: &[&str] = if property { &[] } else { &["--build-id=0x01020304"] };
            let reference = t.path("subalign-notes-reference.out");
            let mut command = bald_ld();
            command.args(x86_emulation(elf32));
            command.args(args).arg(&object).arg("-o").arg(&reference).checked_output();
            let reference = repeated_section_snapshots(&reference, name);
            let payload = reference[0].5.concat();
            let length = reference[0].2;
            for partial in [false, true] {
                for own in [false, true] {
                    let host = if own { name } else { ".host" };
                    for subalign in [1u64, 4, 16] {
                        for kind in ["", "(INFO)", "(COPY)", "(NOLOAD)"] {
                            for (prefix, prefix_size, bytes) in
                                [("", 0, ""), ("BYTE(0xee);", 1, "ee"), (". += 3;", 3, "000000")]
                            {
                                let script = t.write("subalign-notes.ld", format!(
                                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 {kind} : SUBALIGN({subalign}) {{ {prefix} begin = .; *({name}) end = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); }}"
                                    ));
                                let [expected, observed] =
                                    linker_cases(ld, [false, true]).map(|(candidate, linker)| {
                                        let output = script_output(
                                            script_command(linker, elf32, partial).args(args),
                                            &script,
                                            &[&object],
                                        );
                                        let sections = repeated_section_snapshots(&output, host);
                                        if candidate {
                                            let start = (0x9001u64 + prefix_size).next_multiple_of(subalign) - 0x9001;
                                            assert_eq!(
                                                sections[0].2,
                                                start + length,
                                                "{elf32} {property} {partial} {own} {subalign} {kind} {prefix}"
                                            );
                                            let expected_bytes = expected_payload(&sections[0], kind, || {
                                                format!(
                                                    "{bytes}{}{payload}",
                                                    "00".repeat((start - prefix_size) as usize)
                                                )
                                            });
                                            assert_eq!(sections[0].5.concat(), expected_bytes);
                                        }
                                        let mut tail = repeated_section_snapshots(&output, ".tail");
                                        if candidate {
                                            assert_eq!(tail[0].5.concat(), "5a");
                                        }
                                        // GNU's partial build-id writer can overwrite NOLOAD's successor.
                                        if partial && !property && kind == "(NOLOAD)" {
                                            tail[0].5.clear();
                                        }
                                        (sections, tail, ["begin", "end", "tail"].map(|name| sym(&output, name)))
                                    });
                                assert_eq!(
                                    observed, expected,
                                    "{elf32} {property} {partial} {own} {subalign} {kind} {prefix}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn rebuilt_attributes_distinguish_subalignment_from_script_storage() {
    let Some(t) = attributes_fixture() else { return };
    for elf32 in [false, true] {
        let object = assemble_attributes(&t, "subalign-attributes", RISCV_START, elf32);
        for partial in [false, true] {
            let (payload, length) = reference_attributes(&t, "subalign-attributes-reference.out", &object, partial);
            for own in [false, true] {
                let host = if own { ".riscv.attributes" } else { ".host" };
                for subalign in [1u64, 4, 16] {
                    for kind in ["", "(INFO)", "(NOLOAD)"] {
                        for (prefix, prefix_size, bytes) in [
                            ("", 0, ""),
                            ("BYTE(0xee);", 1, "ee"),
                            (". += 3;", 3, "000000"),
                            (". = ALIGN(16);", 15, "000000000000000000000000000000"),
                        ] {
                            let script = t.write("subalign-attributes.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 {kind} : SUBALIGN({subalign}) {{ {prefix} begin = .; *(.riscv.attributes) end = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); }}"
                                ));
                            let [expected, observed] = attribute_snapshots(
                                &script,
                                &object,
                                elf32,
                                partial,
                                host,
                                ["begin", "end", "tail"],
                                |candidate, sections| {
                                    let start = (0x9001u64 + prefix_size).next_multiple_of(subalign) - 0x9001;
                                    if candidate {
                                        assert_eq!(
                                            sections[0].2,
                                            start + length,
                                            "{elf32} {partial} {own} {subalign} {kind} {prefix}"
                                        );
                                        let bytes = expected_payload(&sections[0], kind, || {
                                            format!("{bytes}{}{payload}", "00".repeat((start - prefix_size) as usize))
                                        });
                                        assert_eq!(
                                            sections[0].5.concat(),
                                            bytes,
                                            "{elf32} {partial} {own} {subalign} {kind} {prefix}"
                                        );
                                    }
                                    // GNU rebuilds own-name attributes at zero and truncates padding.
                                    if own && start != 0 {
                                        sections[0].2 = 0;
                                        sections[0].5.clear();
                                    }
                                },
                            );
                            assert_eq!(observed, expected, "{elf32} {partial} {own} {subalign} {kind} {prefix}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn generated_note_hosts_anchor_note_orphans_before_header_typing() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        for property in [false, true] {
            let metadata = if property { ".note.gnu.property" } else { ".note.gnu.build-id" };
            let mut source = format!("{START}{}", property_note(elf32, property));
            source += ".section .note.sample,\"a\",@note\n.balign 4\n.long 4,4,7\n.asciz \"GNU\"\n.long 0x1234\n";
            let object = t.obj("metadata-orphan.s", &source, x86_flags(elf32));
            let args: &[&str] = if property { &[] } else { &["--build-id=0x01020304"] };
            for partial in [false, true] {
                for own in [false, true] {
                    let host = if own { metadata } else { ".host" };
                    for kind in ["", "(INFO)", "(COPY)", "(NOLOAD)"] {
                        for (before, after) in [("", ""), ("BYTE(0xee);", ""), ("", "BYTE(0xee);")] {
                            let script = t.write("metadata-orphan.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} 0x9001 {kind} : {{ {before} begin = .; *({metadata}) end = .; {after} }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); }}"
                                ));
                            let [expected, observed] = linker_cases(ld, [false, true]).map(|(candidate, linker)| {
                                let output = script_output(
                                    script_command(linker, elf32, partial).args(args),
                                    &script,
                                    &[&object],
                                );
                                let mut orphan = repeated_section_snapshots(&output, ".note.sample");
                                let mut tail = repeated_section_snapshots(&output, ".tail");
                                if candidate {
                                    assert_eq!(orphan[0].5.concat(), "040000000400000007000000474e550034120000");
                                    assert_eq!(tail[0].5.concat(), "5a");
                                }
                                // GNU can overwrite neighboring bytes with a partial NOLOAD build-id.
                                if partial && !property && kind == "(NOLOAD)" {
                                    orphan[0].5.clear();
                                    tail[0].5.clear();
                                }
                                (
                                    repeated_section_snapshots(&output, host),
                                    orphan,
                                    tail,
                                    ["begin", "end", "tail"].map(|name| sym(&output, name)),
                                )
                            });
                            assert_eq!(
                                observed, expected,
                                "{elf32} {property} {partial} {own} {kind} {before} {after}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn attribute_alignment_at_symbolic_addresses_preserves_section_order() {
    let Some(t) = attributes_fixture() else { return };
    for elf32 in [false, true] {
        let object = assemble_attributes(&t, "symbolic-attributes", RISCV_START, elf32);
        let (payload, length) = reference_attributes(&t, "symbolic-attributes-reference.out", &object, false);
        for partial in [false, true] {
            for own in [false, true] {
                let host = if own { ".riscv.attributes" } else { ".host" };
                for kind in ["", "(INFO)", "(NOLOAD)"] {
                    for address in [0x9000u64, 0x9001] {
                        for subalign in [1, 16] {
                            for declared in ["attraddr", "ALIGN(attraddr)", ". + attraddr - 0x8004"] {
                                let script = t.write("symbolic-attributes.ld", format!(
                                        "SECTIONS {{ attraddr = {address}; .text 0x8000 : {{ *(.text) }} {host} {declared} {kind} : SUBALIGN({subalign}) {{ begin = .; . = ALIGN(16); aligned = .; *(.riscv.attributes) end = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.data .bss) }} }}"
                                    ));
                                let [expected, observed] = attribute_snapshots(
                                    &script,
                                    &object,
                                    elf32,
                                    partial,
                                    host,
                                    ["attraddr", "begin", "aligned", "end", "tail"],
                                    |candidate, sections| {
                                        let prefix = address.next_multiple_of(16) - address;
                                        if candidate {
                                            assert_eq!(sections[0].2, prefix + length);
                                            let bytes = expected_payload(&sections[0], kind, || {
                                                format!("{}{payload}", "00".repeat(prefix as usize))
                                            });
                                            assert_eq!(sections[0].5.concat(), bytes);
                                        }
                                        // GNU truncates own-name attributes when alignment adds storage.
                                        if own && prefix != 0 {
                                            sections[0].2 = 0;
                                            sections[0].5.clear();
                                        }
                                    },
                                );
                                assert_eq!(
                                    observed, expected,
                                    "{elf32} {partial} {own} {kind} {address:#x} {subalign}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn explicit_script_addresses_keep_compatible_header_alignment() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        for natural in [8, 32] {
            let object = t.obj("address-alignment.s", &format!(".text\n.globl _start\n_start: ret\n.section .payload,\"a\",@progbits\n.balign {natural}\n.byte 1,2,3\n"), if elf32 {&["-m32"]} else {&[]});
            for partial in [false, true] {
                for subalign in [1, 16, 64] {
                    for address in ["0x9000", "0x9001", "base", "ALIGN(base)"] {
                        for kind in ["", "(NOLOAD)"] {
                            let script = t.write("address-alignment.ld", format!(
                                    "SECTIONS {{ base = 0x9000; .text 0x8000 : {{ *(.text) }} .host {address} {kind} : SUBALIGN({subalign}) {{ begin = .; *(.payload) end = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.data .bss) }} }}"
                                ));
                            let [expected, observed] = x86_snapshots(ld, &script, &object, elf32, partial, |output| {
                                with_tail(
                                    &output,
                                    repeated_section_snapshots(&output, ".host"),
                                    ["begin", "end", "tail"],
                                )
                            });
                            assert_eq!(observed, expected, "{elf32} {natural} {partial} {subalign} {address} {kind}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn rebuilt_notes_obey_wildcard_sort_modes() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let sorts = [
        "SORT_BY_NAME(.note.*)",
        "SORT_BY_ALIGNMENT(.note.*)",
        "REVERSE(.note.*)",
        "SORT_BY_ALIGNMENT(SORT_BY_NAME(.note.*))",
        "SORT_BY_NAME(SORT_BY_ALIGNMENT(.note.*))",
        "SORT_BY_INIT_PRIORITY(REVERSE(.note.*))",
    ];
    for elf32 in [false, true] {
        for property in [false, true] {
            let metadata = property_note(elf32, property);
            let generated = if property { ".note.gnu.property" } else { ".note.gnu.build-id" };
            for (aa, za, an, zn) in [
                (1, 6, ".note.a", ".note.z"),
                (2, 2, ".note.a", ".note.z"),
                (3, 3, ".note.a", ".note.z"),
                (2, 6, ".note.10", ".note.2"),
            ] {
                for reverse in [false, true] {
                    let a = format!(
                        ".section {an},\"a\",@note\n.p2align {aa}\n.globl anote\nanote: .long 4,4,77\n.asciz \"AAA\"\n.long 0xaaaa\n"
                    );
                    let z = format!(
                        ".section {zn},\"a\",@note\n.p2align {za}\n.globl znote\nznote: .long 4,4,88\n.asciz \"ZZZ\"\n.long 0xbbbb\n"
                    );
                    let source = if reverse {
                        format!(".text\n.globl _start\n_start: ret\n{z}{metadata}{a}")
                    } else {
                        format!(".text\n.globl _start\n_start: ret\n{a}{metadata}{z}")
                    };
                    let object = t.obj("sorted-notes.s", &source, x86_flags(elf32));
                    for partial in [false, true] {
                        for own in [false, true] {
                            let host = if own { generated } else { ".host" };
                            for sort in sorts {
                                for subalign in [1, 128] {
                                    for address in [0x9000, 0x9001] {
                                        let script = t.write("sorted-notes.ld", format!(
                                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} {address} : SUBALIGN({subalign}) {{ begin = .; *({sort}) end = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.data .bss) }} }}"
                                            ));
                                        let [expected, observed] =
                                            linker_cases(ld, ["gnu-sorted.out", "bald-sorted.out"]).map(
                                                |(name, linker)| {
                                                    let output = t.path(name);
                                                    let mut command = script_command(linker, elf32, partial);
                                                    command.args((!property).then_some("--build-id=0x01020304"));
                                                    run_script(&mut command, &script, &[&object], &output);
                                                    sorted_note_snapshot(
                                                        &output,
                                                        host,
                                                        ["begin", "end", "anote", "znote", "tail"],
                                                    )
                                                },
                                            );
                                        assert_eq!(
                                            observed, expected,
                                            "{elf32} {property} {aa} {za} {reverse} {partial} {own} {sort} {subalign} {address}"
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn metadata_hosts_retain_natural_alignment_and_body_boundaries() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        let object = t.obj("metadata-host-alignment.s", ".text\n.globl _start\n_start: ret\n.section .note.a,\"a\",@note\n.p2align 6\n.globl anote\nanote: .long 4,4,77\n.asciz \"AAA\"\n.long 0xaaaa\n", x86_flags(elf32));
        for partial in [false, true] {
            for own in [false, true] {
                let host = if own { ".note.gnu.build-id" } else { ".host" };
                for sort in [".note.*", "SORT_BY_ALIGNMENT(.note.*)", "REVERSE(.note.*)"] {
                    for subalign in [1, 4, 128] {
                        for address in [0x9000, 0x9001] {
                            for prefix in ["", "BYTE(0xa5);"] {
                                let script = t.write("metadata-host-alignment.ld", format!(
                                        "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {host} {address} : SUBALIGN({subalign}) {{ {prefix} begin = .; *({sort}) end = .; BYTE(0x7b); after = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.data .bss) }} }}"
                                    ));
                                let [expected, observed] = linker_cases(ld, ["gnu-aligned.out", "bald-aligned.out"])
                                    .map(|(name, linker)| {
                                        let output = t.path(name);
                                        run_script(
                                            &mut note_command(linker, elf32, partial),
                                            &script,
                                            &[&object],
                                            &output,
                                        );
                                        with_tail(
                                            &output,
                                            repeated_section_snapshots(&output, host),
                                            ["begin", "end", "after", "anote", "tail"],
                                        )
                                    });
                                assert_eq!(
                                    observed, expected,
                                    "{elf32} {partial} {own} {sort} {subalign} {address} {prefix}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn loaded_note_orphans_form_alignment_groups() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        for (first, second) in [(2, 6), (6, 2), (4, 4)] {
            for reverse in [false, true] {
                let note = |name: &str, symbol: &str, power: u32, kind: u32| {
                    format!(
                        ".section {name},\"a\",@note\n.p2align {power}\n.globl {symbol}\n{symbol}: .long 4,4,{kind}\n.asciz \"TAG\"\n.long {kind}\n"
                    )
                };
                let a = note(".orphan.note.a", "orphan_a", first, 71);
                let b = note(".orphan.note.b", "orphan_b", second, 72);
                let source = format!(
                    ".text\n.globl _start\n_start: ret\n.section .rodata.first,\"a\",@progbits\n.byte 0x11\n.section .interp.input,\"a\",@progbits\n.asciz \"/dummy\"\n{}{}{}{}\n.section .orphan.ro,\"a\",@progbits\n.globl orphan_ro\norphan_ro: .byte 0xa8\n.section .orphan.rw,\"aw\",@progbits\n.globl orphan_rw\norphan_rw: .byte 0xb9\n",
                    note(".note.kept.a", "kept_a", 2, 61),
                    note(".note.kept.b", "kept_b", 3, 62),
                    if reverse { &b } else { &a },
                    if reverse { &a } else { &b }
                );
                let object = t.obj("note-orphan-groups.s", &source, x86_flags(elf32));
                for partial in [false, true] {
                    for generated in [false, true] {
                        for prefix in ["", "BYTE(0xa5);"] {
                            for separated in [false, true] {
                                for interp in [false, true] {
                                    let interpreter = if interp {
                                        ".interp : { *(.interp.input) }"
                                    } else {
                                        "/DISCARD/ : { *(.interp.input) }"
                                    };
                                    let separator = if separated { ".between : { BYTE(0x6e); }" } else { "" };
                                    let generated_host = if generated {
                                        format!(".note.gnu.build-id : {{ {prefix} *(.note.gnu.build-id) }}")
                                    } else {
                                        String::new()
                                    };
                                    let script = t.write("note-orphan-groups.ld", format!(
                                            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {interpreter} .rodata : {{ *(.rodata.first) }} .keepa : {{ *(.note.kept.a) }} {separator} .keepb : {{ *(.note.kept.b) }} {generated_host} .tail : {{ BYTE(0x5a); }} /DISCARD/ : {{ *(.data .bss) }} }}"
                                        ));
                                    let [expected, observed] = linker_cases(
                                        ld,
                                        ["gnu-note-groups.out", "bald-note-groups.out"],
                                    )
                                    .map(|(name, linker)| {
                                        let output = t.path(name);
                                        let mut command = script_command(linker, elf32, partial);
                                        command.args(generated.then_some("--build-id=0x01020304"));
                                        run_script(&mut command, &script, &[&object], &output);
                                        let sections = [
                                            ".keepa",
                                            ".keepb",
                                            ".note.gnu.build-id",
                                            ".orphan.note.a",
                                            ".orphan.note.b",
                                            ".orphan.ro",
                                            ".orphan.rw",
                                            ".tail",
                                            ".between",
                                            ".interp",
                                        ]
                                        .map(|name| repeated_section_snapshots(&output, name));
                                        let values =
                                            ["kept_a", "kept_b", "orphan_a", "orphan_b", "orphan_ro", "orphan_rw"]
                                                .map(|name| sym(&output, name));
                                        (sections, values)
                                    });
                                    assert_eq!(
                                        observed, expected,
                                        "{elf32} {first} {second} {reverse} {partial} {generated} {prefix} {separated} {interp}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn reserved_section_names_do_not_create_phantom_backend_storage() {
    skip_unless!(x86_64_host());
    let Some(ld) = system_ld() else {
        return;
    };
    let names = [
        ".interp",
        ".got",
        ".got.plt",
        ".igot",
        ".igot.plt",
        ".plt",
        ".iplt",
        ".glink",
        ".dynamic",
        ".dynsym",
        ".dynstr",
        ".hash",
        ".gnu.hash",
        ".gnu.version",
        ".gnu.version_d",
        ".gnu.version_r",
        ".rela.dyn",
        ".rel.dyn",
        ".relr.dyn",
        ".rela.plt",
        ".rel.plt",
        ".rela.iplt",
        ".rel.iplt",
        ".eh_frame",
        ".eh_frame_hdr",
        ".note.gnu.build-id",
        ".note.gnu.property",
        ".note.package",
        ".note.android.memtag",
    ];
    let mut t = TestDir::new();
    for elf32 in [false, true] {
        for alignment in [1, 64] {
            let object = t.obj("reserved-storage.s", &format!(".text\n.globl _start\n_start: ret\n.section .payload,\"a\",@progbits\n.balign {alignment}\n.globl raw_begin\nraw_begin: .byte 0xa1,0xb2,0xc3\n"), x86_flags(elf32));
            for partial in [false, true] {
                for name in names {
                    for prefix in ["", "BYTE(0x5d);"] {
                        let script = t.write("reserved-storage.ld", format!(
                                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} {name} 0x9000 : {{ {prefix} begin = .; *(.payload) end = .; BYTE(0x7b); }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.data .bss) }} }}"
                            ));
                        let [expected, observed] =
                            linker_cases(ld, ["gnu-reserved.out", "bald-reserved.out"]).map(|(output_name, linker)| {
                                let output = t.path(output_name);
                                run_script(&mut script_command(linker, elf32, partial), &script, &[&object], &output);
                                // GNU assigns ABI-specific header types/flags to some reserved
                                // names even without a generated table. Check the requested
                                // storage and symbol boundaries independently of those defaults.
                                let storage: Vec<_> = repeated_section_snapshots(&output, name)
                                    .into_iter()
                                    .map(|(_, address, size, _, _, bytes)| (address, size, bytes))
                                    .collect();
                                (
                                    storage,
                                    repeated_section_snapshots(&output, ".tail"),
                                    ["begin", "end", "raw_begin", "tail"].map(|name| sym(&output, name)),
                                )
                            });
                        assert_eq!(observed, expected, "{elf32} {alignment} {partial} {name} {prefix}");
                    }
                }
            }
        }
    }
}

#[test]
fn rebuilt_input_sorts_preserve_merged_blocks_and_scope_boundaries() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    for elf32 in [false, true] {
        for reverse in [false, true] {
            let a = ".section .note.str.a,\"aMS\",@progbits,1\n.asciz \"long-word\"\n";
            let b = ".section .note.str.b,\"aMS\",@progbits,1\n.asciz \"word\"\n";
            let source = format!(
                ".text\n.globl _start\n_start: ret\n{}{}",
                if reverse { b } else { a },
                if reverse { a } else { b }
            );
            let object = t.obj("sorted-merged.s", &source, x86_flags(elf32));
            for partial in [false, true] {
                for own in [false, true] {
                    let host = if own { ".note.gnu.build-id" } else { ".host" };
                    for sort in [
                        ".note.*",
                        "SORT_BY_ALIGNMENT(.note.*)",
                        "REVERSE(.note.*)",
                        "SORT_BY_NAME(SORT_BY_ALIGNMENT(.note.*))",
                    ] {
                        for subalign in [1, 4, 16] {
                            let script = t.write("sorted-merged.ld", format!(
                                    "SECTIONS {{ .text 0x8000 : {{ *(.text) }} /DISCARD/ : {{ *(.data .bss) }} {host} 0x9000 : SUBALIGN({subalign}) {{ BYTE(0x5d); begin = .; *({sort}) end = .; BYTE(0x7b); after = .; }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); }}"
                                ));
                            let [expected, observed] = linker_cases(
                                ld,
                                ["gnu-merged-sort.out", "bald-merged-sort.out"],
                            )
                            .map(|(name, linker)| {
                                let output = t.path(name);
                                run_script(&mut note_command(linker, elf32, partial), &script, &[&object], &output);
                                with_tail(
                                    &output,
                                    repeated_section_snapshots(&output, host),
                                    ["begin", "end", "after", "tail"],
                                )
                            });
                            assert_eq!(observed, expected, "{elf32} {reverse} {partial} {own} {sort} {subalign}");
                        }
                    }
                }
            }
        }
    }
}

// One test per ELF class and file name: each checks thousands of links
// against GNU ld, too many for one test to finish soon.
#[test]
fn file_sort_uses_archive_provenance_instead_of_parentheses_elf64_name0() {
    file_sort_uses_archive_provenance_instead_of_parentheses(false, 0);
}
#[test]
fn file_sort_uses_archive_provenance_instead_of_parentheses_elf64_name1() {
    file_sort_uses_archive_provenance_instead_of_parentheses(false, 1);
}
#[test]
fn file_sort_uses_archive_provenance_instead_of_parentheses_elf64_name2() {
    file_sort_uses_archive_provenance_instead_of_parentheses(false, 2);
}
#[test]
fn file_sort_uses_archive_provenance_instead_of_parentheses_elf32_name0() {
    file_sort_uses_archive_provenance_instead_of_parentheses(true, 0);
}
#[test]
fn file_sort_uses_archive_provenance_instead_of_parentheses_elf32_name1() {
    file_sort_uses_archive_provenance_instead_of_parentheses(true, 1);
}
#[test]
fn file_sort_uses_archive_provenance_instead_of_parentheses_elf32_name2() {
    file_sort_uses_archive_provenance_instead_of_parentheses(true, 2);
}

fn file_sort_uses_archive_provenance_instead_of_parentheses(elf32: bool, case: usize) {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let names = [("a(z)", "a!"), ("p(z)/leaf", "p!/leaf"), ("α(z)", "α!")];
    let sorts = [
        "SORT(*)(.note.*)",
        "REVERSE(SORT(*))(.note.*)",
        "SORT(*)(SORT_BY_NAME(.note.*))",
        "SORT(*)(SORT_BY_ALIGNMENT(.note.*))",
        "SORT(*)(REVERSE(.note.*))",
        "REVERSE(SORT(*))(SORT_BY_ALIGNMENT(.note.*))",
    ];
    let (left, right) = names[case];
    let mut objects = Vec::new();
    for (index, (name, power, value)) in [("left_note", 2, 0x22), ("right_note", 6, 0x11)].iter().enumerate() {
        let unique = if index == 0 && case != 1 { format!(".type {name},@gnu_unique_object\n") } else { String::new() };
        let object = t.obj(
            &format!("file-origin-{elf32}-{case}-{index}.s"),
            &format!(
                ".section .note.payload.{name},\"a\",@note\n.p2align {power}\n.globl {name}\n{unique}{name}: .long 4,4,77\n.asciz \"TAG\"\n.long {value}\n"
            ),
            x86_flags(elf32),
        );
        let path = t.path(&format!("origin-{elf32}-{case}/objects/{}", if index == 0 { left } else { right }));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::copy(object, &path).unwrap();
        objects.push(path);
    }
    for mode in ["objects", "start-lib", "archive", "whole", "thin", "thin-whole"] {
        let inputs: Vec<_> = if matches!(mode, "objects" | "start-lib") {
            objects.clone()
        } else {
            objects
                .iter()
                .enumerate()
                .map(|(index, object)| {
                    let archive =
                        t.path(&format!("origin-{elf32}-{case}/{mode}/{}", if index == 0 { left } else { right }));
                    std::fs::create_dir_all(archive.parent().unwrap()).unwrap();
                    Command::new("ar")
                        .arg(if mode.starts_with("thin") { "rcsT" } else { "rcs" })
                        .arg(&archive)
                        .arg(object)
                        .checked_output();
                    archive
                })
                .collect()
        };
        for partial in [false, true] {
            for generated in [false, true] {
                for own in [false, true] {
                    for subalign in [1, 128] {
                        for sort in sorts {
                            let host = if own { ".note.gnu.build-id" } else { ".host" };
                            let script = t.write("file-origin.ld", format!(
                                    "SECTIONS {{ {host} 0x9001 : SUBALIGN({subalign}) {{ begin = .; {sort} end = .; BYTE(0x7b); }} .tail : {{ BYTE(0x5a); }} tail = ADDR(.tail); /DISCARD/ : {{ *(.text .data .bss) }} }}"
                                ));
                            let [expected, observed] = [true, false].map(|gnu| {
                                let output = t.path(if gnu { "file-origin-gnu" } else { "file-origin-bald" });
                                let mut command = if gnu { Command::new(ld) } else { bald_ld() };
                                command.args(x86_emulation(elf32));
                                command.args(partial.then_some("-r"));
                                command.args(generated.then_some("--build-id=0x01020304"));
                                command.args(["--undefined=left_note", "--undefined=right_note"]);
                                if mode.ends_with("whole") {
                                    command.arg("--whole-archive");
                                }
                                // GNU bfd has no start-lib option. With both roots required,
                                // eagerly naming the same objects gives the reference layout.
                                if mode == "start-lib" && !gnu {
                                    command.arg("--start-lib");
                                }
                                command.args(&inputs);
                                if mode == "start-lib" && !gnu {
                                    command.arg("--end-lib");
                                }
                                if mode.ends_with("whole") {
                                    command.arg("--no-whole-archive");
                                }
                                command.arg("-T").arg(&script).arg("-o").arg(&output).checked_output();
                                (
                                    sorted_note_snapshot(
                                        &output,
                                        host,
                                        ["begin", "end", "left_note", "right_note", "tail"],
                                    ),
                                    std::fs::read(&output).unwrap()[7],
                                )
                            });
                            assert_eq!(
                                observed, expected,
                                "{elf32} {case} {mode} {partial} {generated} {own} {subalign} {sort}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn virtual_common_blocks_keep_the_merged_property_note() {
    skip_unless!(x86_64_host());
    // `*(.bss COMMON)` places each file's COMMON after its own .bss, through
    // a virtual block per owning file. Those blocks carry no notes and must
    // not count as objects lacking the IBT/SHSTK property, as GNU ld keeps it.
    const PROPERTY: &str = ".section .note.gnu.property,\"a\"\n.p2align 3\n.long 4, 16, 5\n\
        .asciz \"GNU\"\n.long 0xc0000002, 4, 3\n.p2align 3\n";
    let mut t = TestDir::new();
    t.add_source("a.s", &format!(".text\n.globl _start\n_start: ret\n.bss\n.zero 8\n.comm ca,8,8\n{PROPERTY}"));
    t.add_source("b.s", &format!(".text\nret\n.bss\n.zero 4\n.comm cb,16,8\n{PROPERTY}"));
    let script = "SECTIONS { .text 0x400000 : { *(.text) } .bss : { *(.bss COMMON) } }";
    let out = link_ok(&t, "property", script, &[]);
    let secs = section_table(&out);
    assert!(secs.iter().any(|(name, ..)| name == ".note.gnu.property"), "{secs:?}");
    if let Some(ld) = system_ld() {
        let gnu = t.path("property-gnu");
        let script = t.write("property-gnu.ld", script);
        Command::new(ld)
            .arg("-T")
            .arg(&script)
            .args([t.path("a.o"), t.path("b.o")])
            .arg("-o")
            .arg(&gnu)
            .checked_output();
        let gnu_secs = section_table(&gnu);
        assert!(gnu_secs.iter().any(|(name, ..)| name == ".note.gnu.property"));
        for symbol in ["ca", "cb"] {
            assert_eq!(symbol_value(&out, symbol), symbol_value(&gnu, symbol), "{symbol}");
        }
    }
}

/// Capture the reference result before bald rewrites the same output path.
fn linker_snapshots<T>(ld: &str, snapshot: impl FnMut(PathBuf) -> T) -> [T; 2] {
    [PathBuf::from(ld), bald_bfd_executable()].map(snapshot)
}

/// Pair the reference linker and Bald with their respective fixture inputs.
fn linker_cases<T>(ld: &str, [reference, bald]: [T; 2]) -> [(T, PathBuf); 2] {
    [(reference, PathBuf::from(ld)), (bald, bald_bfd_executable())]
}

fn run_script<P: AsRef<std::ffi::OsStr>>(command: &mut Command, script: &Path, inputs: &[P], output: &Path) {
    command.arg("-T").arg(script).args(inputs).arg("-o").arg(output).checked_output();
}

/// Most comparisons intentionally reuse `name.out` for both links of `name.ld`.
fn script_output<P: AsRef<std::ffi::OsStr>>(command: &mut Command, script: &Path, inputs: &[P]) -> PathBuf {
    let output = script.with_extension("out");
    run_script(command, script, inputs, &output);
    output
}

fn script_snapshots<T>(
    ld: &str,
    script: &Path,
    object: &Path,
    args: &[&str],
    mut snapshot: impl FnMut(PathBuf) -> T,
) -> [T; 2] {
    linker_snapshots(ld, |linker| snapshot(script_output(Command::new(linker).args(args), script, &[object])))
}

fn x86_snapshots<T>(
    ld: &str,
    script: &Path,
    object: &Path,
    elf32: bool,
    partial: bool,
    mut snapshot: impl FnMut(PathBuf) -> T,
) -> [T; 2] {
    linker_snapshots(ld, |linker| {
        snapshot(script_output(&mut script_command(linker, elf32, partial), script, &[object]))
    })
}

fn attributes_fixture() -> Option<TestDir> {
    Command::new("riscv64-linux-gnu-as").arg("--version").output().ok()?;
    Some(TestDir::new())
}

fn reference_attributes(t: &TestDir, name: &str, object: &Path, partial: bool) -> (String, u64) {
    let output = t.path(name);
    let mut command = bald_ld();
    command.args(partial.then_some("-r"));
    command.input_output(object, &output).checked_output();
    let reference = repeated_section_snapshots(&output, ".riscv.attributes");
    (reference[0].5.concat(), reference[0].2)
}

const START: &str = ".text\n.globl _start\n_start: ret\n";

fn property_note(elf32: bool, property: bool) -> String {
    if property {
        format!(
            ".section .note.gnu.property,\"a\",@note\n.balign {}\n.long 4,{},5\n.asciz \"GNU\"\n.long 0xc0000002,4,3\n{}",
            if elf32 { 4 } else { 8 },
            if elf32 { 12 } else { 16 },
            if elf32 { "" } else { ".long 0\n" }
        )
    } else {
        String::new()
    }
}

fn note_command(linker: PathBuf, elf32: bool, partial: bool) -> Command {
    let mut command = script_command(linker, elf32, partial);
    command.arg("--build-id=0x01020304");
    command
}

fn x86_flags(elf32: bool) -> &'static [&'static str] {
    if elf32 { &["-m32"] } else { &[] }
}

fn x86_emulation(elf32: bool) -> &'static [&'static str] {
    if elf32 { &["-m", "elf_i386"] } else { &[] }
}

fn script_command(linker: PathBuf, elf32: bool, partial: bool) -> Command {
    let mut command = Command::new(linker);
    command.args(x86_emulation(elf32));
    command.args(partial.then_some("-r"));
    command
}

/// After checking the section length, distinguish absent file bytes from zero-filled storage.
fn expected_payload(section: &SectionSnapshot, kind: &str, bytes: impl FnOnce() -> String) -> String {
    if section.0 == "NOBITS" {
        String::new()
    } else if kind == "(NOLOAD)" {
        "00".repeat(section.2 as usize)
    } else {
        bytes()
    }
}

type TailSnapshot<const N: usize> = (Vec<SectionSnapshot>, Vec<SectionSnapshot>, [u64; N]);

fn with_tail<const N: usize>(path: &Path, sections: Vec<SectionSnapshot>, names: [&str; N]) -> TailSnapshot<N> {
    (sections, repeated_section_snapshots(path, ".tail"), names.map(|name| sym(path, name)))
}

fn attribute_snapshots<const N: usize>(
    script: &Path,
    object: &Path,
    elf32: bool,
    partial: bool,
    host: &str,
    names: [&str; N],
    mut inspect: impl FnMut(bool, &mut [SectionSnapshot]),
) -> [TailSnapshot<N>; 2] {
    linker_cases("riscv64-linux-gnu-ld", [false, true]).map(|(candidate, linker)| {
        let mut command = Command::new(linker);
        // Only the reference linker needs explicit emulation for 32-bit RISC-V.
        if elf32 && !candidate {
            command.args(["-m", "elf32lriscv"]);
        }
        command.args(partial.then_some("-r"));
        let output = script_output(&mut command, script, &[object]);
        let mut sections = repeated_section_snapshots(&output, host);
        inspect(candidate, &mut sections);
        with_tail(&output, sections, names)
    })
}

const RISCV_START_SPACED: &str = ".attribute stack_align, 16\n.text\n.globl _start\n_start: ret\n";

const RISCV_START: &str = ".attribute stack_align,16\n.text\n.globl _start\n_start: ret\n";

fn assemble_attributes(t: &TestDir, name: &str, source: &str, elf32: bool) -> PathBuf {
    let source = t.write(&format!("{name}.s"), source);
    let object = t.path(&format!("{name}.o"));
    Command::new("riscv64-linux-gnu-as")
        .args(if elf32 { &["-march=rv32i", "-mabi=ilp32"][..] } else { &["-march=rv64i", "-mabi=lp64"][..] })
        .input_output(&source, &object)
        .checked_output();
    object
}

/// GNU ld makes a section containing only script data writable when
/// commands precede the data (PR 34024). Bald follows LLD and keeps it
/// read-only either way, so allow only the difference in `W` flags.
#[track_caller]
fn assert_data_snapshot<T: std::fmt::Debug + PartialEq>(
    [mut expected, observed]: [T; 2],
    context: std::fmt::Arguments<'_>,
    drop_write: impl FnOnce(&mut T),
) {
    if observed != expected {
        drop_write(&mut expected);
        assert_eq!(observed, expected, "{context}");
    }
}

fn unwritable(flags: &mut String) {
    flags.retain(|flag| flag != 'W');
}

fn section_hex_words(path: &Path, selector: &str) -> Vec<String> {
    readelf_ok(&["-x", selector], path)
        .lines()
        .filter(|line| line.trim_start().starts_with("0x"))
        .map(|line| {
            line.split_whitespace()
                .skip(1)
                .take_while(|word| word.len().is_multiple_of(2) && word.bytes().all(|b| b.is_ascii_hexdigit()))
                .collect()
        })
        .collect()
}

fn section_flags(exe: &Path, section: &str) -> String {
    let table = readelf_ok(&["-SW"], exe);
    let line = (table.lines())
        .find(|l| l.contains(&format!(" {section} ")))
        .unwrap_or_else(|| panic!("no section {section}:\n{table}"));
    let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    fields[6].to_string()
}

/// A body of nothing but data commands takes the flags BFD's special-section
/// table gives its name, as GNU ld's does: `.data : { QUAD(0) }` is writable
/// (a program incrementing it must not fault), `.text.x` executable, `.tdata`
/// TLS and x86-64's `.ldata` writable. Other names stay read-only, even after
/// an assignment (GNU ld then makes them writable, PR 34024; LLD does not).
#[test]
fn data_only_bodies_take_their_flags_from_their_names() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: incq counter(%rip)\n mov counter(%rip), %rdi\n\
         add $41, %rdi\n mov $60, %eax\n syscall\n",
    );
    let exe = link_ok(
        &t,
        "flags",
        "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) }\n\
         . = ALIGN(0x1000); counter = .; .data : { QUAD(0) }\n\
         .text.x : { QUAD(0) } .tdata : { QUAD(0) } .ldata : { QUAD(0) }\n\
         .lrodata : { QUAD(0) } .foo : { QUAD(0) } .bar : { x = .; QUAD(0) } }\n",
        &[],
    );
    let flags = [".data", ".text.x", ".tdata", ".foo", ".bar"].map(|name| section_flags(&exe, name));
    assert_eq!(flags, ["WA", "AX", "WAT", "A", "A"]);
    // x86-64's `.ldata` is writable too (ld also marks it large, `l`).
    assert!(section_flags(&exe, ".ldata").starts_with("WA"));
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42));
}

/// Inside a section `.` is relative to it, and so is `ALIGN(., n)`: from
/// .s at 0x1003, three bytes in, it moves to offset 16 (0x1013), where
/// `ALIGN(n)` would round the address. GNU ld's values.
#[test]
fn align_of_dot_in_a_section_aligns_the_offset() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".text\n.globl _start\n_start: ret\n");
    let exe = link_ok(
        &t,
        "align",
        "SECTIONS { . = 0x1000; .text : { *(.text) }\n\
         .s 0x1003 : { BYTE(1) BYTE(2) BYTE(3) . = ALIGN(., 16); x = .; BYTE(4) }\n\
         .t 0x2005 : { . = ALIGN(., 8); z = .; BYTE(1) } y = ALIGN(., 16); }\n",
        &[],
    );
    assert_eq!([sym(&exe, "x"), sym(&exe, "z"), sym(&exe, "y")], [0x1013, 0x2005, 0x2010]);
    let secs = section_table(&exe);
    assert!(secs.iter().any(|s| s.0 == ".s" && s.2 == 0x11), "{secs:?}");
}

/// A description named for a section the linker makes keeps it even when
/// none of its patterns match it: the dynamic relocations stay in
/// `.rela.dyn`, where the script put it, between `__rela_start` and
/// `__rela_end` (ld names them for their section, `.rela.data`, which the
/// body's patterns name), instead of becoming an orphan.
#[test]
fn linker_made_sections_stay_in_their_own_description() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad _start\n");
    let exe = link_ok(
        &t,
        "rela",
        "SECTIONS { . = SIZEOF_HEADERS;\n\
         .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) } .gnu.hash : { *(.gnu.hash) }\n\
         .rela.dyn : { __rela_start = .; *(.rela.text .rela.text.*)\n\
         *(.rela.data .rela.data.*) __rela_end = .; }\n\
         .text : { *(.text) } .dynamic : { *(.dynamic) } .data : { *(.data) } }\n",
        &["-pie"],
    );
    let secs = section_table(&exe);
    let index = |name: &str| secs.iter().position(|s| s.0 == name).unwrap();
    assert_eq!(index(".rela.dyn"), index(".gnu.hash") + 1, "{secs:?}");
    let rela = &secs[index(".rela.dyn")];
    assert_eq!(rela.2, 24, "{secs:?}");
    assert_eq!([sym(&exe, "__rela_start"), sym(&exe, "__rela_end")], [rela.1, rela.1 + 24]);
}

/// `DATA_SEGMENT_RELRO_END(24, .)` ends the RELRO region 24 bytes into what
/// follows (`.got.plt`'s reserved words): `.` stops 24 bytes short of the
/// page. Under `-z norelro` it is `.` itself and DATA_SEGMENT_ALIGN keeps
/// the page offset. GNU ld's addresses.
#[test]
fn relro_end_leaves_its_offset_and_norelro_ignores_it() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: ret\n.section .data.rel.ro,\"aw\"\n.quad 1\n\
         .data\n.quad 2\n",
    );
    let script = "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) }\n\
         . = DATA_SEGMENT_ALIGN(0x1000, 0x1000); .data.rel.ro : { *(.data.rel.ro) }\n\
         . = DATA_SEGMENT_RELRO_END(24, .); after = .;\n\
         .data : { *(.data) } . = DATA_SEGMENT_END(.); }\n";
    let addr = |exe: &Path, name: &str| {
        let secs = section_table(exe);
        secs.iter().find(|s| s.0 == name).unwrap().1
    };
    let relro = link_ok(&t, "relro", script, &["-z", "relro"]);
    assert_eq!(sym(&relro, "after"), 0x401fe8);
    assert_eq!(addr(&relro, ".data.rel.ro"), 0x401fe0);
    let norelro = link_ok(&t, "norelro", script, &["-z", "norelro"]);
    let (text, start) = (addr(&norelro, ".text"), addr(&norelro, ".data.rel.ro"));
    assert_eq!(start, (text + 1).next_multiple_of(0x1000) + ((text + 1) & 0xfff));
    assert_eq!(sym(&norelro, "after"), start + 8);
}

/// Without a DATA_SEGMENT_RELRO_END there is no RELRO region to wait for, so
/// even under the default `-z relro` DATA_SEGMENT_ALIGN keeps `.`'s page
/// offset, as in GNU ld 2.44: `x` is 0x200000 plus `.`'s offset, not 0x200000.
#[test]
fn data_segment_align_without_relro_end_keeps_the_page_offset() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".text\n.globl _start\n_start: ret\n.data\n.quad 2\n");
    let script = "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { *(.data) }\n\
         dot = .; x = DATA_SEGMENT_ALIGN(0x200000, 0x1000); }\n";
    for args in [&[][..], &["-z", "relro"], &["-z", "norelro"]] {
        let exe = link_ok(&t, "dsa", script, args);
        assert_eq!(sym(&exe, "x"), 0x200000 + (sym(&exe, "dot") & 0x1fffff), "{args:?}");
    }
}

/// GNU ld leaves a symbol assigned later from placement, or relative to a
/// section, undefined when an earlier divisor reads it, so only the final
/// value counts; a backward or absolute zero still fails, as in GNU ld 2.44.
#[test]
fn forward_placement_dependent_divisors_wait_for_layout() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".text\n.globl _start\n_start: ret\n.data\n.quad 2\n");
    let head = "SECTIONS { . = 0x10000; .text : { *(.text) }";
    for (name, body) in [
        ("fbody", "x = 0x100000 / d0; .data : { d0 = .; *(.data) } }"),
        ("ftop", "x = 0x100000 / d0; d0 = .; .data : { *(.data) } }"),
        ("frel", "x = 0x100000 / d0; .data : { d0 = 0; *(.data) } }"),
    ] {
        let exe = link_ok(&t, name, &format!("{head} {body}"), &[]);
        assert_eq!(sym(&exe, "x"), 0x100000 / sym(&exe, "d0"), "{name}");
    }
    for (name, body) in [
        ("bbody", ".data : { d0 = .; *(.data) } x = 0x100000 / d0; }"),
        ("fconst", "x = 0x100000 / d0; .data : { *(.data) } d0 = 0; }"),
        ("fabs", "x = 0x100000 / d0; .data : { d0 = ABSOLUTE(0); *(.data) } }"),
    ] {
        assert!(link_err(&t, name, &format!("{head} {body}"), &[]).contains("division by zero"), "{name}");
    }
}

/// `--wrap=foo` renames what a `--defsym` alias and a script expression
/// read, as it renames an undefined reference, in GNU ld and lld alike:
/// `foo` reads `__wrap_foo` and `__real_foo` reads `foo`. Assigned names
/// keep their spelling.
#[test]
fn wrap_renames_defsym_and_script_reads() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "w.s",
        ".text\n.globl _start\n_start: ret\n.globl foo\nfoo: ret\n\
         .globl __wrap_foo\n__wrap_foo: nop\nret\n",
    );
    let assigns = "s1 = foo; s2 = __real_foo; s3 = DEFINED(__real_foo) ? __real_foo : 1;";
    let input = t.write("input.ld", assigns);
    let defsyms = ["--wrap=foo", "--defsym=a1=foo", "--defsym=a2=__real_foo"];
    for (name, implicit) in [("as-t", false), ("as-input", true)] {
        let mut args = defsyms.to_vec();
        if implicit {
            args.push(input.to_str().unwrap());
        }
        let exe = if implicit { t.link_ok(&args) } else { link_ok(&t, name, assigns, &args) };
        let (foo, wrapper) = (sym(&exe, "foo"), sym(&exe, "__wrap_foo"));
        assert_ne!(foo, wrapper);
        for (symbol, want) in [("a1", wrapper), ("a2", foo), ("s1", wrapper), ("s2", foo)] {
            assert_eq!(sym(&exe, symbol), want, "{name}: {symbol}");
        }
        assert_eq!(sym(&exe, "s3"), foo, "{name}: s3");
    }
}

/// The later of `-T s.ld` and `--defsym` decides a name both assign, as
/// GNU ld and lld assign them in command-line order. A script's PROVIDE
/// never competes with a `--defsym`.
#[test]
fn later_of_script_and_defsym_assignment_wins() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", OBJECT);
    let assigns = "marker = 0x1000; PROVIDE(kept = 0x10);";
    let sections = format!("SECTIONS {{ .text : {{ *(.text) }} }}\n{assigns}");
    for (kind, script) in [("plain", assigns.to_string()), ("sections", sections)] {
        let script = t.write(&format!("{kind}.ld"), &script);
        let script = script.to_str().unwrap();
        // Each value, and whether it counts from `_start`.
        for (defsym, relative, value) in
            [("marker=0x2000", false, 0x2000), ("marker=_start", true, 0), ("marker=_start+1", true, 1)]
        {
            let after = t.link_ok(&["-T", script, "--defsym", defsym, "--defsym", "kept=7"]);
            let want = value + if relative { sym(&after, "_start") } else { 0 };
            assert_eq!(sym(&after, "marker"), want, "{kind}: -T then {defsym}");
            assert_eq!(sym(&after, "kept"), 7, "{kind}: -T then {defsym}");
            let before = t.link_ok(&["--defsym", defsym, "--defsym", "kept=7", "-T", script]);
            assert_eq!(sym(&before, "marker"), 0x1000, "{kind}: {defsym} then -T");
            assert_eq!(sym(&before, "kept"), 7, "{kind}: {defsym} then -T");
        }
        let both = ["--defsym=marker=2", "-T", script, "--defsym=marker=3"];
        assert_eq!(sym(&t.link_ok(&both), "marker"), 3, "{kind}: both sides");
    }
}

/// Without a `.dynamic` in the output, nothing defines `_DYNAMIC`: a
/// strong reference to it is undefined in a static executable, as in GNU
/// ld and lld, while a weak one stays zero for glibc's static startup.
#[test]
fn dynamic_is_undefined_without_a_dynamic_section() {
    skip_unless!(x86_64_host());
    let source = |weak: &str| format!("{weak}.text\n.globl _start\n_start: lea _DYNAMIC(%rip), %rax\nret\n");
    let mut strong = TestDir::new();
    strong.compile("s.s", &source(""), &[]);
    let (_, output) = strong.link(&["-static"]);
    assert!(!output.status.success(), "a strong _DYNAMIC links statically");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("_DYNAMIC"), "{stderr}");
    let pie = strong.link_ok(&["-pie"]);
    let dynamic = section_table(&pie).into_iter().find(|s| s.0 == ".dynamic");
    assert_eq!(sym(&pie, "_DYNAMIC"), dynamic.expect(".dynamic").1);
    let mut weak = TestDir::new();
    weak.compile("w.s", &source(".weak _DYNAMIC\n"), &[]);
    let exe = weak.link_ok(&["-static"]);
    assert_eq!(symbol_value(&exe, "_DYNAMIC").unwrap_or(0), 0);
}

#[test]
fn insert_groups_can_own_their_anchor() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.object("own-anchor.s", ".text\n.globl _start\n_start: ret\n.section .first,\"aw\"\n.byte 1\n.section .last,\"aw\"\n.byte 2\n.data\n.byte 3\n");
    for direction in ["BEFORE", "AFTER"] {
        let script = t.write("own-anchor.ld", format!(
                "SECTIONS {{ .first : {{ *(.first) }} .text : {{ *(.text) }} .last : {{ *(.last) }} }} INSERT {direction} .text;"
            ));
        let [expected, observed] = script_snapshots(ld, &script, &object, &[], |output| {
            let names: Vec<_> = section_table(&output)
                .into_iter()
                .filter(|section| [".first", ".text", ".last", ".data"].contains(&section.0.as_str()))
                .map(|section| section.0)
                .collect();
            names
        });
        assert_eq!(observed, expected, "{direction}");
    }
}

/// In an output section an unspaced `sym=.;` is one filename token to both
/// reference lexers: GNU ld 2.44 fails with "cannot find empty_start=.",
/// and LLD 23 links, matching no file and leaving the symbol undefined.
#[test]
fn unspaced_output_section_assignment_is_a_filename() {
    let Some(t) = object_fixture() else { return };
    let script = "SECTIONS { .text : { empty_start=.; *(.text) } }";
    let err = link_err(&t, "unspaced", script, &[]);
    assert!(err.contains("empty_start=."), "{err}");
    let spaced = link_ok(&t, "spaced", &script.replace('=', " = "), &[]);
    let text = section_table(&spaced).into_iter().find(|section| section.0 == ".text").unwrap();
    assert_eq!(sym(&spaced, "empty_start"), text.1);
    let path = t.write("lld.ld", script);
    let exe = t.path("lld-out");
    bald_ld().args(["-flavor", "gnu", "-T"]).input_output(&path, &exe).arg(t.path("a.o")).checked_output();
    assert_eq!(symbol_value(&exe, "empty_start"), None);
}

#[test]
fn adjacent_notes_share_a_header_before_address_replay() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("adjacent-notes.s", ".globl _start\n_start: ret\n.section .note.a,\"a\",@note\n.balign 4\n.long 4,4,1\n.asciz \"GNU\"\n.long 0\n.section .note.b,\"a\",@note\n.balign 4\n.long 4,4,2\n.asciz \"GNU\"\n.long 0\n");
    for descriptions in ["", ".note.a : { *(.note.a) } .note.b : { *(.note.b) }"] {
        let script = format!("SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; {descriptions} .text : {{ *(.text) }} }}");
        let exe = link_ok(&t, "adjacent-notes", &script, &[]);
        let headers = readelf_ok(&["-lW"], &exe);
        assert_eq!(headers.lines().filter(|line| line.trim_start().starts_with("NOTE ")).count(), 1, "{headers}");
        let lld = t.path("ld.lld");
        if !lld.exists() {
            bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
        }
        let path = t.write("lld-notes.ld", &script);
        Command::new(&lld).arg("-T").arg(path).args(&t.objects).arg("-o").arg(&exe).checked_output();
        assert_eq!(readelf_ok(&["-lW"], &exe).lines().filter(|line| line.trim_start().starts_with("NOTE ")).count(), 1);
    }
}

#[test]
fn synthetic_bss_hosts_keep_program_header_accounting() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("synthetic-bss.s", ".text\n.globl f\nf: .cfi_startproc\nret\n.cfi_endproc\n.bss\n.zero 8\n.section .tm_clone_table,\"aw\"\n.quad 0\n");
    for name in [".dynamic", ".eh_frame_hdr", ".got.plt"] {
        let script = format!("SECTIONS {{ {name} : {{ *({name}) *(.bss .bss.*) }} }} INSERT AFTER .data;");
        link_ok(&t, "synthetic-bss", &script, &["-shared", "--eh-frame-hdr"]);
    }
}

#[test]
fn empty_dynamic_relocation_claim_does_not_capture_plt() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("plt-only.s", ".text\n.globl f\nf: call g@PLT\nret\n");
    for name in [".rela.dyn", ".claimed"] {
        let script = format!("SECTIONS {{ {name} : {{ *(.rela.dyn) }} }} INSERT AFTER .data;");
        let exe = link_ok(&t, "plt-only", &script, &["-shared"]);
        assert!(readelf_ok(&["-SW"], &exe).contains(".rela.plt"));
    }
}

#[test]
fn low_text_addresses_leave_headers_unmapped() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("low-text.s", OBJECT);
    for address in ["0", "0x10", "0x100", "0x800"] {
        let (exe, result) = t.link(&[&format!("-Ttext={address}")]);
        assert_success(&result);
        assert_eq!(
            section_table(&exe).iter().find(|s| s.0 == ".text").unwrap().1,
            u64::from_str_radix(address.trim_start_matches("0x"), 16).unwrap()
        );
    }
}

#[test]
fn lld_header_page_offsets_and_unmapped_header_size() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source("header-page.s", OBJECT);
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for arg in ["-Ttext=0x200200", "--section-start=.data=0x200300"] {
        let exe = t.path("header-page");
        Command::new(&lld).arg(arg).arg(&obj).arg("-o").arg(&exe).checked_output();
    }
    let script = t.write(
        "unmapped.ld",
        "SECTIONS { . = 0x400000; .text : { *(.text) } h = SIZEOF_HEADERS; .data : { *(.data) } }",
    );
    let exe = t.path("unmapped");
    Command::new(&lld).arg(&obj).arg("-T").arg(script).arg("-o").arg(&exe).checked_output();
    assert_eq!(sym(&exe, "h"), 0x158);
}

/// A page has one mapping, so LOADs whose given addresses share one are
/// mapped as one with the permissions of both, and the program still runs its
/// code and writes its data.
#[test]
fn loads_placed_on_one_page_are_mapped_together() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "page-permissions.s",
        ".globl _start\n_start: addl $35, d(%rip)\nmov b(%rip), %edi\nadd d(%rip), %edi\nadd r(%rip), %edi\n\
         mov $60, %eax\nsyscall\n.section .rodata\nr: .long 1\n.data\nd: .long 6\n.bss\nb: .zero 64\n",
    );
    let mut linkers = Vec::new();
    for name in ["ld.bfd", "ld.lld"] {
        let linker = t.path(name);
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &linker).unwrap();
        linkers.push(linker);
    }
    for (linker, given, code) in linkers.iter().flat_map(|linker| {
        [
            (linker, &["-Ttext=0x400000", "-Tdata=0x400100"][..], true),
            (linker, &["-Ttext=0x10000", "-Tdata=0x10800"], true),
            (linker, &["-Tdata=0x500000", "-Ttext=0x500800"], true),
            (linker, &["-Tdata=0x500000", "-Tbss=0x500100"], false),
            (linker, &["-Tbss=0x500000", "-Tdata=0x500800"], false),
            // `.data`, placed elsewhere, comes between the two in the image.
            (linker, &["--section-start=.rodata=0x500000", "-Tbss=0x500100", "-Tdata=0x700000"], false),
        ]
    }) {
        let exe = t.path("joined");
        let out = Command::new(linker).args(given).arg(&obj).arg("-o").arg(&exe).output().unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{given:?}: {said}");
        assert_eq!(said.contains("makes both writable and executable"), code, "{given:?}: {said}");
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42), "{linker:?} {given:?}");
    }
    for linker in &linkers {
        // Sections that overlap cannot be mapped at all.
        let given = ["-Ttext=0x500000", "-Tdata=0x500004"];
        let out = Command::new(linker).args(given).arg(&obj).arg("-o").arg(t.path("over")).output().unwrap();
        assert!(!out.status.success(), "{linker:?}");
    }
    // Bytes placed over the headers would be written over them in the file.
    let args = ["--section-start=.rodata=0x200000", "--image-base=0x200000", "-Ttext=0x300000"];
    let out = Command::new(&linkers[1]).args(args).arg(&obj).arg("-o").arg(t.path("headers")).output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("over the ELF and program headers"));
}

#[test]
fn arm_xosegment_preserves_purecode_layout() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = t.write(
        "pure.s",
        ".globl _start\n.section .text.p,\"axy\"\n_start: bx lr\n.section .rodata,\"a\"\n.long 1\n.data\n.long 2\n",
    );
    let object = t.path("pure.o");
    let result = Command::new("llvm-mc")
        .args(["-triple=armv7a-none-eabi", "-filetype=obj"])
        .input_output(source, &object)
        .output();
    let Ok(result) = result else {
        return;
    };
    assert_success(&result);
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for partial in [false, true] {
        let mut images = Vec::new();
        for xo in [false, true] {
            let exe = t.path("pure");
            let mut command = Command::new(&lld);
            command.args(partial.then_some("-r"));
            if xo {
                command.arg("--xosegment");
            }
            command.arg(&object).arg("-o").arg(&exe).checked_output();
            images.push(std::fs::read(exe).unwrap());
        }
        assert_eq!(images[0], images[1]);
    }
}

mod correctness_batch;

#[test]
fn low_data_does_not_rewind_readonly_layout() {
    skip_unless!(x86_64_host());
    for elf32 in [false, true] {
        let mut t = TestDir::new();
        t.compile("low-data.s", OBJECT, x86_flags(elf32));
        for address in ["0x10", "0x100", "0x800"] {
            let placement = format!("-Tdata={address}");
            let mut args = vec!["-Ttext=0x400000", placement.as_str()];
            if elf32 {
                args.extend(["-m", "elf_i386"]);
            }
            let (exe, result) = t.link(&args);
            assert_success(&result);
            let sections = section_table(&exe);
            assert_eq!(sections.iter().find(|s| s.0 == ".rodata").unwrap().1, 0x401000);
        }
    }
}

#[test]
fn raw_images_allow_sections_on_the_same_page() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("boot.s", ".globl _start\n_start: nop\n.data\n.byte 42\n");
    for format in ["binary", "ihex", "srec"] {
        let (exe, result) = t.link(&[&format!("--oformat={format}"), "-Ttext=0x7c00", "-Tdata=0x7d00"]);
        assert_success(&result);
        if format == "binary" {
            let bytes = std::fs::read(exe).unwrap();
            assert_eq!(bytes.len(), 257);
            assert_eq!(bytes[0], 0x90);
            assert_eq!(bytes[256], 42);
        }
    }
}

#[test]
fn large_code_end_is_after_empty_bss() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("large.s", ".globl _start\n_start: ret\n.section .ltext,\"axl\",@progbits\nret\n");
    for args in [vec![], vec!["-z", "noseparate-code"], vec!["-Ttext=0x500000"]] {
        let (exe, result) = t.link(&args);
        assert_success(&result);
        assert!(sym(&exe, "_end") >= sym(&exe, "__bss_start"));
    }
}

#[test]
fn empty_x86_backend_anchors_follow_statement_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("anchors.s", ".globl _start\n_start: ret\n.section .rodata,\"a\"\n.quad 1\n.data\n.quad 3\n.section my_hooks,\"aw\"\n.quad 9\n.bss\n.zero 8\n");
    for name in [".iplt", ".got.plt", ".igot.plt"] {
        let leading = link_ok(
            &t,
            "leading",
            &format!(
                "SECTIONS {{ . = SIZEOF_HEADERS; {name} : {{ *({name}) }} .text : {{ *(.text) }} .rodata : {{ *(.rodata) }} . = ALIGN(0x1000); }}"
            ),
            &["-static"],
        );
        assert!(
            section_table(&leading).iter().find(|s| s.0 == ".bss").unwrap().1
                > section_table(&leading).iter().find(|s| s.0 == ".text").unwrap().1
        );
        let trailing = link_ok(
            &t,
            "trailing",
            &format!(
                "SECTIONS {{ .text : {{ *(.text) }} .rodata : {{ *(.rodata) }} . = ALIGN(0x1000); {name} : {{ *({name}) }} }}"
            ),
            &["-static"],
        );
        assert_eq!(section_table(&trailing).iter().find(|s| s.0 == ".bss").unwrap().1, 0x1000);
    }
}

#[test]
fn inserted_nobits_before_data_keeps_relro() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("relro.s", ".globl _start\n_start: ret\n.section .data.rel.ro,\"aw\"\n.quad _start\n.data\n.quad 1\n.section .mybs,\"aw\",@nobits\n.zero 8\n");
    for anchor in [".eh_frame", ".gcc_except_table"] {
        let exe =
            link_ok(&t, "relro", &format!("SECTIONS {{ .ins : {{ *(.mybs) }} }} INSERT AFTER {anchor};"), &["-pie"]);
        assert!(readelf_ok(&["-lW"], &exe).contains("GNU_RELRO"));
    }
}

#[test]
fn evaluated_header_size_arms_control_header_mapping() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("headers.s", OBJECT);
    for (expr, loaded) in [
        ("1 ? 1 : SIZEOF_HEADERS", false),
        ("0 ? SIZEOF_HEADERS : 1", false),
        ("DEFINED(load_headers) ? SIZEOF_HEADERS : 0", false),
        ("1 ? SIZEOF_HEADERS : 0", true),
    ] {
        let exe = link_ok(
            &t,
            "headers",
            &format!(
                "SECTIONS {{ . = 0x1000000; .text : {{ *(.text) }} .rodata : {{ *(.rodata) }} .data : {{ *(.data) }} .bss : {{ *(.bss) }} x = {expr}; }}"
            ),
            &[],
        );
        assert_eq!(readelf_ok(&["-lW"], &exe).contains("0x0000000000fff000"), loaded, "{expr}");
    }
}

#[test]
fn unpaged_explicit_sections_keep_kernel_mappings_and_sparse_gaps() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "unpaged.s",
        ".globl _start\n_start: mov value(%rip),%edi\nmov $60,%eax\nsyscall\n.data\nvalue: .long 7\n.bss\n.zero 8\n",
    );
    for magic in ["-n", "-N"] {
        for placement in ["-Tdata=0x401100", "-Tbss=0x401100", "-Tdata=0x800000", "-Tdata=0x400088"] {
            let (exe, result) = t.link(&[magic, placement]);
            assert_success(&result);
            assert_eq!(Command::new(&exe).status().unwrap().code(), Some(7));
            assert!(std::fs::metadata(exe).unwrap().len() < 0x10000);
        }
        let (_, result) = t.link(&[magic, "-Tdata=0x10"]);
        assert_success(&result);
    }
}

#[test]
fn gc_empty_x86_data_uses_the_default_script_cursor() {
    let Some((mut t, ld)) = x86_64_script_fixture() else { return };
    let object = t.add_source("empty.s", ".globl _start\n_start: lea k(%rip),%rax\nret\n.section .rodata.z,\"a\"\nk: .quad 2\n.section .data.x,\"aw\"\n.quad 1\n.section .bss.y,\"aw\",@nobits\n.zero 64\n");
    for mode in [
        vec![],
        vec!["-n"],
        vec!["-N"],
        vec!["-z", "noseparate-code"],
        vec!["-z", "max-page-size=0x4000"],
        vec!["-z", "norelro", "-z", "noseparate-code"],
    ] {
        let mut args = vec!["--gc-sections"];
        args.extend(mode);
        let (exe, result) = t.link(&args);
        assert_success(&result);
        let reference = t.path("reference");
        Command::new(ld).args(&args).arg(&object).arg("-o").arg(&reference).checked_output();
        for name in ["_edata", "__bss_start", "_end"] {
            assert_eq!(sym(&exe, name), sym(&reference, name), "{args:?} {name}");
        }
    }
}

#[test]
fn gc_empty_cross_target_data_uses_its_emulation_cursor() {
    let clang = std::env::var("BALD_TEST_CLANG").unwrap_or_else(|_| "clang".into());
    skip_unless!(available(&clang));
    for (target, emulation, instruction, nmagic, separate) in [
        ("aarch64-linux-gnu", "aarch64linux", "adrp x0,k", 0x410088, 0x430008),
        ("riscv64-linux-gnu", "elf64lriscv", "lui a0,%hi(k)", 0x110c0, 0x13008),
    ] {
        let mut t = TestDir::new();
        let option = if target.starts_with("riscv") { ".option norvc\n" } else { "" };
        let source = t.write("cross.s", format!(
                "{option}.globl _start\n_start: {instruction}\nret\n.section .rodata.z,\"a\"\nk: .quad 2\n.section .data.x,\"aw\"\n.quad 1\n.section .bss.y,\"aw\",@nobits\n.zero 64\n"
            ));
        let object = t.path("cross.o");
        Command::new(&clang).args(["-target", target, "-c"]).input_output(source, &object).checked_output();
        t.objects.push(object);
        for (mode, expected) in [(vec!["-n"], nmagic), (vec!["-z", "separate-code"], separate)] {
            let mut args = vec!["-m", emulation, "--gc-sections"];
            args.extend(mode);
            let (exe, result) = t.link(&args);
            assert_success(&result);
            for name in ["_edata", "__bss_start", "_end"] {
                assert_eq!(sym(&exe, name), expected, "{target} {args:?} {name}");
            }
        }
        if target.starts_with("aarch64") {
            let (exe, result) = t.link(&["-m", emulation, "--gc-sections", "-pie"]);
            assert_success(&result);
            assert_eq!(sym(&exe, "_end"), 0x20000);
        }
    }
}

#[test]
fn byte_commands_only_load_headers_for_evaluated_size_operands() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("header-data.s", OBJECT);
    for (expr, loaded) in [("0 ? SIZEOF_HEADERS : 1", false), ("1 ? SIZEOF_HEADERS : 0", true)] {
        let exe = link_ok(
            &t,
            "header-data",
            &format!(
                "SECTIONS {{ . = 0x1000000; .text : {{ *(.text) }} .rodata : {{ *(.rodata) }} .data : {{ QUAD({expr}) *(.data) }} .bss : {{ *(.bss) }} }}"
            ),
            &[],
        );
        assert_eq!(readelf_ok(&["-lW"], &exe).contains("0x0000000000fff000"), loaded);
    }
}

#[test]
fn real_plt_slots_remain_writable_for_lazy_binding() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj =
        t.add_source("lazy.c", "#include <stdio.h>\nint main(void) { puts(\"lazy\"); puts(\"lazy\"); return 0; }\n");
    let exe = t.path("lazy");
    driver(&t, "cc").arg(obj).arg("-Wl,-z,lazy").arg("-o").arg(&exe).checked_output();
    let result = Command::new(exe).checked_output();
    assert_eq!(result.stdout, b"lazy\nlazy\n");
}

#[test]
fn large_code_empty_bss_bounds_run_in_both_personalities() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.add_source("large-clear.s", ".globl _start\n_start: lea __bss_start(%rip),%rdi\nlea _end(%rip),%rcx\nsub %rdi,%rcx\nxor %eax,%eax\nrep stosb\nmov $60,%eax\nxor %edi,%edi\nsyscall\n.section .ltext,\"axl\",@progbits\nret\n");
    let (gnu, result) = t.link(&[]);
    assert_success(&result);
    assert!(Command::new(gnu).status().unwrap().success());
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let image = t.path("large-lld");
    Command::new(lld).arg(object).arg("-o").arg(&image).checked_output();
    assert!(Command::new(image).status().unwrap().success());
}

#[test]
fn gnu_provide_ordered_retries_follow_expression_activation() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".text\n.globl _start\n_start: ret\n.data\n.quad p\n");
    for (index, body, expected) in [
        (0, "PROVIDE(p = 16); observed = DEFINED(p); PROVIDE(p = 32); x = p;", 16),
        (1, "PROVIDE(q = 5); PROVIDE(p = q + 1); x = p; PROVIDE(q = 7);", 8),
    ] {
        // The object is after -T; its reference becomes visible on final passes.
        let exe = link_ok(
            &t,
            &format!("retry{index}"),
            &format!("SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} .data : {{ *(.data) }} {body} }}"),
            &[],
        );
        assert_eq!(sym(&exe, "p"), expected);
        assert_eq!(sym(&exe, "x"), expected);
        if index == 0 {
            assert_eq!(sym(&exe, "observed"), 1);
        }
    }
    let exe = link_ok(
        &t,
        "forced_retry",
        "SECTIONS { .text : { *(.text) } .data : { *(.data) } PROVIDE(p = 16); x = p; p = 5; }",
        &["--undefined=p"],
    );
    assert_eq!(sym(&exe, "x"), 16);
    let exe = link_ok(
        &t,
        "section_retry",
        "SECTIONS { .text : { *(.text) } .data : { *(.data) } .tab : { tab_start = .; PROVIDE(p = 16); QUAD(p) PROVIDE(p = 32); } }",
        &[],
    );
    assert_eq!(sym(&exe, "p"), sym(&exe, "tab_start") + 16);
    assert_eq!(contents(&exe, ".tab"), sym(&exe, "p").to_le_bytes());
    let mut t = TestDir::new();
    t.add_source("a.s", OBJECT);
    let exe = link_ok(
        &t,
        "nested_retry",
        "SECTIONS { .text : { *(.text) } PROVIDE(p = 16); PROVIDE(x = p); PROVIDE(p = 32); y = x; }",
        &[],
    );
    assert_eq!((sym(&exe, "p"), sym(&exe, "x"), sym(&exe, "y")), (32, 32, 32));
    let exe = link_ok(
        &t,
        "phdr_retry",
        "PHDRS { load PT_LOAD AT(p); } SECTIONS { .text : { *(.text) } :load PROVIDE(p = 16); PROVIDE(p = 32); }",
        &[],
    );
    assert_eq!(sym(&exe, "p"), 16);
    let mut t = TestDir::new();
    t.add_source("a.s", ".text\n.globl _start,__wrap_foo\n_start: call foo\nret\n__wrap_foo: ret\n");
    let exe = link_ok(
        &t,
        "wrapped_retry",
        "SECTIONS { .text : { *(.text) } PROVIDE(foo = 16); PROVIDE(x = __real_foo); PROVIDE(foo = 32); y = x; }",
        &["--wrap=foo"],
    );
    assert_eq!((sym(&exe, "foo"), sym(&exe, "x"), sym(&exe, "y")), (32, 32, 32));
    let mut library = TestDir::new();
    library.compile("u.s", ".data\n.quad p\n", &[]);
    let (dso, output) = library.link(&["-shared"]);
    assert_success(&output);
    let mut t = TestDir::new();
    t.add_source("a.s", OBJECT);
    let exe = link_ok(
        &t,
        "library_retry",
        "SECTIONS { . = 0x400000; .text : { *(.text) } .data : { *(.data) } PROVIDE(p = 16); PROVIDE(p = 32); }",
        &[dso.to_str().unwrap()],
    );
    assert_eq!(sym(&exe, "p"), 16);
}

/// Untaken value operands must not turn an unused PROVIDE into a definition
/// and change a later DEFINED branch (script-exact seed 107783).
#[test]
fn gnu_dead_conditional_arms_do_not_activate_provides() {
    skip_unless!(x86_64_host());
    let Some(reference) = system_ld() else { return };
    let mut t = TestDir::new();
    t.add_source("entry.s", ".text\n.globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let nested = "DEFINED(s2) ? ABSOLUTE(.) : MAX(DEFINED(s1) ? s1 : s2, 1)";
    for (name, before, expression, after, provided, value) in [
        ("nested", "s1 = 1;", nested, "", None, 0x101),
        ("zero-defined", "s1 = 0;", nested, "", None, 0x101),
        ("body-dot", ".marker : { s1 = .; }", nested, "", None, 0x1002),
        ("body-absolute", ".marker : { s1 = ABSOLUTE(.); }", nested, "", None, 0x1101),
        ("body-alias", ".marker : { known = .; s1 = known; }", nested, "", None, 0x1002),
        ("body-max", ".marker : { s1 = MAX(MAX(., MIN(., .)), 1); }", nested, "", None, 0x1002),
        ("body-late", "", nested, ".marker : { s1 = .; }", Some(3), 0x100),
        ("body-provided", ".marker : { PROVIDE(s1 = 1); }", nested, "", Some(3), 0x100),
        ("not-defined", "s1 = 1;", "!DEFINED(s1) ? s2 : 1", "", None, 0x101),
        ("true", "", "1 ? 1 : s2", "", None, 0x101),
        ("false", "", "0 ? s2 : 1", "", None, 0x101),
        ("taken", "", nested, "", Some(3), 0x100),
        ("late", "", nested, "s1 = 1;", Some(3), 0x100),
        ("provided", "PROVIDE(s1 = 1);", nested, "", Some(3), 0x100),
    ] {
        let script = format!(
            "SECTIONS {{ .text 0x1000 : {{ *(.text) }} {before} PROVIDE(s2 = 3); \
             .bss 0x100 : {{ s3 = {expression}; }} {after} }}"
        );
        let exe = link_ok(&t, name, &script, &["-flavor", "ld.bfd", "--no-fork"]);
        let path = t.path(&format!("{name}.ld"));
        let expected = t.path("reference");
        Command::new(reference).arg("-T").arg(&path).args(&t.objects).arg("-o").arg(&expected).checked_output();
        for image in [&exe, &expected] {
            assert_eq!(symbol_value(image, "s2"), provided, "{name}: {}", image.display());
            assert_eq!(sym(image, "s3"), value, "{name}: {}", image.display());
        }
    }
    let script = format!(
        "SECTIONS {{ .text 0x1000 : {{ *(.text) }} s1 = 1; PROVIDE(s2 = 3); .bss 0x100 : {{ s3 = {nested}; }} }}"
    );
    let eager = link_ok(&t, "lld-eager", &script, &["-flavor", "ld.lld", "--no-fork"]);
    assert_eq!((sym(&eager, "s2"), sym(&eager, "s3")), (3, 0x100));
    t.add_source("demand.s", ".data\n.quad s2\n.section .note.GNU-stack,\"\",@progbits\n");
    let demanded = link_ok(&t, "object-demand", &script, &["-flavor", "ld.bfd", "--no-fork"]);
    assert_eq!((sym(&demanded, "s2"), sym(&demanded, "s3")), (3, 0x100));
}

/// Input resolution can prove a nested DEFINED guard false, without losing
/// ordered numeric command definitions, real object demand, or LLD's eager rule.
/// Reduced from exact-script seed273230.
#[test]
fn gnu_absent_defined_guard_does_not_activate_a_provide() {
    skip_unless!(x86_64_host());
    let Some(reference) = system_ld() else { return };
    let entry = ".text\n.globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n";
    let script = "SECTIONS { .text 0x400000 : { *(.text) } .marker : { known = ABSOLUTE(.); } \
                  PROVIDE(unused = 3); result = DEFINED(known) ? MIN(DEFINED(nosuch) ? unused : 0, 1) : 9; \
                  .data : { *(.data) } }";
    let definition = ".globl nosuch\n.set nosuch, 1\n.section .note.GNU-stack,\"\",@progbits\n";
    let demand = ".data\n.quad unused\n.section .note.GNU-stack,\"\",@progbits\n";
    enum Definition {
        Cli(u64),
        Positional,
        Outer,
    }
    let compare =
        |name: &str, source: &str, before: &[Definition], after: &[Definition], provided: Option<u64>, result: u64| {
            let mut t = TestDir::new();
            t.add_source("entry.s", entry);
            if !source.is_empty() {
                t.add_source("control.s", source);
            }
            let path = t.write(&format!("{name}.ld"), script).canonicalize().unwrap();
            let positional = t.write("positional.ld", "nosuch = 1;\n").canonicalize().unwrap();
            let outer = t.write("outer.ld", "nosuch = 1; ASSERT(1, \"ok\");\n").canonicalize().unwrap();
            let expand = |definitions: &[Definition]| {
                definitions
                    .iter()
                    .map(|definition| match definition {
                        Definition::Cli(value) => format!("--defsym=nosuch={value}"),
                        Definition::Positional => positional.to_str().unwrap().to_owned(),
                        Definition::Outer => outer.to_str().unwrap().to_owned(),
                    })
                    .collect::<Vec<_>>()
            };
            let mut ordered = expand(before);
            ordered.extend(["-T".to_owned(), path.to_str().unwrap().to_owned()]);
            ordered.extend(expand(after));
            let mut flags = vec!["-flavor", "ld.bfd", "--no-fork"];
            flags.extend(ordered.iter().map(String::as_str));
            let (exe, output) = t.link(&flags);
            assert_success(&output);
            let expected = t.path("reference");
            Command::new(reference).args(&ordered).args(&t.objects).arg("-o").arg(&expected).checked_output();
            for image in [&exe, &expected] {
                assert_eq!(symbol_value(image, "unused"), provided, "{name}: {}", image.display());
                assert_eq!(sym(image, "result"), result, "{name}: {}", image.display());
            }
        };
    for (name, source, before, after, provided, result) in [
        ("absent-guard", "", &[][..], &[][..], None, 0),
        ("input-guard", definition, &[][..], &[][..], Some(3), 1),
        ("defsym-before-script", "", &[Definition::Cli(1)][..], &[][..], Some(3), 1),
        ("input-demand", demand, &[][..], &[][..], Some(3), 0),
        ("defsym-after-script", "", &[][..], &[Definition::Cli(1)][..], None, 0),
        ("positional-before-script", "", &[Definition::Positional][..], &[][..], Some(3), 1),
        ("positional-after-script", "", &[][..], &[Definition::Positional][..], None, 0),
        ("outer-before-script", "", &[Definition::Outer][..], &[][..], Some(3), 1),
        ("outer-after-script", "", &[][..], &[Definition::Outer][..], None, 0),
        ("duplicate-after-script", "", &[][..], &[Definition::Cli(1), Definition::Cli(2)][..], None, 0),
        ("definitions-both-sides", "", &[Definition::Cli(0)][..], &[Definition::Cli(1)][..], Some(3), 1),
    ] {
        compare(name, source, before, after, provided, result);
    }
    let mut t = TestDir::new();
    t.add_source("entry.s", entry);
    let eager = link_ok(&t, "lld-absent-guard", script, &["-flavor", "ld.lld", "--no-fork"]);
    assert_eq!((sym(&eager, "unused"), sym(&eager, "result")), (3, 0));
}

/// Under `--gc-sections` a `KEEP` inside `/DISCARD/` still roots what an
/// earlier statement places (GNU's `lang_gc_sections_1`, lld's
/// `shouldKeep`), and ld.lld roots a `DEFINED`-guarded script read too.
#[test]
fn gc_roots_keep_in_discard_and_guarded_reads() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "roots.s",
        ".globl _start\n.text\n_start: ret\n.section .rodata.reg,\"a\"\n.quad 1\n\
         .section .text.impl,\"ax\"\n.globl impl\nimpl: ret\n",
    );
    let script = t.write(
        "roots.ld",
        "SECTIONS { . = 0x10000; .text : { *(.text) *(.text.*) } .myro : { s = .; *(.rodata.reg) e = .; }\n\
         /DISCARD/ : { KEEP(*(.rodata.reg)) } a4 = DEFINED(impl) ? impl : 0; }",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for (name, linker) in [("gnu", bald_bfd_executable()), ("lld", lld)] {
        let exe = t.path(name);
        Command::new(&linker)
            .arg("--gc-sections")
            .arg("-T")
            .arg(&script)
            .arg(&obj)
            .arg("-o")
            .arg(&exe)
            .checked_output();
        assert_eq!(sym(&exe, "e") - sym(&exe, "s"), 8, "{name}");
        if name == "lld" {
            assert_eq!(sym(&exe, "a4"), sym(&exe, "impl"));
        }
    }
}

/// A section that a `KEEP` inside `/DISCARD/` throws away still keeps what it
/// refers to, in both modes. Zephyr's last link discards its interrupt lists
/// so, after a script read the handlers' addresses from the first link: without
/// the handlers, the code moved and the vector table named other functions.
#[test]
fn gc_keeps_what_a_kept_discarded_section_refers_to() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "isr.s",
        ".globl _start\n.text\n_start: ret\n.section .text.isr,\"ax\"\n.globl isr\nisr: ret\n\
         .section .text.dead,\"ax\"\n.globl dead\ndead: ret\n\
         .section .intList,\"aw\"\n.quad isr\n.section .unkept,\"aw\"\n.quad dead\n",
    );
    let script = t.write(
        "isr.ld",
        "SECTIONS { .text 0x10000 : { *(.text .text.*) } /DISCARD/ : { KEEP(*(.intList)) *(.unkept) } }",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for (name, linker) in [("gnu", bald_bfd_executable()), ("lld", lld)] {
        let exe = t.path(name);
        Command::new(&linker)
            .arg("--gc-sections")
            .arg("-T")
            .arg(&script)
            .arg(&obj)
            .arg("-o")
            .arg(&exe)
            .checked_output();
        let symbol = |name| bald_test_support_base::elf_tools::sym_addr_opt(&exe, name);
        assert!(symbol("isr").is_some(), "{name}");
        assert_eq!(symbol("dead"), None, "{name}");
    }
}

/// An empty output section that keeps a later file offset at the TLS
/// template's address adds no bytes to ld.lld's PT_TLS file image.
#[test]
fn lld_tls_file_size_ignores_empty_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "tls.s",
        ".text\n.globl get\nget: movq tv@gottpoff(%rip), %rax\nmovl %fs:(%rax), %eax\nret\n\
         .section .tdata,\"awT\"\n.globl tv\ntv: .long 7\n",
    );
    let script = t.write(
        "tls.ld",
        "SECTIONS { . = SIZEOF_HEADERS; .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) }\n\
         .hash : { *(.hash) } .rela.dyn : { *(.rela.*) } . = ALIGN(0x1000); .text : { *(.text .text.*) }\n\
         . = ALIGN(0x1000); .data.rel.ro : { *(.data.rel.ro*) } .tdata : { *(.tdata .tdata.*) }\n\
         .data : { *(.data .data.*) } }",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let lib = t.path("tls.so");
    Command::new(&lld).arg("-shared").arg("-T").arg(&script).arg(&obj).arg("-o").arg(&lib).checked_output();
    let phdrs = readelf_ok(&["-lW"], &lib);
    let tls = phdrs.lines().find(|line| line.trim_start().starts_with("TLS")).unwrap();
    let fields: Vec<_> = tls.split_whitespace().collect();
    assert_eq!((fields[4], fields[5]), ("0x000004", "0x000004"), "{tls}");
}

const REGIONS: &str = "MEMORY { RAM (rwx) : ORIGIN = 0x20000000, LENGTH = 32K\n\
     ROM (rx) : ORIGIN = 0x10000000, LENGTH = 64K }\n";

/// GNU's lang_propagate_lma_regions: a section with no address, AT or AT>
/// takes the previous AT> region when both name the same `>` region, none
/// included. One that names another region keeps LMA = VMA.
#[test]
fn gnu_propagates_lma_regions_between_unregioned_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("lma.s", ".globl _start\n.text\n_start: ret\n.section .a,\"aw\"\n.quad 1\n.section .b,\"aw\"\n.quad 2\n.section .c,\"aw\"\n.quad 3\n");
    let script = format!(
        "{REGIONS}SECTIONS {{ .text : {{ *(.text) }} > ROM .a 0x20000400 : {{ *(.a) }} AT> ROM\n\
         .b : {{ *(.b) }} .c : {{ *(.c) }} > RAM la = LOADADDR(.a); lb = LOADADDR(.b); lc = LOADADDR(.c); }}\n"
    );
    let exe = link_ok(&t, "lma", &script, &[]);
    assert_eq!(sym(&exe, "lb"), sym(&exe, "la") + 8);
    let c = section_table(&exe).into_iter().find(|s| s.0 == ".c").unwrap();
    assert_eq!(sym(&exe, "lc"), c.1);
}

/// GNU ld sorts a more aligned note orphan ahead of the script's first
/// statement, a note, and gives it that statement's region rather than the
/// first region its attributes match.
#[test]
fn gnu_orphan_before_the_first_statement_takes_its_region() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "note.s",
        ".globl _start\n.text\n_start: ret\n.section .note.ABI-tag,\"a\",@note\n.p2align 2\n.long 4,4,1\n.ascii \"GNU\\0\"\n.long 0\n\
         .section .note.wide,\"a\",@note\n.p2align 3\n.long 4,8,5\n.ascii \"GNU\\0\"\n.quad 0\n.data\n.quad 7\n",
    );
    let script = format!(
        "{REGIONS}SECTIONS {{ .note.ABI-tag : {{ *(.note.ABI-tag) }} > ROM .text : {{ *(.text) }} > ROM\n\
         .data : {{ *(.data) }} > RAM AT> ROM }}\n"
    );
    let exe = link_ok(&t, "note", &script, &[]);
    let sections = section_table(&exe);
    let addr = |name: &str| sections.iter().find(|s| s.0 == name).unwrap().1;
    assert!((0x10000000..0x10010000).contains(&addr(".note.wide")), "{sections:x?}");
    assert_eq!(addr(".data"), 0x20000000);
}

/// A default-script section after an INSERTed `> RAM AT> ROM` statement
/// names no region, so GNU ld gives it no AT> region: LMA stays its VMA.
#[test]
fn gnu_insert_leaves_default_sections_load_addresses_alone() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("ins.s", ".globl _start\n.text\n_start: ret\n.section .d1,\"aw\"\n.quad 1\n.data\n.quad 2\n");
    let script = format!(
        "{REGIONS}SECTIONS {{ .text : {{ *(.text*) }} > ROM .d1 : {{ *(.d1) }} > RAM AT> ROM\n\
         dl = LOADADDR(.data); da = ADDR(.data); }} INSERT BEFORE .data;\n"
    );
    let exe = link_ok(&t, "ins", &script, &["-e", "_start"]);
    assert_eq!(sym(&exe, "dl"), sym(&exe, "da"));
}

/// An INSERT script that discards a dynamic table the output needs fails as
/// a full script does, as in GNU ld, instead of writing a broken image.
#[test]
fn gnu_insert_discarding_dynamic_tables_fails() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("plt.s", ".text\n.globl f\nf: call ext@PLT\nret\n");
    for (section, message) in
        [(".got.plt", "discarded output section: `.got.plt'"), (".dynsym", "could not find section .dynsym")]
    {
        let script = format!("SECTIONS {{ /DISCARD/ : {{ *({section}) }} }} INSERT AFTER .text;\n");
        let error = link_err(&t, "disc", &script, &["-shared"]);
        assert!(error.contains(message), "{section}: {error}");
    }
}

/// ld.lld keeps an output with only empty inputs, which starts the LOAD and
/// sets its LMA offset: the next AT> section in it follows that offset.
#[test]
fn lld_empty_input_output_starts_its_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t
        .add_source("b1.s", ".text\n.globl _start\n_start: ret\n.data\n.section .data.x,\"aw\"\n.balign 16\n.quad 1\n");
    let script = t.write(
        "b1.ld",
        format!(
            "{REGIONS}SECTIONS {{ .text : {{ *(.text*) }} > ROM .data : {{ *(.data) }} > RAM AT> ROM\n\
             .data2 : {{ *(.data.*) }} > RAM AT> ROM l1 = LOADADDR(.data); l2 = LOADADDR(.data2); }}\n"
        ),
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("b1");
    Command::new(&lld).arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    assert_eq!(sym(&exe, "l2"), sym(&exe, "l1"));
}

/// ld.lld drops a declared LOAD no section is assigned to (removeEmptyPTLoad)
/// but keeps its header room. Kept, it mapped address zero after the other
/// LOADs, and the dynamic loader refused the library.
#[test]
fn lld_drops_a_load_without_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source("f.s", ".text\n.globl foo\nfoo: mov $42, %eax\nret\n");
    let script = t.write(
        "e.ld",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; data PT_LOAD; empty PT_LOAD; dyn PT_DYNAMIC; }\n\
         SECTIONS { . = SIZEOF_HEADERS; .dynsym : { *(.dynsym) } :text .text : { *(.text*) }\n\
         . = ALIGN(0x1000); .dynamic : { *(.dynamic) } :data :dyn .data : { *(.data*) } :data }\n",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let lib = t.path("libe.so");
    Command::new(&lld).args(["-shared", "-T"]).arg(&script).arg(&obj).arg("-o").arg(&lib).checked_output();
    let headers = Command::new("readelf").arg("-lW").arg(&lib).checked_output();
    let text = String::from_utf8_lossy(&headers.stdout);
    assert_eq!(text.lines().filter(|line| line.trim_start().starts_with("LOAD")).count(), 2, "{text}");
    assert!(text.contains("There are 3 program headers"), "{text}");
    let sections = section_table(&lib);
    assert_eq!(sections.iter().find(|s| s.0 == ".dynsym").unwrap().1, 0x40 + 4 * 0x38, "{sections:x?}");
}

/// ld.lld combines both sides of `&=`, `^=` and `|=` as plain numbers, so
/// the result is absolute; and its early pass gives an absolute
/// `SIZEOF(.text) + 1` its value, so dividing by it is no division by zero.
#[test]
fn lld_compound_bitwise_results_are_absolute_and_sizeof_divisors_link() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source("c.s", ".text\n.globl _start\n_start: ret\n.data\n.quad 1\n");
    let script = t.write(
        "c.ld",
        "SECTIONS { . = 0x10000; .text : { *(.text) a = 5; a |= _start; } .data : { *(.data) c = .; c &= ADDR(.text); }\n\
         s6 = SIZEOF(.text) + 1; x = 0x1000 / s6; }\n",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("c");
    Command::new(&lld).arg("-pie").arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    let symbols = Command::new("readelf").arg("-sW").arg(&exe).checked_output();
    let text = String::from_utf8_lossy(&symbols.stdout);
    for name in ["a", "c", "x"] {
        let line = text.lines().find(|line| line.split_whitespace().nth(7) == Some(name)).unwrap();
        assert_eq!(line.split_whitespace().nth(6), Some("ABS"), "{line}");
    }
    assert_eq!(sym(&exe, "a"), sym(&exe, "_start") | 5);
    assert_eq!(sym(&exe, "x"), 0x800);
}

/// A symbol set to `.` before the first output section waits for that
/// section; reassigned from itself meanwhile (`m = m + 0`), it is absolute
/// in GNU ld and the waiting section must not overwrite that.
#[test]
fn gnu_reassigned_early_location_stays_absolute() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    let script = "SECTIONS { . = 0x1000; m = .; m = m + 0; k = .; k += 0; n = .;\n\
                  .text : { *(.text) } .data : { *(.data) } }\n";
    let exe = link_ok(&t, "m", script, &[]);
    let symbols = Command::new("readelf").arg("-sW").arg(&exe).checked_output();
    let text = String::from_utf8_lossy(&symbols.stdout);
    let index = |name: &str| {
        let line = text.lines().find(|line| line.split_whitespace().nth(7) == Some(name)).unwrap();
        line.split_whitespace().nth(6).unwrap().to_string()
    };
    assert_eq!((index("m").as_str(), index("k").as_str()), ("ABS", "ABS"), "{text}");
    assert_ne!(index("n"), "ABS", "{text}");
}

/// GNU ld keeps a symbol assigned between sections absolute while it
/// evaluates, so a forward read is its address, as a backward read is
/// (`-L4` was the negated offset inside the later section); a section's body
/// reads its own LOADADDR from the previous pass instead of a zero; and a
/// name last assigned a location still reads as the number its earlier body
/// assignment gave it.
#[test]
fn gnu_forward_reads_own_load_address_and_mixed_locations() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "f.s",
        ".globl _start\n.text\n_start: ret\n.fill 0x23,1,0x90\n.section .rodata,\"a\"\n.fill 0x45,1,1\n\
         .section .c1,\"a\"\n.fill 0x31,1,3\n.data\n.quad 1\n",
    );
    let script = "SECTIONS { n1 = -L4; fwd = L4;\n\
                  .text : { *(.text) } .rodata : { *(.rodata) s8 = NEXT(4); } .c1 : { *(.c1) s9 = s8; }\n\
                  s8 = LOADADDR(.text); .data : { s = 0x100000 / LOADADDR(.data); *(.data) } L4 = .; }\n";
    let exe = link_ok(&t, "f", script, &["-e", "_start"]);
    let sections = section_table(&exe);
    let addr = |name: &str| sections.iter().find(|s| s.0 == name).unwrap();
    let (data, rodata, c1) = (addr(".data"), addr(".rodata"), addr(".c1"));
    assert_eq!(sym(&exe, "fwd"), data.1 + data.2);
    assert_eq!(sym(&exe, "n1"), (data.1 + data.2).wrapping_neg());
    assert_eq!(sym(&exe, "s"), 0x100000 / data.1);
    assert_eq!(sym(&exe, "s9"), (rodata.1 + rodata.2).next_multiple_of(4) + c1.1);
}

/// GNU ld evaluates only the branch a CONSTANT condition takes (page sizes
/// are never zero), so the other branch's name is no reference and does not
/// take up its PROVIDE.
#[test]
fn gnu_untaken_constant_branch_does_not_activate_provide() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("u.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    let script = "SECTIONS { .text : { *(.text) } PROVIDE(p1 = 1); PROVIDE(p2 = 2);\n\
                  x1 = CONSTANT(MAXPAGESIZE) ? 7 : p1; x2 = CONSTANT(COMMONPAGESIZE) ? p2 : 7;\n\
                  .data : { *(.data) } y = DEFINED(p1) ? 0x100 : 0x200; }\n";
    let exe = link_ok(&t, "u", script, &[]);
    assert_eq!((sym(&exe, "y"), sym(&exe, "x2")), (0x200, 2));
}

/// GNU ld's COPY drops SEC_ALLOC but keeps SEC_LOAD, so a COPY section that
/// takes up an AT> region takes load room too: a later RAM function keeps the
/// data's load-to-run distance, as a startup copy of the whole range expects.
#[test]
fn gnu_copy_section_takes_room_in_the_load_region() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "c.s",
        ".text\n.globl _start\n_start: ret\n.data\n.long 1\n.section .noinit,\"aw\",@progbits\n.long 0x55\n\
         .section .ramfunc,\"ax\"\n.long 0x66\n.bss\n.zero 0x20\n",
    );
    let script = format!(
        "{REGIONS}SECTIONS {{ .text : {{ *(.text) }} > ROM .data : {{ *(.data) }} > RAM AT> ROM\n\
         .noinit (COPY) : {{ *(.noinit) }} > RAM .ramfunc : {{ *(.ramfunc) }} > RAM .bss : {{ *(.bss) }} > RAM\n\
         ld = LOADADDR(.data); lr = LOADADDR(.ramfunc); ln = LOADADDR(.noinit); }}\n"
    );
    let exe = link_ok(&t, "c", &script, &[]);
    assert_eq!((sym(&exe, "ld"), sym(&exe, "ln"), sym(&exe, "lr")), (0x10000001, 0x10000005, 0x10000009));
}

/// Each ld.lld INSERT gives its data-only descriptions its own anchor's
/// flags: data inserted before `.bss` is writable even after another INSERT
/// put a table after `.rodata`.
#[test]
fn lld_each_insert_takes_its_own_anchor_flags() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source("i.s", ".text\n.globl f\nf: ret\n.section .rodata\n.byte 1\n.data\n.quad 2\n");
    let script = t.write(
        "i.ld",
        "SECTIONS { .mytbl : { LONG(0) } } INSERT AFTER .rodata;\n\
         SECTIONS { .mydata : { md = .; QUAD(0) } } INSERT BEFORE .bss;\n",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let lib = t.path("libi.so");
    Command::new(&lld).args(["-shared", "-T"]).arg(&script).arg(&obj).arg("-o").arg(&lib).checked_output();
    let headers = Command::new("readelf").arg("-lW").arg(&lib).checked_output();
    let text = String::from_utf8_lossy(&headers.stdout);
    let phdrs: Vec<&str> = text
        .lines()
        .skip_while(|line| !line.contains("Type"))
        .skip(1)
        .take_while(|line| !line.trim().is_empty())
        .filter(|line| !line.contains("[Requesting"))
        .collect();
    let mapping = text.lines().skip_while(|line| !line.contains("Segment Sections")).skip(1);
    let (index, _) = mapping
        .map(|line| line.split_whitespace().collect::<Vec<_>>())
        .find(|words| words.contains(&".mydata"))
        .map(|words| (words[0].parse::<usize>().unwrap(), ()))
        .unwrap();
    assert!(phdrs[index].trim_start().starts_with("LOAD") && phdrs[index].contains("RW"), "{text}");
    assert!(!phdrs.iter().any(|line| line.contains("LOAD") && line.contains(" 0x000000 0x000000 RW")), "{text}");
}

/// GNU ld's INFO keeps SEC_LOAD only from loadable inputs, so an INFO section
/// of non-allocated contents takes no room in its load region.
#[test]
fn gnu_info_of_unloaded_inputs_takes_no_load_room() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "i.s",
        ".text\n.globl _start\n_start: ret\n.data\n.quad 5\n.section .info,\"\",@progbits\n.quad 4\n\
         .section .aft,\"aw\"\n.byte 1\n",
    );
    let script = format!(
        "{REGIONS}SECTIONS {{ .text : {{ *(.text) }} > ROM .data : {{ *(.data) }} > RAM AT> ROM\n\
         .inf (INFO) : {{ *(.info) }} > RAM AT> ROM .after : {{ *(.aft) }} > RAM AT> ROM\n\
         ld = LOADADDR(.data); la = LOADADDR(.after); }}\n"
    );
    let exe = link_ok(&t, "i", &script, &[]);
    assert_eq!(sym(&exe, "la") - sym(&exe, "ld"), 8);
}

/// ld.lld keeps a NOLOAD section's segment apart from the next loaded one in
/// the same region even when the script placed code above them: one LOAD
/// over both would fill the NOLOAD memory from the file.
#[test]
fn lld_noload_stays_unloaded_below_later_code() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "n.s",
        ".globl _start\n.text\n_start: nop\n.data\n.quad 5\n.section .n1,\"aw\"\n.quad 1,2\n.section .c1,\"aw\"\n.quad 6\n",
    );
    let script = t.write(
        "n.ld",
        "MEMORY { ram (rwx) : ORIGIN = 0x500000, LENGTH = 1M  rom (rx) : ORIGIN = 0x600000, LENGTH = 1M }\n\
         SECTIONS { .text : { *(.text) } >rom .data : { *(.data) } >ram AT>rom\n\
         .n1 (NOLOAD) : { *(.n1) } >ram AT>rom .c1 : { *(.c1) } >ram AT>rom }\n",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("n");
    Command::new(&lld).arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    let headers = Command::new("readelf").arg("-lW").arg(&exe).checked_output();
    let text = String::from_utf8_lossy(&headers.stdout);
    let data = text.lines().find(|line| line.contains("LOAD") && line.contains(" 0x0000000000500000 ")).unwrap();
    let words: Vec<&str> = data.split_whitespace().collect();
    assert_eq!((words[4], words[5]), ("0x000008", "0x000018"), "{text}");
}

/// A second TLS NOBITS output an ld.lld INSERT adds follows `.tbss` in the
/// thread block, with no page step from the load before them.
#[test]
fn lld_inserted_tbss_follows_tbss() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "t.s",
        ".text\n.globl _start\n_start: ret\n.section .rodata,\"a\"\n.quad 1\n.section .tbss,\"awT\",@nobits\n.zero 32\n\
         .section .tbss.extra,\"awT\",@nobits\n.zero 8\n.section .init_array,\"aw\"\n.quad 0\n",
    );
    let script = t.write("t.ld", "SECTIONS { .tbss.extra : { *(.tbss.extra) } } INSERT BEFORE .init_array;\n");
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("t");
    Command::new(&lld).arg("-pie").arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    let headers = Command::new("readelf").arg("-lW").arg(&exe).checked_output();
    let text = String::from_utf8_lossy(&headers.stdout);
    let tls = text.lines().find(|line| line.trim_start().starts_with("TLS")).unwrap();
    assert_eq!(tls.split_whitespace().nth(5), Some("0x000028"), "{text}");
}

/// The loader maps a read-only LOAD that follows ld.lld's RELRO run before it
/// relocates the RELRO bytes, so that LOAD must not share their page.
#[test]
fn lld_read_only_load_after_relro_takes_its_own_page() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "r.s",
        ".data\nx: .long 7\n.section .data.rel.ro,\"aw\"\n.globl px\n.hidden px\npx: .quad x\n\
         .section .rodata,\"a\"\n.long 1\n.text\n.globl get\nget: mov px(%rip), %rax\nret\n",
    );
    let script = t.write(
        "r.ld",
        "SECTIONS { . = SIZEOF_HEADERS; .data.rel.ro : { *(.data.rel.ro*) } .rodata : { *(.rodata*) }\n\
         .text : { *(.text*) } .data : { *(.data*) } }\n",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let lib = t.path("libr.so");
    Command::new(&lld)
        .args(["-shared", "-z", "relro", "-T"])
        .arg(&script)
        .arg(&obj)
        .arg("-o")
        .arg(&lib)
        .checked_output();
    let headers = Command::new("readelf").arg("-lW").arg(&lib).checked_output();
    let text = String::from_utf8_lossy(&headers.stdout);
    let loads: Vec<(u64, u64, bool)> = text
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .map(|line| {
            let words: Vec<&str> = line.split_whitespace().collect();
            let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap();
            (hex(words[2]), hex(words[5]), words[6..].contains(&"RW"))
        })
        .collect();
    for pair in loads.windows(2) {
        let ((address, size, writable), (next, _, next_writable)) = (pair[0], pair[1]);
        if writable && !next_writable {
            assert!((address + size - 1) / 0x1000 < next / 0x1000, "{text}");
        }
    }
}

/// GNU ld places an empty orphan `.rela.dyn` after an orphan note, the last
/// read-only contents, so the note inherits the AT() section's load offset
/// unaligned. Anchoring `.rela.dyn` before the note gave the note an
/// 8-aligned load address, split it and `.data` into a LOAD sharing the
/// code's page, and the program crashed.
#[test]
fn gnu_orphan_note_after_at_section_keeps_its_load_offset() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "n.s",
        ".globl _start\n.text\n_start: mov $60,%eax; mov $7,%edi; syscall\n.section .rodata,\"a\"\n.byte 1\n\
         .section .note.x,\"a\",@note\n.long 4,4,1; .ascii \"ABC\\0\"; .long 0\n.data\n.long 1\n",
    );
    let exe = link_ok(&t, "n", "SECTIONS { . = 0x400123; .text : AT(0xd00000) { *(.text) } }\n", &[]);
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(7));
}

/// A PT_PHDR must be mapped by a LOAD. ld.lld cannot allocate requested
/// headers below a section at address 0, and GNU ld refuses a PIE whose only
/// LOAD covers the PT_PHDR's addresses but not its bytes.
#[test]
fn uncovered_pt_phdr_is_refused() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source("p.s", ".globl _start\n.text\n_start: mov $60, %eax\nsyscall\n");
    let script = "PHDRS { phdr PT_PHDR PHDRS; text PT_LOAD; }\nSECTIONS { .text : { *(.text) } :text }\n";
    let error = link_err(&t, "p", script, &["-pie"]);
    assert!(error.contains("PHDR segment not covered by LOAD segment"), "{error}");
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let script = t.write("p.ld", script);
    let out = Command::new(&lld).arg("-T").arg(&script).arg(&obj).arg("-o").arg(t.path("q")).output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("could not allocate headers"));
}

/// A GNU PROVIDE that a later self-update reads still fires when another
/// assignment read the symbol in between: the self-update cannot define the
/// symbol first, so it starts from the PROVIDE's value.
#[test]
fn gnu_provide_read_before_its_self_update_still_fires() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("p.s", ".globl _start\n.text\n_start: ret\n.data\n.quad y9\n");
    let exe = link_ok(
        &t,
        "p",
        "PROVIDE(y9 = 1); s1 = y9; y9 += 4;\nSECTIONS { .text : { *(.text) } .data : { *(.data) } }\n",
        &[],
    );
    assert_eq!((sym(&exe, "s1"), sym(&exe, "y9")), (1, 5));
}

/// GNU ld applies an empty output section's ALIGN for the symbols it
/// assigns, and later assignments see the aligned `.`, even when the body
/// also moves `.` by nothing.
#[test]
fn gnu_removed_symbol_body_keeps_its_align_for_later_assignments() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("e.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    let script = "SECTIONS { .text : { *(.text) } . = 0x1001;\n\
                  .e2 : ALIGN(0x40) { y1 = 0; . += 0; } s0 = .; .data : { *(.data) } }\n";
    let exe = link_ok(&t, "e", script, &["-static"]);
    assert_eq!((sym(&exe, "y1"), sym(&exe, "s0")), (0x1040, 0x1040));
}

/// GNU ld moves `.` to a removed empty section's explicit address without
/// the ALIGN it would have applied, so the next section starts there.
#[test]
fn gnu_removed_addressed_section_moves_dot_unaligned() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("e.s", ".globl _start\n.text\n_start: ret\n");
    let script = "SECTIONS { . = 0x1000; .text : { *(.text) } .e3 . + 0x103 : ALIGN(0x10) { }\n\
                  . += 1; .e4 : { BYTE(1) } }\n";
    let exe = link_ok(&t, "e", script, &["-static"]);
    let e4 = section_table(&exe).into_iter().find(|(name, ..)| name == ".e4").unwrap();
    assert_eq!(e4.1, 0x1105);
}

/// A MEMORY expression may read a symbol whose assignment reads itself, the
/// overridable-default idiom: the self-read sees the earlier value, so
/// `DEFINED` is false until something else defines the symbol.
#[test]
fn memory_reads_a_self_referencing_symbol() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source("m.s", ".globl _start\n.text\n_start: ret\n");
    let memory = "MEMORY { FLASH (rx) : ORIGIN = 0x08000000 + bl, LENGTH = 128K - bl }\n\
                  SECTIONS { .text : { *(.text) } > FLASH }\n";
    let script = format!("bl = DEFINED(bl) ? bl : 0x800;\n{memory}");
    assert_eq!(sym(&link_ok(&t, "m", &script, &["-static"]), "_start"), 0x08000800);
    let script = format!("bl = 0x400; bl = bl + 0x400;\n{memory}");
    assert_eq!(sym(&link_ok(&t, "n", &script, &["-static"]), "_start"), 0x08000800);
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    // ld.lld keeps a PROVIDE another script expression reads, so DEFINED sees it.
    let script = t.write(
        "p.ld",
        "PROVIDE(base = 0x08004000);\nMEMORY { FLASH (rx) : ORIGIN = DEFINED(base) ? base : 0x08000000, \
         LENGTH = 64K }\nSECTIONS { .text : { *(.text) } > FLASH }\n",
    );
    let exe = t.path("p");
    Command::new(&lld).arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    assert_eq!(sym(&exe, "_start"), 0x08004000);
}

/// An ld.lld INSERT group that opens with an assignment still gives its
/// data-only section the anchor's write permission in the LOAD too.
#[test]
fn lld_insert_after_an_assignment_keeps_data_writable() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "w.s",
        ".globl _start\n.text\n_start: movl $1, w(%rip)\nmov w(%rip), %edi\nadd $41, %edi\nmov $60, %eax\nsyscall\n\
         .data\n.long 5\n.bss\n.zero 64\n",
    );
    let script = t.write("w.ld", "SECTIONS { foo = .; .myrw : { w = .; LONG(0) } } INSERT AFTER .bss;\n");
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("w");
    Command::new(&lld).arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42));
}

/// ld.lld clamps `-z common-page-size` to the maximum page size, so a RELRO
/// region a script ends with DATA_SEGMENT_RELRO_END stays below the next
/// writable LOAD instead of protecting its page.
#[test]
fn lld_common_page_size_above_max_is_clamped() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "c.s",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.section .data.rel.ro,\"aw\"\n.quad 2\n",
    );
    let script = t.write(
        "c.ld",
        "SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) }\n\
         . = DATA_SEGMENT_ALIGN(CONSTANT(MAXPAGESIZE), CONSTANT(COMMONPAGESIZE));\n\
         .data.rel.ro : { *(.data.rel.ro) } . = DATA_SEGMENT_RELRO_END(0, .);\n\
         .data : { *(.data) } . = DATA_SEGMENT_END(.); c = CONSTANT(COMMONPAGESIZE); }\n",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("c");
    Command::new(&lld)
        .args(["-shared", "-z", "common-page-size=0x10000", "-T"])
        .arg(&script)
        .arg(&obj)
        .arg("-o")
        .arg(&exe)
        .checked_output();
    assert_eq!(sym(&exe, "c"), 0x1000);
    let headers = readelf_ok(&["-lW"], &exe);
    let field = |kind: &str, index: usize| -> Vec<u64> {
        let rows = headers.lines().filter(|line| line.trim_start().starts_with(kind));
        rows.map(|line| {
            u64::from_str_radix(line.split_whitespace().nth(index).unwrap().trim_start_matches("0x"), 16).unwrap()
        })
        .collect()
    };
    let relro_end = field("GNU_RELRO", 2)[0] + field("GNU_RELRO", 5)[0];
    let writable_start = *field("LOAD", 2).iter().filter(|&&start| start > field("GNU_RELRO", 2)[0]).min().unwrap();
    assert!(relro_end <= writable_start, "{headers}");
}

/// ld.lld keeps an empty `.got` an INSERT names, with its write permission,
/// so a data-only section inserted after it stays writable in its LOAD.
#[test]
fn lld_insert_after_an_empty_got_keeps_data_writable() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "g.s",
        ".globl _start\n.text\n_start: movl $1, w(%rip)\nmov w(%rip), %edi\nadd $41, %edi\nmov $60, %eax\nsyscall\n\
         .data\n.long 5\n",
    );
    let script = t.write("g.ld", "SECTIONS { .myrw : { w = .; LONG(0) } } INSERT AFTER .got;\n");
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("g");
    Command::new(&lld).args(["-z", "norelro", "-T"]).arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42));
}

/// ld.lld places an output section's merged strings at the first statement
/// in script order that selects them, whatever the command-line order.
#[test]
fn lld_merged_strings_sit_at_their_first_script_statement() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let strings = |name: &str| format!(".section .rodata.str1.1,\"aMS\",@progbits,1\n.asciz \"from-{name}\"\n");
    let a = t.add_source("a.s", &format!(".globl _start\n.text\n_start: ret\n{}", strings("a")));
    let b = t.add_source("b.s", &strings("b"));
    let script = t.write(
        "m.ld",
        "SECTIONS { . = 0x1000; .text : { *(.text) }\n\
         .rodata : { start_b = .; *b.o(.rodata.str1.1) end_b = .; BYTE(0x7e) start_a = .; *a.o(.rodata.str1.1) } }\n",
    );
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("m");
    Command::new(&lld).arg("-T").arg(&script).arg(&a).arg(&b).arg("-o").arg(&exe).checked_output();
    assert_eq!(sym(&exe, "end_b") - sym(&exe, "start_b"), 14);
    assert_eq!(sym(&exe, "start_a"), sym(&exe, "end_b") + 1);
}

/// ld -r leaves `__start_`/`__stop_` of a section a script renames or
/// discards undefined, for the final link to settle, instead of refusing them.
#[test]
fn relocatable_bounds_of_a_moved_section_stay_undefined() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: lea __start_foo(%rip), %rax\nlea __stop_foo(%rip), %rdx\nret\n\
         .section foo,\"a\"\n.quad 1\n",
    );
    for (name, rule) in [("moved", ".rodata : { *(foo) }"), ("discarded", "/DISCARD/ : { *(foo) }")] {
        let script = t.write(&format!("{name}.ld"), format!("SECTIONS {{ .text : {{ *(.text) }} {rule} }}\n"));
        let out = t.path(&format!("{name}.o"));
        Command::new(bald_bfd_executable())
            .args(["-r", "-T"])
            .arg(&script)
            .arg(&obj)
            .arg("-o")
            .arg(&out)
            .checked_output();
        let symbols = readelf_ok(&["-sW"], &out);
        for bound in ["__start_foo", "__stop_foo"] {
            let line = symbols.lines().find(|line| line.ends_with(bound)).unwrap_or_else(|| panic!("{symbols}"));
            assert!(line.contains(" UND ") && line.contains("DEFAULT"), "{line}");
        }
    }
}

/// GNU ld pads code statement by statement: a symbol between two padding
/// statements starts a fresh no-op, so code may jump to it.
#[test]
fn code_padding_restarts_at_each_script_statement() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.section .text,\"ax\"\n_start: jmp mid\n.fill 12,1,0x90\n\
         .section .text.exit,\"ax\"\n.p2align 4\nmov $60, %eax\nmov $42, %edi\nsyscall\n",
    );
    for body in ["*(.text) . = ALIGN(4); mid = .; . = ALIGN(16);", "*(.text) . = ALIGN(4); mid = .;"] {
        let script = format!("SECTIONS {{ . = 0x10000; .text : {{ {body} *(.text.exit) }} }}\n");
        let exe = link_ok(&t, "pad", &script, &[]);
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42), "{body}");
    }
}

/// An INSERTed description named like a default one (`.rodata`) leaves the
/// default section's merged strings in place under GNU ld, and takes them
/// in under ld.lld; either way the string is still there to be read.
#[test]
fn inserted_rodata_keeps_merged_strings() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: lea msg(%rip), %rsi\nmov $1, %edi\nmov $6, %edx\nmov $1, %eax\nsyscall\n\
         xor %edi, %edi\nmov $60, %eax\nsyscall\n\
         .section .rodata.str1.1,\"aMS\",@progbits,1\nmsg: .asciz \"hello\\n\"\n\
         .section .rodata,\"a\"\n.quad 1\n.data\n.quad 2\n",
    );
    let script = t.write("i.ld", "SECTIONS { .rodata : { *(.rodata) } } INSERT AFTER .data;\n");
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for linker in [bald_bfd_executable(), lld] {
        let exe = t.path("i");
        Command::new(&linker).arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
        let run = Command::new(&exe).output().unwrap();
        assert_eq!(run.stdout, b"hello\n", "{}", linker.display());
    }
}

/// Only GNU ld's default script provides `__executable_start`: under a
/// replacing script a weak reference stays zero, and a strong one is undefined.
#[test]
fn replacing_script_leaves_executable_start_undefined() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let weak = t.add_source(
        "w.s",
        ".globl _start\n.text\n_start: ret\n.data\n.weak __executable_start\n.quad __executable_start\n",
    );
    let script =
        t.write("t.ld", "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } .data : { *(.data) } }\n");
    let exe = t.path("w");
    Command::new(bald_bfd_executable()).arg("-T").arg(&script).arg(&weak).arg("-o").arg(&exe).checked_output();
    assert!(symbol_value(&exe, "__executable_start").is_none_or(|value| value == 0));
    let data = readelf_ok(&["-x", ".data"], &exe);
    assert!(data.contains("00000000 00000000"), "{data}");
}

/// GNU ld keeps the previous section's LMA-to-VMA delta for a section that
/// `-Tdata` or `--section-start` places, as for any other without AT.
#[test]
fn section_start_keeps_the_inherited_load_delta() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.section .x,\"aw\"\n.quad 2\n");
    let script = "SECTIONS { . = 0x10000; .text : AT(0x90000) { *(.text) } .data : { *(.data) } .x : { *(.x) } }\n";
    for (name, flag) in [("tdata", "-Tdata=0x40000"), ("start", "--section-start=.x=0x40000")] {
        let exe = link_ok(&t, name, script, &[flag]);
        let loads = readelf_ok(&["-lW"], &exe);
        let load = loads.lines().find(|line| line.contains(" LOAD ") && line.contains("0x0000000000040000"));
        let load = load.unwrap_or_else(|| panic!("{flag}:\n{loads}"));
        assert!(load.contains("0x00000000000c0000"), "{flag}: {load}");
    }
}

/// ld.lld moves a linker-made section with an INSERTed description of its
/// name, as GNU ld does.
#[test]
fn lld_insert_moves_linker_made_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: .cfi_startproc\nmov $60, %eax\nmov $42, %edi\nsyscall\n.cfi_endproc\n.data\n.quad 2\n",
    );
    let script = t.write("i.ld", "SECTIONS { .eh_frame : { *(.eh_frame) } } INSERT AFTER .data;\n");
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    let exe = t.path("i");
    Command::new(&lld).arg("-T").arg(&script).arg(&obj).arg("-o").arg(&exe).checked_output();
    let sections = section_table(&exe);
    let addr = |name: &str| sections.iter().find(|(n, ..)| n == name).unwrap_or_else(|| panic!("{name}")).1;
    assert!(addr(".eh_frame") > addr(".data"), "{sections:?}");
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42));
}

/// An x86-64 IFUNC stub reaches its slot with a 32-bit displacement: slots a
/// script puts farther away are refused, as GNU ld refuses them, not wrapped.
#[test]
fn iplt_slots_out_of_reach_are_refused() {
    let Some(mut t) = object_fixture() else { return };
    t.add_source(
        "i.s",
        ".text\n.type impl,@function\nimpl: ret\n.type ifn,@gnu_indirect_function\nifn: lea impl(%rip), %rax\nret\n\
         .globl caller\ncaller: call ifn\nret\n",
    );
    let script = "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } .iplt : { *(.iplt) }\n\
                  .rela.dyn : { *(.rela.iplt) } . = 0x200000000; .got : { *(.got) *(.igot) }\n\
                  .got.plt : { *(.got.plt) *(.igot.plt) } .data : { *(.data) } }\n";
    let stderr = link_err(&t, "far", script, &["-static"]);
    assert!(stderr.contains("cannot reach"), "{stderr}");
}

/// GNU ld reverses a legacy `.ctors` list it puts in `.init_array` under
/// `-r` too, relocations included, so constructors keep their run order.
#[test]
fn relocatable_reverses_ctors_placed_in_init_array() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("c.s", ".text\n.globl f1, f2\nf1: ret\nf2: ret\n.section .ctors,\"aw\"\n.quad f1\n.quad f2\n");
    let out = link_ok(&t, "c.o", "SECTIONS { .init_array : { KEEP(*(.ctors)) } }\n", &["-r"]);
    let relocations = readelf_ok(&["-rW"], &out);
    let at = |name: &str| {
        let line = relocations.lines().find(|line| line.contains(" R_X86_64_64 ") && line.contains(name));
        line.unwrap_or_else(|| panic!("{name}:\n{relocations}")).split_whitespace().next().unwrap().to_string()
    };
    assert_eq!((at("f2"), at("f1")), ("0000000000000000".to_string(), "0000000000000008".to_string()));
}

/// An exported script alias keeps its target's section under --gc-sections.
#[test]
fn gc_keeps_the_target_of_an_exported_script_alias() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("l.s", ".section .text.impl,\"ax\"\n.globl impl\n.type impl,@function\nimpl: mov $42, %eax\nret\n");
    let map = t.write("v.map", "V { global: alias; local: *; };\n");
    let args = ["-shared", "--gc-sections", "--version-script", map.to_str().unwrap()];
    let lib = link_ok(&t, "alias.so", "alias = impl;\n", &args);
    let dynsym = readelf_ok(&["--dyn-syms", "-W"], &lib);
    let line = dynsym.lines().find(|line| line.contains(" alias@")).unwrap_or_else(|| panic!("{dynsym}"));
    assert!(!line.contains(" ABS "), "{line}");
}

/// GNU ld types a script symbol in a TLS section as TLS, valued at its
/// offset in the TLS block, when an input refers to it as TLS: the loader
/// then resolves those references to it. Without such a reference the
/// symbol keeps its address and no type.
#[test]
fn script_symbol_in_a_tls_section_is_thread_local() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("t.s", ".section .tdata,\"awT\",@progbits\n.globl tv\ntv: .quad 1\n.quad 2\n");
    let script = "SECTIONS { .tdata : { *(.tdata) tdata_end = .; } } INSERT AFTER .data;\n";
    let plain = link_ok(&t, "plain.so", script, &["-shared"]);
    t.add_source("r.s", ".text\n.globl f\nf: leaq tdata_end@tlsld(%rip), %rdi\n ret\n");
    let lib = link_ok(&t, "tls.so", script, &["-shared"]);
    for table in ["--dyn-syms", "--syms"] {
        let line = |library: &Path| {
            let symbols = readelf_ok(&[table, "-W"], library);
            symbols.lines().find(|line| line.ends_with(" tdata_end")).unwrap_or_else(|| panic!("{symbols}")).to_owned()
        };
        let referenced = line(&lib);
        assert!(referenced.contains("0000000000000010") && referenced.contains(" TLS "), "{table}: {referenced}");
        let unreferenced = line(&plain);
        assert!(unreferenced.contains(" NOTYPE "), "{table}: {unreferenced}");
        let tdata = section_table(&plain).into_iter().find(|section| section.0 == ".tdata").unwrap().1;
        assert_eq!(sym(&plain, "tdata_end"), tdata + 0x10, "{table}: {unreferenced}");
    }
}

/// An orphan `.tbss` that precedes `.tdata` would sit inside PT_TLS's file
/// image, so every thread would start with `.tdata`'s bytes in it.
#[test]
fn gnu_orphan_tbss_below_tdata_is_refused() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("t.s", ".section .tbss,\"awT\",@nobits\n.zero 8\n.section .tdata,\"awT\",@progbits\n.quad 1\n");
    let script = "SECTIONS { .text : { *(.text) } .data : { *(.data) } .bss : { *(.bss) } }\n";
    let error = link_err(&t, "tbss", script, &[]);
    assert!(error.contains("lies below the initialized TLS data"), "{error}");
}

/// A script's fill in a debug section survives `--compress-debug-sections`
/// and leaves the sections after it intact.
#[test]
fn compressed_debug_sections_keep_script_fill() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "d.s",
        ".globl _start\n.text\n_start: ret\n.section .debug_info,\"\",@progbits\n.fill 512,1,7\n\
         .section .debug_abbrev,\"\",@progbits\n.fill 512,1,9\n",
    );
    let script = "SECTIONS { .text : { *(.text) } .debug_info 0 : { FILL(0x55); *(.debug_info) . = . + 64; } }\n";
    let plain = link_ok(&t, "plain", script, &[]);
    let packed = link_ok(&t, "packed", script, &["--compress-debug-sections=zlib"]);
    assert!(readelf_ok(&["-SW"], &packed).contains(" .debug_info "), "missing .debug_info");
    for section in [".debug_info", ".debug_abbrev"] {
        let dump =
            |image: &Path| readelf_ok(&["-z", "-x", section], image).lines().skip(2).collect::<Vec<_>>().join("\n");
        assert_eq!(dump(&packed), dump(&plain), "{section}");
    }
}

/// Discarding the IFUNC slots leaves IRELATIVE records with nowhere to write:
/// refuse it rather than write them at address 0.
#[test]
fn discarding_ifunc_slots_is_refused() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "i.s",
        ".globl _start\n.type f, @gnu_indirect_function\n.text\nf: lea r(%rip), %rax\nret\nr: ret\n\
         _start: call f\nret\n",
    );
    let error = link_err(&t, "igot", "SECTIONS { /DISCARD/ : { *(.igot) } } INSERT BEFORE .text;\n", &[]);
    assert!(error.contains("discarded output section: `.igot'"), "{error}");
}

/// GNU ld runs an assignment that reads its own name only in its final phase,
/// so an alias taken before it keeps the input's value, section and type.
#[test]
fn alias_before_a_self_reading_assignment_keeps_the_input_definition() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("f.s", ".globl _start, f\n.text\n_start: ret\n.type f,@function\nf: nop\nret\n.data\n.quad a, b\n");
    let out =
        link_ok(&t, "alias", "SECTIONS { .text : { *(.text) } a = f; f = f + 1; b = f; .data : { *(.data) } }\n", &[]);
    let symbols = readelf_ok(&["-sW"], &out);
    let symbol = |name: &str| {
        let line =
            symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap_or_else(|| panic!("{symbols}"));
        line.split_whitespace().map(str::to_owned).collect::<Vec<_>>()
    };
    let (a, f, b) = (symbol("a"), symbol("f"), symbol("b"));
    let f_value = u64::from_str_radix(&f[1], 16).unwrap();
    assert_eq!(u64::from_str_radix(&a[1], 16).unwrap() + 1, f_value, "{symbols}");
    assert_eq!((a[3].as_str(), a[6].as_str()), ("FUNC", "1"), "{symbols}");
    assert_eq!((b[1].as_str(), b[3].as_str(), b[6].as_str()), (f[1].as_str(), "FUNC", "ABS"), "{symbols}");
}

/// ld.lld drops the commands of `/DISCARD/`: a `.` assignment or an ASSERT
/// there leaves the location counter alone.
#[test]
fn lld_discard_commands_leave_the_location_counter() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    for body in ["ASSERT(1, \"never\");", ". = . + 0x10;", ". = ALIGN(16);"] {
        let script = format!(
            "SECTIONS {{ . = 0x1000; .text : {{ *(.text) }} /DISCARD/ : {{ {body} }} .data : {{ *(.data) }} }}\n"
        );
        let exe = link_ok(&t, "discard", &script, &["-flavor", "ld.lld", "--no-fork"]);
        let data = section_table(&exe).iter().find(|s| s.0 == ".data").map(|s| s.1);
        assert_eq!(data, Some(0x1001), "{body}");
    }
}

/// A description that only reserves space takes the MEMORY region its
/// attributes select, as GNU ld gives it once the reservation allocates it.
#[test]
fn reserved_space_takes_the_region_its_attributes_select() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    let exe = link_ok(
        &t,
        "reserve",
        "MEMORY { R (rwx) : ORIGIN = 0x40000, LENGTH = 1M }\n\
         SECTIONS { .text : { *(.text) } .e : { x = .; . = . + 0x20; } .data : { *(.data) } }\n",
        &[],
    );
    assert_eq!(sym(&exe, "x"), 0x40001);
    let table = section_table(&exe);
    let address = |name: &str| table.iter().find(|s| s.0 == name).map(|s| s.1);
    assert_eq!((address(".e"), address(".data")), (Some(0x40001), Some(0x40021)), "{table:?}");
}

/// GNU ld defines `__ehdr_start` after it evaluates the script, and
/// `__executable_start` only in its default script, so a replacing script
/// cannot read them; the image base is not their value.
#[test]
fn gnu_script_cannot_read_the_header_symbols() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad x, __ehdr_start\n");
    for name in ["__ehdr_start", "__executable_start"] {
        let script = format!(
            "SECTIONS {{ . = 0x10000 + SIZEOF_HEADERS; .text : {{ *(.text) }} .data : {{ *(.data) }} x = {name}; }}\n"
        );
        let error = link_err(&t, "header", &script, &[]);
        assert!(error.contains(&format!("undefined symbol `{name}` in a script expression")), "{error}");
    }
}

/// ld.lld's INSERT moves only the output descriptions: the script's other
/// commands stay at the end of SECTIONS.
#[test]
fn lld_insert_moves_only_output_descriptions() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .orw,\"aw\"\n.byte 2\n.data\n.quad 1\n");
    let insert = t.write("orw.ld", "SECTIONS { . = 0x50000; .orw : { *(.orw) } x = .; } INSERT AFTER .text;\n");
    let exe = link_ok(
        &t,
        "insert",
        "SECTIONS { . = 0x10000; .text : { *(.text) } . = ALIGN(0x1000); .data : { *(.data) } .bss : { *(.bss) } }\n",
        &["-flavor", "ld.lld", "--no-fork", "-T", insert.to_str().unwrap()],
    );
    let table = section_table(&exe);
    let address = |name: &str| table.iter().find(|s| s.0 == name).map(|s| s.1);
    assert_eq!((address(".orw"), address(".data")), (Some(0x10001), Some(0x11000)), "{table:?}");
    assert_eq!(sym(&exe, "x"), 0x50000);
}

/// ld.lld keeps an empty description an expression names, so an orphan that
/// ranks before it is placed ahead of it rather than behind it.
#[test]
fn lld_orphan_precedes_an_empty_section_kept_by_addr() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .rodata,\"a\"\n.long 1\n.data\n.quad 1\n");
    let exe = link_ok(
        &t,
        "kept",
        "MEMORY { R (rwx) : ORIGIN = 0x40000, LENGTH = 1M }\n\
         SECTIONS { .text : { *(.text) } .e : { *(.nothing) } e_a = ADDR(.e); .data : { *(.data) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let table = section_table(&exe);
    let address = |name: &str| table.iter().find(|s| s.0 == name).map(|s| s.1).unwrap();
    assert!(address(".rodata") < address(".e"), "{table:?}");
    assert_eq!(sym(&exe, "e_a"), address(".e"));
}

/// ld.lld declares a name a constrained description assigns only once the
/// description is kept: a dropped body leaves no undefined weak behind,
/// in `.symtab` or, for a shared object, in `.dynsym`.
#[test]
fn lld_dropped_only_if_body_leaves_no_symbol() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .rodata,\"a\"\n.quad 1\n");
    let script = "SECTIONS { . = 0x10000; .text : { *(.text) }\n\
                  .m : ONLY_IF_RW { *(.rodata) q3 = .; } .m : ONLY_IF_RO { *(.rodata) q2 = .; } }\n";
    for (name, extra) in [("onlyif_exe", None), ("onlyif_so", Some("-shared"))] {
        let mut args = vec!["-flavor", "ld.lld", "--no-fork"];
        args.extend(extra);
        let out = link_ok(&t, name, script, &args);
        let table = readelf_ok(&["-sW"], &out);
        let named = |symbol: &str| table.lines().any(|line| line.split_whitespace().last() == Some(symbol));
        assert!(named("q2") && !named("q3"), "{table}");
    }
}

/// Merged strings that lead an output description give it their type, as
/// raw inputs do: a build ID placed after them leaves it PROGBITS, with no
/// PT_NOTE reading the strings as notes.
#[test]
fn merged_strings_type_an_output_before_a_build_id() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .rodata.str1.1,\"aMS\",@progbits,1\n.asciz \"not a note\"\n",
    );
    let exe = link_ok(
        &t,
        "merged_note",
        "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) }\n\
         .rodata : { *(.rodata .rodata.*) *(.note.gnu.build-id) } }\n",
        &["--build-id"],
    );
    let sections = readelf_ok(&["-SW"], &exe);
    let rodata = sections.lines().find(|line| line.contains(" .rodata ")).unwrap();
    assert!(rodata.contains("PROGBITS"), "{sections}");
    assert!(!readelf_ok(&["-lW"], &exe).contains("NOTE"));
}

/// An implicit script's alias of a library's function in a PIE is the function's PLT
/// entry, which moves with the image: a word holding it needs a RELATIVE
/// relocation, as GNU ld gives it.
#[test]
fn gnu_pie_alias_of_a_library_function_is_relocated() {
    let Some(mut lib) = TestDir::x86_64() else { return };
    lib.add_source("lib.s", ".text\n.globl dfunc\n.type dfunc,@function\ndfunc: ret\n");
    let library = lib.link_ok(&["-shared"]);
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".text\n.globl _start\n_start: call dfunc@PLT\n call afunc@PLT\n ret\n.data\n.quad afunc\n");
    let alias = t.write("alias.ld", "afunc = dfunc;\n");
    let exe = t.link_ok(&["-pie", library.to_str().unwrap(), alias.to_str().unwrap()]);
    let relocations = readelf_ok(&["-rW"], &exe);
    let value = format!("{:x}", sym(&exe, "afunc"));
    assert!(
        relocations.lines().any(|line| line.contains("R_X86_64_RELATIVE") && line.trim_end().ends_with(&value)),
        "{relocations}"
    );
}

/// lld leaves `tbeg = .` in a TLS section untyped, so a data word holding it
/// gets its address even when code refers to it as TLS.
#[test]
fn lld_untyped_tls_script_symbol_words_hold_addresses() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: mov %fs:tbeg@tpoff, %rax\n ret\n.data\n.quad tbeg\n\
         .section .tdata,\"awT\"\n.quad 1\n",
    );
    let exe = link_ok(
        &t,
        "tlsword",
        "SECTIONS { .text : { *(.text) } . = ALIGN(0x1000); .tdata : { tbeg = .; *(.tdata) } .data : { *(.data) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let address = sym(&exe, "tbeg");
    assert_ne!(address, 0);
    assert_eq!(contents(&exe, ".data"), address.to_le_bytes());
}

/// Each input description's SHF_LINK_ORDER sections sort among themselves,
/// as in GNU ld and lld: two tables in one output section stay apart, even
/// with nothing between their descriptions.
#[test]
fn link_order_tables_of_separate_descriptions_stay_apart() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "lo.s",
        ".globl _start\n.section .text.f,\"ax\"\n_start: .byte 0xf0\n.section .text.g,\"ax\"\n.byte 0x90\n\
         .section .text.h,\"ax\"\n.byte 0xcc\n\
         .section meta,\"ao\",@progbits,.text.f\n.byte 0xf\n.section meta,\"ao\",@progbits,.text.g\n.byte 9\n\
         .section meta,\"ao\",@progbits,.text.h\n.byte 0xc\n\
         .section pfe,\"ao\",@progbits,.text.g\n.byte 2\n.section pfe,\"ao\",@progbits,.text.f\n.byte 1\n",
    );
    for (name, flavor) in [("lo_gnu", &[][..]), ("lo_lld", &["-flavor", "ld.lld", "--no-fork"][..])] {
        let exe = link_ok(
            &t,
            name,
            "SECTIONS { .text : { *(.text.h) *(.text.f) *(.text.g) } .m : { *(meta) *(pfe) } }\n",
            flavor,
        );
        assert_eq!(contents(&exe, ".m"), [0xc, 0xf, 9, 1, 2], "{name}");
    }
}

/// ld.lld's `. |= n` combines the location counter's address with `n` and
/// moves there, as `. = . | n` does: the section's address is not added
/// twice.
#[test]
fn lld_bitwise_assignment_to_dot_moves_to_the_address() {
    let Some(t) = object_fixture() else { return };
    for op in [". |= 0x100;", ". = . | 0x100;"] {
        let exe = link_ok(
            &t,
            "dotor",
            &format!("SECTIONS {{ .text 0x800 : {{ *(.text) }} .data 0x1000 : {{ *(.data) {op} x = .; }} }}\n"),
            &["-flavor", "ld.lld", "--no-fork"],
        );
        assert_eq!(sym(&exe, "x"), 0x1108, "{op}");
    }
}

/// ld.lld defines the bounds of an init array the link lacks at the start
/// of `.text`, so PC-relative references to them stay in range.
#[test]
fn lld_missing_array_bounds_sit_at_text() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: lea __preinit_array_start(%rip), %rax\n lea __init_array_end(%rip), %rax\n ret\n",
    );
    let exe =
        link_ok(&t, "arrays", "SECTIONS { .text 0x90000000 : { *(.text) } }\n", &["-flavor", "ld.lld", "--no-fork"]);
    assert_eq!(sym(&exe, "__preinit_array_start"), 0x9000_0000);
    assert_eq!(sym(&exe, "__init_array_end"), 0x9000_0000);
}

/// GNU ld and ld.lld define `__start_SEC` when an object or a script value
/// reads it, and DEFINED then holds; a name only DEFINED mentions stays
/// undefined.
#[test]
fn defined_sees_start_stop_bounds_the_link_references() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let r = t.obj("r.s", ".globl _start\n.text\n_start: .quad __start_bar\n.section bar,\"aw\"\n.quad 1\n", &[]);
    let n = t.obj("n.s", ".globl _start\n.text\n_start: ret\n.section bar,\"aw\"\n.quad 1\n", &[]);
    let layout = "SECTIONS { .text : { *(.text) } bar : { *(bar) } .data : { *(.data) } ";
    for flavor in [&["-flavor", "ld.bfd"][..], &["-flavor", "ld.lld", "--no-fork"]] {
        for (object, extra, expected) in [(&r, "", 1), (&n, "", 2), (&n, "s1 = __stop_bar - __start_bar;", 1)] {
            let script = format!("{layout}d1 = DEFINED(__start_bar) ? 1 : 2; {extra} }}\n");
            let mut args = flavor.to_vec();
            args.push(object.to_str().unwrap());
            let exe = link_ok(&t, "startdef", &script, &args);
            assert_eq!(sym(&exe, "d1"), expected, "{flavor:?} {object:?} {extra}");
        }
    }
}

/// GNU ld places an orphan `.bss` before a section whose only size comes
/// from moving `.`, even beside an input pattern nothing matched, so an
/// `end` after the stack stays above `.bss`.
#[test]
fn gnu_orphan_bss_precedes_a_stack_sized_by_dot() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.bss\n.zero 16\n.section .noinit,\"aw\",@nobits\n.zero 4\n",
    );
    for stack in ["{ *(.stack) . += 0x100; }", "(NOLOAD) : { . += 0x100; *(.stack) }"] {
        let stack = if stack.starts_with('{') { format!(": {stack}") } else { stack.to_owned() };
        let script = format!(
            "SECTIONS {{ . = 0x8000; .text : {{ *(.text) }} .data : {{ *(.data) }} .stack {stack} end = .; }}\n"
        );
        let exe = link_ok(&t, "stack", &script, &["-flavor", "ld.bfd"]);
        let bss = section_table(&exe).into_iter().find(|s| s.0 == ".bss").map(|s| s.1);
        assert_eq!(bss, Some(0x8009), "{stack}");
        assert_eq!(sym(&exe, "end"), 0x811d, "{stack}");
    }
}

/// ld.lld exempts only an OVERLAY's members from its address overlap check:
/// a NOLOAD section placed on top of `.text` is an error, not an overlay.
#[test]
fn lld_section_on_top_of_text_is_an_overlap() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    let error = link_err(
        &t,
        "ontop",
        "SECTIONS { .text 0x400000 : { *(.text) } .data 0x400000 (NOLOAD) : { *(.data .bss) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert!(error.contains("overlaps"), "{error}");
}

/// GNU ld's lexer ends a section pattern at a byte names cannot hold, even
/// inside an unclosed `[`: the statements after it stay statements.
#[test]
fn gnu_open_bracket_pattern_ends_at_its_parenthesis() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .a.b,\"a\"\n.byte 6\n.section \"[br]\",\"a\"\n.byte 5\n",
    );
    let exe = link_ok(
        &t,
        "bracket",
        "SECTIONS { .text : { *(.text) } .o1 : { *(\\[zz) } .rest : { *(.a.b) } .r2 : { *([[]br]) } }\n",
        &["-flavor", "ld.bfd"],
    );
    assert_eq!(contents(&exe, ".rest"), [6]);
    assert_eq!(contents(&exe, ".r2"), [5]);
}

/// Whether a script symbol moves with a PIE follows the branch its
/// condition takes in the image: sections lie apart, so a condition on
/// their distance holds, `flag` is the absolute 0x10 and `moved` is an
/// address that needs its RELATIVE.
#[test]
fn gnu_pie_script_symbol_relocates_as_its_taken_branch() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.globl words\nwords: .quad flag\n.quad moved\n");
    let exe = link_ok(
        &t,
        "branch",
        "SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } .data : { *(.data) }\n\
         flag = (ADDR(.data) - ADDR(.text)) ? 0x10 : .;\n\
         moved = (ADDR(.data) - ADDR(.text)) ? ADDR(.data) : 0x10; }\n",
        &["-flavor", "ld.bfd", "-pie", "--no-dynamic-linker"],
    );
    assert_eq!(sym(&exe, "flag"), 0x10);
    let relocations = String::from_utf8(Command::new("readelf").arg("-rW").arg(&exe).checked_output().stdout).unwrap();
    let relative: Vec<&str> = relocations.lines().filter(|line| line.contains("R_X86_64_RELATIVE")).collect();
    assert_eq!(relative.len(), 1, "{relocations}");
    assert!(relative[0].trim_end().ends_with(&format!("{:x}", sym(&exe, "moved"))), "{relocations}");
}

/// SHF_LINK_ORDER tables follow the linked sections' addresses: GNU ld
/// sorts by load address, ld.lld by run-time address, whatever the order
/// of the output sections in the script.
#[test]
fn link_order_sorts_by_the_address_each_linker_uses() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "lo.s",
        ".globl _start\n.section .text.f,\"ax\"\n_start: .byte 0xf0\n.section .text.g,\"ax\"\n.byte 0x90\n\
         .section .text.h,\"ax\"\n.byte 0xcc\n\
         .section meta,\"ao\",@progbits,.text.f\n.byte 0xf\n.section meta,\"ao\",@progbits,.text.g\n.byte 9\n\
         .section meta,\"ao\",@progbits,.text.h\n.byte 0xc\n",
    );
    let script = "SECTIONS { . = 0x10000; .tg : { *(.text.g) } .tf 0x500 : AT(0x15000) { *(.text.f) }\n\
                  .th : { *(.text.h) } meta : { *(meta) } }\n";
    let exe = link_ok(&t, "lo_lma", script, &["-flavor", "ld.bfd"]);
    assert_eq!(contents(&exe, "meta"), [9, 0xf, 0xc]);
    let exe = link_ok(&t, "lo_vma", script, &["-flavor", "ld.lld", "--no-fork"]);
    assert_eq!(contents(&exe, "meta"), [0xf, 0xc, 9]);
}

/// ld.lld refuses a hidden script symbol that a shared library needs: the
/// loader cannot bind the library's reference to it.
#[test]
fn lld_hidden_script_symbol_referenced_by_a_library_is_refused() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("lib.s", ".text\n.globl libf\nlibf: jmp cbh@PLT\n");
    let lib = link_ok(&t, "lib.so", "SECTIONS { .text : { *(.text) } }\n", &["-shared"]);
    let Some(mut m) = TestDir::x86_64() else { return };
    m.add_source("m.s", ".globl _start, myf\n.text\n_start: call libf@PLT\nmyf: ret\n");
    let lib = lib.to_str().unwrap();
    for script in ["PROVIDE_HIDDEN(cbh = myf);\n", "HIDDEN(cbh = myf);\n"] {
        let error = link_err(&m, "hidden", script, &["-flavor", "ld.lld", "--no-fork", "-pie", lib]);
        assert!(error.contains("non-exported symbol 'cbh'"), "{error}");
    }
}

/// ld types `.init_array` by its name: a script description fed only from
/// `.ctors` still takes the orphan `.init_array` inputs, so the dynamic
/// tags cover every constructor.
#[test]
fn gnu_init_array_of_ctors_takes_the_orphan_init_array() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .ctors,\"aw\"\n.quad 1\n\
         .section .init_array,\"aw\",@init_array\n.quad 3\n",
    );
    let exe = link_ok(
        &t,
        "ctors",
        "SECTIONS { .text 0x401000 : { *(.text) } .init_array : { *(.ctors) } }\n",
        &["-flavor", "ld.bfd"],
    );
    let arrays: Vec<_> = section_table(&exe).into_iter().filter(|(name, ..)| name == ".init_array").collect();
    assert_eq!(arrays.len(), 1, "{arrays:?}");
    assert_eq!(arrays[0].2, 16);
}

/// An orphan after `.tbss` that only inherits its `:tls` header stays out
/// of PT_TLS: the template's file bytes would otherwise run into `.data`,
/// and every thread's `.tbss` would start with those bytes, not zeros.
#[test]
fn orphan_after_tbss_stays_out_of_pt_tls() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .tdata,\"awT\"\n.long 1\n\
         .section .tbss,\"awT\",@nobits\n.zero 64\n.data\n.quad 5\n",
    );
    let script = "PHDRS { text PT_LOAD FILEHDR PHDRS; data PT_LOAD; tls PT_TLS; }\n\
                  SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } :text . = ALIGN(0x1000);\n\
                  .tdata : { *(.tdata) } :data :tls .tbss : { *(.tbss) } :data :tls }\n";
    for (name, flavor) in [("tls_gnu", &[][..]), ("tls_lld", &["-flavor", "ld.lld", "--no-fork"][..])] {
        let exe = link_ok(&t, name, script, flavor);
        let phdrs = readelf_ok(&["-lW"], &exe);
        let tls = phdrs.lines().find(|line| line.trim_start().starts_with("TLS")).unwrap();
        assert_eq!(tls.split_whitespace().nth(4), Some("0x000004"), "{name}: {phdrs}");
    }
}

/// GNU ld moves `.` to an OVERLAY's end only after its last member: an
/// orphan placed after a member follows that member, and what comes after
/// the overlay still starts past its largest member.
#[test]
fn gnu_orphan_among_overlay_members_follows_its_member() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .ov1,\"ax\"\n.zero 0x20\n.section .ov2,\"ax\"\n.zero 8\n\
         .section .rodata,\"a\"\n.balign 16\n.long 1\n.data\n.quad 2\n",
    );
    let exe = link_ok(
        &t,
        "overlay",
        "SECTIONS { . = 0x10000; .text : { *(.text) }\n\
         OVERLAY 0x20000 : AT (0x30000) { .ov1 { *(.ov1) } .ov2 { *(.ov2) } .ov4 { *(.nothing) } }\n\
         .data : { *(.data*) } }\n",
        &["-flavor", "ld.bfd"],
    );
    let secs = section_table(&exe);
    let addr = |name: &str| secs.iter().find(|(n, ..)| n == name).map(|s| s.1).unwrap();
    assert_eq!((addr(".rodata"), addr(".data")), (0x20010, 0x20020), "{secs:?}");
}

/// GNU ld defines a present section's `__start_`/`__stop_` bounds before
/// PROVIDEs run, so a PROVIDE of one stays unused and a PIE still
/// relocates the section address.
#[test]
fn gnu_section_bound_outranks_provide() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section foo,\"aw\"\n.quad 7\n.data\n.quad __start_foo\n");
    let exe = link_ok(
        &t,
        "bound",
        "PROVIDE(__start_foo = 0x111);\nSECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } . = ALIGN(0x1000);\n\
         .data : { *(.data) } foo : { *(foo) } }\n",
        &["-flavor", "ld.bfd", "-pie", "--no-dynamic-linker"],
    );
    let foo = section_table(&exe).into_iter().find(|(name, ..)| name == "foo").unwrap().1;
    assert_eq!(sym(&exe, "__start_foo"), foo);
    let relocations = String::from_utf8(Command::new("readelf").arg("-rW").arg(&exe).checked_output().stdout).unwrap();
    let relative = format!("{foo:x}");
    assert!(
        relocations.lines().any(|line| line.contains("R_X86_64_RELATIVE") && line.trim_end().ends_with(&relative)),
        "{relocations}"
    );
}

/// An OVERWRITE_SECTIONS-only script keeps ld.lld's default layout, so the
/// linker still defines `_etext`, `_edata`, `_end` and the like.
#[test]
fn lld_overwrite_only_script_keeps_reserved_symbols() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad _etext, _edata, _end, __bss_start\n");
    let exe =
        link_ok(&t, "overwrite", "OVERWRITE_SECTIONS { .text : { *(.text) } }\n", &["-flavor", "ld.lld", "--no-fork"]);
    let data = section_table(&exe).into_iter().find(|(name, ..)| name == ".data").unwrap();
    assert_eq!(sym(&exe, "_edata"), data.1 + data.2);
    assert_ne!(sym(&exe, "_etext"), 0);
}

/// ld.lld's built-in layout under an OVERWRITE_SECTIONS-only script always
/// maps the headers, even when `-Ttext` leaves no room below the code.
#[test]
fn lld_overwrite_only_script_with_ttext_maps_the_headers() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    let exe = link_ok(
        &t,
        "ttext",
        "OVERWRITE_SECTIONS { .data : { *(.data) } }\n",
        &["-flavor", "ld.lld", "--no-fork", "-Ttext=0x30000000", "-dynamic-linker", "/lib/ld.so"],
    );
    let headers = readelf_ok(&["-lW"], &exe);
    let rows = |kind: &str| -> Vec<Vec<u64>> {
        let rows = headers.lines().filter(|line| line.split_whitespace().next() == Some(kind));
        rows.map(|line| {
            (line.split_whitespace().skip(1).take(5))
                .map(|field| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap())
                .collect()
        })
        .collect()
    };
    let phdr = rows("PHDR")[0][1];
    assert!(rows("LOAD").iter().any(|load| load[0] == 0 && load[1] <= phdr && phdr < load[1] + load[4]), "{headers}");
}

/// Under an OVERWRITE_SECTIONS-only script with a large max page size, the
/// RELRO region stops where the writable data starts instead of running to
/// the end of that page, which made the first write to `.data` fault.
#[test]
fn lld_overwrite_only_script_relro_stops_before_data() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".section .data.rel.ro,\"aw\"\n.quad 1\n.data\n.quad 2\n");
    let exe = link_ok(
        &t,
        "relro",
        "OVERWRITE_SECTIONS { .data : { *(.data) } }\n",
        &["-flavor", "ld.lld", "--no-fork", "-shared", "-z", "max-page-size=0x200000"],
    );
    let headers = readelf_ok(&["-lW"], &exe);
    let relro = headers.lines().find(|line| line.trim_start().starts_with("GNU_RELRO")).unwrap();
    let field = |index: usize| {
        u64::from_str_radix(relro.split_whitespace().nth(index).unwrap().trim_start_matches("0x"), 16).unwrap()
    };
    let data = section_table(&exe).into_iter().find(|(name, ..)| name == ".data").unwrap();
    assert!(field(2) + field(5) <= data.1, "{headers}");
}

/// LLD gives a section that only moves `.` the write permission of the
/// section before it: padding after code stays read-only instead of turning
/// the code's LOAD into a writable one.
#[test]
fn lld_padding_after_code_keeps_the_code_read_only() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n");
    let exe = link_ok(
        &t,
        "pad",
        "SECTIONS { . = 0x10000; .text : { *(.text) } .pad : { . = ALIGN(0x1000); } .data : { *(.data) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let headers = readelf_ok(&["-lW"], &exe);
    for load in headers.lines().filter(|line| line.trim_start().starts_with("LOAD")) {
        assert!(!(load.contains('W') && load.contains('E')), "{headers}");
    }
}

/// A top-level assignment moves GNU's default region cursor to `.`: an
/// emptied description with no region starts there, not at address 0, and
/// so does a following section whose address is `ALIGN(16)`.
#[test]
fn gnu_emptied_section_starts_at_the_default_region_cursor() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.section .stack,\"aw\",@nobits\n.zero 64\n",
    );
    let exe = link_ok(
        &t,
        "heap",
        "MEMORY { ROM (rx) : ORIGIN = 0x10000, LENGTH = 0x100000\n RAM (rw!x) : ORIGIN = 0x600000, LENGTH = 0x10000 }\n\
         SECTIONS { .text : { *(.text) } > ROM .data : { *(.data) } > RAM _edata = .;\n\
         .heap (NOLOAD) : { __heap_start = .; *(.heap*) }\n\
         .stack ALIGN(16) (NOLOAD) : { *(.stack) } > RAM }\n",
        &["-flavor", "ld.bfd"],
    );
    assert_eq!(sym(&exe, "__heap_start"), 0x600008);
    let stack = section_table(&exe).into_iter().find(|(name, ..)| name == ".stack").unwrap();
    assert_eq!(stack.1, 0x600010);
}

/// Without an address, a description's `AT>` region is its VMA region too:
/// an emptied one that assigns a symbol leaves `.` there.
#[test]
fn gnu_emptied_section_with_only_an_lma_region_moves_dot_there() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .db,\"aw\"\n.quad 1\n");
    let exe = link_ok(
        &t,
        "at",
        "MEMORY { ROM (rx) : ORIGIN = 0x10000, LENGTH = 0x100000\n RAM2 (rw) : ORIGIN = 0x610000, LENGTH = 0x8000 }\n\
         SECTIONS { .text : { *(.text) } > ROM .ra : { ra_end = .; *(.nothing) } AT> RAM2\n\
         sym = .; .db ALIGN(0x10) : { *(.db) } > RAM2\n\
         .e : { . += 1; } AT> ROM .f ALIGN(16) : { BYTE(1) } > ROM }\n",
        &["-flavor", "ld.bfd"],
    );
    assert_eq!(sym(&exe, "sym"), 0x610000);
    let db = section_table(&exe).into_iter().find(|(name, ..)| name == ".db").unwrap();
    assert_eq!(db.1, 0x610000);
}

/// Under `--gc-sections`, GNU follows a script alias of a section marker
/// (`st2 = __start_cust2;`) to the sections the marker selects when live
/// code references the alias (an implicit script; GNU refuses it under -T).
#[test]
fn gnu_gc_keeps_sections_a_script_alias_of_their_marker_selects() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: lea st2(%rip), %rax\nret\n.section cust2,\"aw\"\n.long 2\n");
    let script = t.write("alias.ld", "st2 = __start_cust2;\n");
    let (exe, output) = t.link(&["-flavor", "ld.bfd", "--gc-sections", script.to_str().unwrap()]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let cust = section_table(&exe).into_iter().find(|(name, ..)| name == "cust2").unwrap();
    assert_eq!(sym(&exe, "st2"), cust.1);
}

/// LLD removes a leading /DISCARD/ before placing orphans, so they still
/// follow the script's image-start assignment instead of landing at 0.
#[test]
fn lld_orphans_follow_the_image_start_after_a_leading_discard() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .foo,\"a\"\n.quad 1\n.section .gone,\"a\"\n.quad 2\n",
    );
    let exe = link_ok(
        &t,
        "discard",
        "SECTIONS { /DISCARD/ : { *(.gone) } . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let foo = section_table(&exe).into_iter().find(|(name, ..)| name == ".foo").unwrap();
    assert!(foo.1 >= 0x400000, "{foo:?}");
}

/// GNU inserts BEFORE `.init` after the statement before it, ahead of the
/// default script's page alignment: a writable section stays out of the
/// code's LOAD instead of making it writable.
#[test]
fn gnu_insert_before_init_keeps_code_out_of_a_writable_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .init,\"ax\"\nret\n.section .myrw,\"aw\"\n.long 6\n",
    );
    let exe = link_ok(
        &t,
        "init",
        "SECTIONS { .myrw : { *(.myrw) } } INSERT BEFORE .init;\n",
        &["-flavor", "ld.bfd", "-z", "separate-code"],
    );
    let headers = readelf_ok(&["-lW"], &exe);
    for load in headers.lines().filter(|line| line.trim_start().starts_with("LOAD")) {
        assert!(!(load.contains('W') && load.contains('E')), "{headers}");
    }
}

/// LLD puts the copy storage for a shared library's data where the script
/// puts `.bss` inputs, even in an output not named `.bss`, so it lies in
/// that output and below `_end`.
#[test]
fn lld_copy_storage_lands_in_the_script_bss_output() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let lib = t.obj("lib.s", ".data\n.globl darr\n.type darr,@object\n.size darr,256\ndarr: .zero 256\n", &[]);
    let so = t.path("libx.so");
    Command::new("cc").args(["-shared", "-nostdlib", "-o"]).arg(&so).arg(&lib).checked_output();
    t.add_source("m.s", ".text\n.globl _start\n_start: movl darr, %eax\n ret\n.bss\n.zero 8\n");
    let exe = link_ok(
        &t,
        "copy",
        "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text*) } . = ALIGN(0x1000);\n\
         .dynamic : { *(.dynamic) } .got : { *(.got) *(.got.plt) } .data : { *(.data*) }\n\
         .mybss : { bss_start = .; *(.bss .bss.*) *(COMMON) bss_stop = .; } _end = .; }\n",
        &["-flavor", "ld.lld", "--no-fork", so.to_str().unwrap()],
    );
    let darr = sym(&exe, "darr");
    let (_, addr, size) = section_table(&exe).into_iter().find(|(name, ..)| name == ".mybss").unwrap();
    assert!(sym(&exe, "bss_start") <= darr && darr + 256 <= addr + size, "{}", readelf_ok(&["-SsW"], &exe));
    assert!(darr + 256 <= sym(&exe, "_end"));
}

/// A PHDRS LOAD whose AT() lies below its first section's load address is
/// padded out to it, as in BFD; the padding is no page multiple, so the
/// segments after it moved off their page congruence and the kernel
/// refused to map the program. Every LOAD keeps `p_offset ≡ p_vaddr`, and
/// the program runs, as GNU ld 2.44's does.
#[test]
fn phdrs_at_padding_keeps_loads_page_congruent() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("at.s", ".globl _start\n.text\n_start: mov $60, %eax\n xor %edi, %edi\n syscall\n.data\n.long 42\n");
    let exe = link_ok(
        &t,
        "at",
        "PHDRS { a PT_LOAD; b PT_LOAD AT(0x5000); }\n\
         SECTIONS { . = 0x10000; .text : { *(.text*) } :a . = 0x20018; .data : { *(.data) } :b }\n",
        &["-flavor", "ld.bfd"],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    for load in phdrs.lines().filter(|l| l.trim_start().starts_with("LOAD")) {
        let hex = |at: usize| {
            u64::from_str_radix(load.split_whitespace().nth(at).unwrap().trim_start_matches("0x"), 16).unwrap()
        };
        assert_eq!(hex(1) % 0x1000, hex(2) % 0x1000, "{phdrs}");
    }
    let run = Command::new(&exe).output().unwrap();
    assert_eq!(run.status.code(), Some(0));
}

/// LLD writes out the space a filled description only reserves (`.heap :
/// { FILL(0xAA); . = . + 0x10; }`), in its fill pattern: painted stacks
/// and binary images read the pattern, where a NOBITS section read zeros.
#[test]
fn lld_filled_reservation_keeps_its_fill_bytes() {
    let Some(t) = object_fixture() else { return };
    let exe = link_ok(
        &t,
        "filled",
        "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { *(.data) } .bss : { *(.bss) }\n\
         .heap : { FILL(0xAA); . = . + 0x10; } .stack : { . = . + 0x10; } =0x55 }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert_eq!(contents(&exe, ".heap"), [0xaa; 16]);
    assert_eq!(contents(&exe, ".stack"), [0x55; 16]);
}

/// A GNU section with no address starts where its default memory region
/// left off, past the last allocated section, not where a non-allocated
/// `.comment 0` left `.`: a second SECTIONS block after a full script put
/// its section at a small address over the headers, as GNU ld 2.44 does not.
#[test]
fn gnu_section_after_non_allocated_ones_resumes_the_default_region() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.section .comment,\"MS\",@progbits,1\n\
         .asciz \"compiler\"\n.section mylist,\"a\"\n.long 7\n",
    );
    let exe = link_ok(
        &t,
        "resume",
        "SECTIONS { . = 0x400000; .text : { *(.text) } .data : { *(.data) }\n\
         .comment 0 : { *(.comment) } .gnu.attributes 0 : { KEEP(*(.gnu.attributes)) } }\n\
         SECTIONS { mylist : { *(mylist) } }\n",
        &["-flavor", "ld.bfd"],
    );
    let table = section_table(&exe);
    let addr = |name: &str| table.iter().find(|(n, ..)| n == name).map(|&(_, a, s)| (a, s)).unwrap();
    let (data, size) = addr(".data");
    assert_eq!(addr("mylist").0, data + size, "{table:?}");
}

/// GNU's binary image allocates no NOLOAD section: a heap reserved after a
/// NOLOAD `.bss` in RAM starts where `.data` ended, over `.bss`, and GNU ld
/// 2.44 writes the image, where the link was refused as an overlap.
#[test]
fn gnu_binary_image_ignores_noload_overlaps() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("b.s", ".text\n.globl reset\nreset: ret\n.data\n.balign 32\n.long 1\n.bss\n.balign 32\n.space 64\n");
    let image = link_ok(
        &t,
        "image",
        "MEMORY { FLASH (rx) : ORIGIN = 0x08000000, LENGTH = 64K\n\
         RAM (rwx) : ORIGIN = 0x20000000, LENGTH = 16K }\n\
         SECTIONS { .text : { *(.text*) } >FLASH .data : { *(.data*) } >RAM AT>FLASH\n\
         .bss (NOLOAD) : { *(.bss*) } >RAM .heap : { . = . + 0x100; } >RAM }\n",
        &["-flavor", "ld.bfd", "-e", "reset", "--oformat", "binary"],
    );
    assert_eq!(std::fs::read(&image).unwrap(), [0xc3, 1, 0, 0, 0]);
}

/// A description with `AT()` whose only pattern names a section the linker
/// may make (`*(.got)`, `*(.data.rel.ro)`) but left empty is dropped, as GNU
/// ld 2.44 drops it: `.data` keeps its own load address. Its LMA took the
/// dropped section's offset, which split a second LOAD onto the text page
/// that the kernel then mapped without execute permission.
#[test]
fn gnu_empty_generated_at_section_leaves_no_load_offset() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "g.s",
        ".globl _start\n.text\n_start: mov v(%rip), %edi\n mov $60, %eax\n syscall\n.data\nv: .long 42\n",
    );
    for pattern in [".got", ".data.rel.ro"] {
        let exe = link_ok(
            &t,
            &format!("g{}", pattern.replace('.', "_")),
            &format!(
                "SECTIONS {{ . = 0x10000; .text : {{ *(.text) }}\n\
                 .w : AT(ADDR(.w) + 0x100000) {{ *({pattern}) }} .data : {{ *(.data) }} }}\n"
            ),
            &["-flavor", "ld.bfd"],
        );
        let data = section_table(&exe).into_iter().find(|(name, ..)| name == ".data").unwrap();
        let phdrs = readelf_ok(&["-lW"], &exe);
        assert!(!phdrs.contains("0x0000000000110"), "{pattern}: .data loads at its VMA\n{phdrs}");
        assert_eq!(data.1, 0x1000d, "{phdrs}");
        assert_eq!(Command::new(&exe).output().unwrap().status.code(), Some(42), "{pattern}\n{phdrs}");
    }
}

/// An empty section placed inside the previous one (`.text.f2 0x10100 : {
/// . = ALIGN(16); }` over `.rodata`, or `.data.b 0x11080` over `.data`)
/// joins that section's LOAD, as BFD moves its load address to the LOAD's
/// end. It started a LOAD of its own over the text page, which the kernel
/// mapped again from another file page, or truncated the data LOAD's file
/// size at its address, so the rest of `.data` read as zeros.
#[test]
fn gnu_empty_section_inside_the_previous_one_keeps_its_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "e.s",
        ".globl _start\n.text\n_start: mov v(%rip), %edi\n add w(%rip), %edi\n mov $60, %eax\n syscall\n\
         .section .text.f2,\"ax\"\nret\n.section .rodata,\"a\"\n.fill 0x100,1,1\n\
         .data\nv: .long 40\n.fill 0x100,1,0\n.section .data.b,\"aw\"\nw: .long 2\n.bss\n.zero 0x100\n",
    );
    for (name, script) in [
        (
            "code",
            "SECTIONS { . = 0x10000; .text : { *(.text*) } .text.f2 0x10100 : { . = ALIGN(16); }\n\
             .rodata : { *(.rodata) } .data : { *(.data*) } .bss : { *(.bss) } }\n",
        ),
        (
            "data",
            "SECTIONS { . = 0x10000; .text : { *(.text*) } .rodata : { *(.rodata) } . = ALIGN(0x1000);\n\
             .data : { *(.data*) } .data.b 0x11080 : { . = ALIGN(32); } .bss : { *(.bss) } }\n",
        ),
    ] {
        let exe = link_ok(&t, name, script, &["-flavor", "ld.bfd"]);
        let phdrs = readelf_ok(&["-lW"], &exe);
        assert_eq!(Command::new(&exe).output().unwrap().status.code(), Some(42), "{name}\n{phdrs}");
    }
}

/// LLD adds a kept empty `.tdata` (only a symbol, or only an alignment) to
/// the PT_TLS and LOAD it is assigned to: the thread block starts there, at
/// its alignment. Bald left it out, so `.tbss . + 0x1000` led PT_TLS and its
/// file offset pushed the LOAD's file size past its memory size (the
/// program crashed), and an `ALIGN(128)` `.tdata` did not align the block:
/// the code read its variable 8 bytes below the TP, not 0x80 as ld.lld.
#[test]
fn lld_empty_tdata_leads_its_thread_block() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: mov v(%rip), %edi\n mov $60, %eax\n syscall\n.data\nv: .long 42\n\
         .section .tbss,\"awT\",@nobits\n.zero 0x100\n.bss\n.zero 0x10\n",
    );
    let exe = link_ok(
        &t,
        "gap",
        "PHDRS { t PT_LOAD; d PT_LOAD; tls PT_TLS; }\n\
         SECTIONS { . = 0x200000; .text : { *(.text) } :t . = ALIGN(0x1000); .data : { *(.data) } :d\n\
         .tdata : { *(.tdata) e = .; } :d :tls .tbss . + 0x1000 : { *(.tbss) } :d :tls .bss : { *(.bss) } :d }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let phdrs = readelf_ok(&["-lW"], &exe);
    assert!(!phdrs.contains("larger"), "{phdrs}");
    assert!(phdrs.contains("TLS            0x002004 0x0000000000201004"), "{phdrs}");
    assert_eq!(Command::new(&exe).output().unwrap().status.code(), Some(42), "{phdrs}");
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "t.s",
        ".globl _start\n.text\n_start: mov $t@tpoff, %rdi\n.section .tbss,\"awT\",@nobits\nt: .zero 8\n",
    );
    let exe = link_ok(
        &t,
        "aligned",
        "PHDRS { t PT_LOAD; d PT_LOAD; tls PT_TLS; }\n\
         SECTIONS { . = 0x200000; .text : { *(.text) } :t . = ALIGN(0x1000);\n\
         .tdata : ALIGN(128) { e = .; } :d :tls .tbss : { *(.tbss) } :d :tls /DISCARD/ : { *(*) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert_eq!(contents(&exe, ".text")[..7], [0x48, 0xc7, 0xc7, 0x80, 0xff, 0xff, 0xff]);
}

/// An LLD description of data alone inserted after `.dynamic` takes its
/// neighbour's WA flags before the default LOADs are cut: Bald mapped it in a
/// read-only LOAD of its own, so a store to it faulted, as LLD's does not.
#[test]
fn lld_inserted_data_after_dynamic_is_writable() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl f\n.text\nf: ret\n.data\n.long 2\n");
    let lib = link_ok(
        &t,
        "inserted.so",
        "SECTIONS { .extra : { extra_sym = .; LONG(5) } } INSERT AFTER .dynamic;\n",
        &["-flavor", "ld.lld", "--no-fork", "-shared"],
    );
    let table = section_table(&lib);
    let extra = table.iter().find(|(n, ..)| n == ".extra").map(|&(_, a, _)| a).unwrap();
    let headers = readelf_ok(&["-lW"], &lib);
    let load = (headers.lines())
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .find(|line| {
            let field = |i: usize| {
                u64::from_str_radix(line.split_whitespace().nth(i).unwrap().trim_start_matches("0x"), 16).unwrap()
            };
            (field(2)..field(2) + field(5)).contains(&extra)
        })
        .unwrap_or_else(|| panic!("no LOAD holds .extra:\n{headers}"));
    assert!(load.contains("RW"), "{load}\n{headers}");
}

/// GNU's INSERT of assignments alone before the first writable default
/// description runs them after DATA_SEGMENT_ALIGN (and its RELRO base): Bald
/// gave them the end of the read-only data, so a walk from there to the end
/// of `.init_array` called read-only words.
#[test]
fn gnu_inserted_assignment_follows_data_segment_align() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .rodata,\"a\"\n.quad 1\n\
         .section .init_array,\"aw\",@init_array\n.quad _start\n.data\n.quad 2\n",
    );
    for anchor in ["BEFORE .init_array", "AFTER .tdata", "AFTER .preinit_array"] {
        let script = format!("SECTIONS {{ my_ctors = .; }} INSERT {anchor};\n");
        let exe = link_ok(&t, "ctors", &script, &["-flavor", "ld.bfd"]);
        let table = section_table(&exe);
        let init = table.iter().find(|(n, ..)| n == ".init_array").map(|&(_, a, _)| a).unwrap();
        assert_eq!(sym(&exe, "my_ctors"), init, "{anchor}: {table:?}");
    }
}

/// GNU's insert_os_after places an orphan after the plain assignments an
/// INSERT puts after its anchor, up to the first dot assignment: `my_edata`
/// is the end of `.data`, not of the orphan placed after it.
#[test]
fn gnu_orphans_follow_inserted_plain_assignments() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.bss\n.zero 16\n\
         .section orph_nb,\"aw\",@nobits\n.zero 64\n.section orph_w,\"aw\"\n.quad 2\n",
    );
    let exe = link_ok(
        &t,
        "orphans",
        "SECTIONS { my_end = .; . = . + 0x10; my_pad = .; } INSERT AFTER .bss;\n\
         SECTIONS { my_edata = .; } INSERT AFTER .data;\n",
        &["-flavor", "ld.bfd"],
    );
    let table = section_table(&exe);
    let addr = |name: &str| table.iter().find(|(n, ..)| n == name).map(|&(_, a, _)| a).unwrap();
    assert_eq!(sym(&exe, "my_edata"), addr("orph_w"), "{table:?}");
    assert_eq!(sym(&exe, "my_end"), addr("orph_nb"), "{table:?}");
    assert_eq!(sym(&exe, "my_pad"), addr("orph_nb") + 64 + 0x10, "{table:?}");
}

/// LLD grows a section's MEMORY region by its size even when an explicit
/// address puts it below the region (ITCM at a low address loaded from
/// FLASH): the next FLASH section follows that load image, where Bald put
/// it over the image and then refused the overlap.
#[test]
fn lld_region_grows_by_a_section_placed_below_it() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".section .vec,\"a\"\n.quad 1\n.text\n.globl _start\n_start: ret\n.section .itcm,\"ax\"\nret\n",
    );
    let exe = link_ok(
        &t,
        "itcm",
        "MEMORY { FLASH (rx) : ORIGIN = 0x800000, LENGTH = 1M  RAM (rwx) : ORIGIN = 0x2000000, LENGTH = 1M }\n\
         SECTIONS { .vec : { *(.vec) } > FLASH .itcm 0x1000 : { *(.itcm) } AT> FLASH .text2 : { *(.text) } > FLASH }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let table = section_table(&exe);
    let addr = |name: &str| table.iter().find(|(n, ..)| n == name).map(|&(_, a, _)| a).unwrap();
    assert_eq!(addr(".text2"), 0x800009, "{table:?}");
}

/// GNU reads a symbol set from `.` outside output sections as a number, so
/// `y = x` is absolute in the symbol table. It is still an address in the
/// image: Bald relocates a pointer to it, as lld does and ld doesn't.
#[test]
fn copy_of_a_top_level_dot_symbol_moves_with_the_image() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad y\n");
    let script = "SECTIONS { x = .; y = x; } INSERT AFTER .text;\n";
    for flavor in ["ld.bfd", "ld.lld"] {
        let exe = link_ok(&t, "copy", script, &["-flavor", flavor, "-pie"]);
        let relocations = readelf_ok(&["-rW"], &exe);
        assert!(relocations.contains("R_X86_64_RELATIVE"), "{flavor}: {relocations}");
        assert_eq!(contents(&exe, ".data"), sym(&exe, "y").to_le_bytes(), "{flavor}");
    }
}

/// An LLD header table sized for the LOADs the layout settled on holds
/// every header: an earlier pass's larger LOAD estimate made Bald plan one
/// more, past the header LOAD, and it stopped on an internal error
/// (OVERWRITE_SECTIONS of `.data.rel.ro` with no `.bss`, as clang assembles).
#[test]
fn lld_header_table_holds_the_settled_headers() {
    let Some(t) = TestDir::x86_64() else { return };
    if !available("clang") {
        eprintln!("skipping: clang is not available");
        return;
    }
    let source = ".globl _start\n.text\n_start: ret\n.section .data.rel.ro,\"aw\"\n.quad 6\n.data\n.quad 8\n";
    let object = clang_object(&t.path("relro.s"), source, &["--target=x86_64-linux-gnu"]);
    let script = t.write("relro.ld", "OVERWRITE_SECTIONS { .data.rel.ro : { *(.data.rel.ro) } }\n");
    let exe = t.path("relro");
    bald_ok(&exe, &["-flavor", "ld.lld", "-T", script.to_str().unwrap()], &[&object]);
    let headers = readelf_ok(&["-lW"], &exe);
    assert!(headers.contains("PHDR") && headers.contains("GNU_RELRO"), "{headers}");
}

/// LLD keeps an OVERWRITE_SECTIONS description at its name's built-in place
/// when the script also INSERTs: Bald moved it ahead of the image, out of
/// RELRO, and left `.dynamic` writable (with `.tbss` it refused the link).
#[test]
fn lld_overwrite_with_insert_keeps_its_place() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .data.rel.ro,\"aw\"\n.quad 6\n.data\n.quad 8\n\
         .section .tdata,\"awT\",@progbits\n.quad 1\n.section .tbss,\"awT\",@nobits\n.zero 8\n",
    );
    for name in [".data.rel.ro", ".tbss"] {
        let script = format!(
            "SECTIONS {{ .mydata : {{ *(.mydatax) }} }} INSERT AFTER .data;\n\
             OVERWRITE_SECTIONS {{ {name} : {{ *({name}) }} }}\n"
        );
        let exe = link_ok(&t, "overwrite", &script, &["-flavor", "ld.lld", "--no-fork", "-pie"]);
        let table = section_table(&exe);
        let addr = |name: &str| table.iter().find(|(n, ..)| n == name).map(|&(_, a, _)| a).unwrap();
        assert!(addr(name) > addr(".text"), "{name}: {table:?}");
        let headers = readelf_ok(&["-lW"], &exe);
        let relro = headers.lines().find(|line| line.contains("GNU_RELRO")).expect("GNU_RELRO");
        let start = u64::from_str_radix(relro.split_whitespace().nth(2).unwrap().trim_start_matches("0x"), 16).unwrap();
        assert!(start <= addr(".dynamic"), "{name}: {headers}");
    }
}

/// An INFO section of non-allocated inputs keeps no SEC_LOAD in BFD, so it
/// does not move GNU's default region: a section after GNU's own script
/// tail (`.comment 0 (INFO)`, then `.debug_* 0`) resumed at `.comment`'s end
/// near 0, over the headers.
#[test]
fn gnu_info_section_of_non_allocated_inputs_keeps_the_default_region() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .mysec,\"a\"\n.ascii \"MYTAG\"\n\
         .section .comment,\"MS\",@progbits,1\n.asciz \"x\"\n",
    );
    for kind in ["INFO", "COPY"] {
        let script = format!(
            "SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; .text : {{ *(.text) }}\n\
             .comment 0 ({kind}) : {{ *(.comment) }} .zz 0 : {{ *(.zz) }} .mysec : {{ *(.mysec) }} }}\n"
        );
        let exe = link_ok(&t, "info", &script, &["-flavor", "ld.bfd"]);
        let table = section_table(&exe);
        let addr = |name: &str| table.iter().find(|(n, ..)| n == name).map(|&(_, a, s)| (a, s)).unwrap();
        let (text, size) = addr(".text");
        assert_eq!(addr(".mysec").0, text + size, "{kind}: {table:?}");
    }
}

/// An input script's INHIBIT_COMMON_ALLOCATION leaves an executable's
/// common undefined; with no shared library to define it, GNU refuses the
/// link, where Bald wrote an image whose reference pointed at address 0.
#[test]
fn gnu_inhibited_common_without_a_provider_is_undefined() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: movq cm_y@GOTPCREL(%rip), %rax\nret\n.comm cm_y,4,4\n");
    let script = t.write("inhibit.x", "INHIBIT_COMMON_ALLOCATION\n");
    for kind in ["-static", "-pie"] {
        let (_, output) = t.link(&["-flavor", "ld.bfd", kind, script.to_str().unwrap()]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("cm_y"), "{kind}: {stderr}");
    }
}

/// With --emit-relocs, the rebuilt `.eh_frame`'s records belong to the
/// output section a script puts it in: Bald wrote them as empty records in
/// a `.rela.eh_frame` whose sh_info named no section.
#[test]
fn gnu_emitted_eh_frame_relocations_follow_their_host() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: .cfi_startproc\nret\n.cfi_endproc\n.data\n.quad _start\n");
    let exe = link_ok(
        &t,
        "eh",
        "SECTIONS { . = 0x400000; .text : { *(.text) } .data : { *(.data) } .eh : { KEEP(*(.eh_frame)) } }\n",
        &["-flavor", "ld.bfd", "--emit-relocs"],
    );
    let headers = readelf_ok(&["-SW"], &exe);
    let index = |name: &str| {
        headers
            .lines()
            .find(|line| line.contains(&format!(" {name} ")))
            .map(|line| line.split(']').next().unwrap().trim_start_matches([' ', '[']).parse::<u32>().unwrap())
    };
    let rela = headers.lines().find(|line| line.contains(" .rela.eh ")).unwrap_or_else(|| panic!("{headers}"));
    let info: u32 = rela.split_whitespace().rev().nth(1).unwrap().parse().unwrap();
    assert_eq!(Some(info), index(".eh"), "{headers}");
    let records = readelf_ok(&["-rW"], &exe);
    assert!(!records.contains("R_X86_64_NONE"), "{records}");
}

/// GNU evaluates a MEMORY expression's symbols in statement order: a
/// --defsym after -T is not yet DEFINED for the script's default, and a
/// --defsym before -T keeps a PROVIDE from applying. Bald read the later
/// defsym as defined with value 0, and took the PROVIDE over the defsym.
#[test]
fn gnu_memory_expressions_follow_definition_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n");
    let overridable = t.write(
        "overridable.x",
        "_ram_size = DEFINED(__ram_size) ? __ram_size : 0x4000;\n\
         MEMORY { RAM (rwx) : ORIGIN = 0x20000000, LENGTH = _ram_size }\n\
         SECTIONS { .text : { *(.text) } > RAM _estack = ORIGIN(RAM) + LENGTH(RAM); }\n",
    );
    let provided = t.write(
        "provided.x",
        "PROVIDE(_flash = 0x20000000);\nMEMORY { ROM (rx) : ORIGIN = _flash, LENGTH = 0x10000 }\n\
         SECTIONS { .text : { *(.text) } > ROM _estack = ORIGIN(ROM) + LENGTH(ROM); }\n",
    );
    let cases = [
        (vec!["-T", overridable.to_str().unwrap(), "--defsym", "__ram_size=0x8000"], 0x2000_4000),
        (vec!["--defsym", "_flash=0x30000000", "-T", provided.to_str().unwrap()], 0x3001_0000),
    ];
    for (args, estack) in cases {
        let mut all = vec!["-flavor", "ld.bfd"];
        all.extend(&args);
        let (exe, output) = t.link(&all);
        assert!(output.status.success(), "{args:?}: {}", String::from_utf8_lossy(&output.stderr));
        assert_eq!(sym(&exe, "_estack"), estack, "{args:?}");
    }
}

/// --no-check-sections turns GNU's "no memory region specified for
/// loadable section" error into a warning; Bald refused the link anyway.
#[test]
fn gnu_no_check_sections_allows_a_section_without_a_region() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.long 1\n");
    let script = "MEMORY { ROM (rx) : ORIGIN = 0x10000, LENGTH = 64K }\n\
                  SECTIONS { .text : { *(.text) } > ROM .data : { *(.data) } }\n";
    let error = link_err(&t, "checked", script, &["-flavor", "ld.bfd"]);
    assert!(error.contains("no memory region specified"), "{error}");
    let (_, output) = link(&t, "unchecked", script, &["-flavor", "ld.bfd", "--no-check-sections"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && stderr.contains("warning: no memory region specified"), "{stderr}");
}

/// The loader maps a page two LOADs share with the later one's
/// permissions, so read-only data followed by code on the same page is
/// safe, as LLD leaves it. Bald moved the code to the next page, past a
/// `start = .;` assigned just before it.
#[test]
fn lld_code_after_read_only_data_shares_its_page() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .rodata,\"a\"\n.quad 1\n.data\n.quad 2\n");
    let exe = link_ok(
        &t,
        "shared_page",
        "SECTIONS { . = SIZEOF_HEADERS; .rodata : { *(.rodata) } start = .; .text : { *(.text) }\n\
         . = ALIGN(0x1000); .data : { *(.data) } }\n",
        &["-flavor", "ld.lld", "--no-fork", "-pie"],
    );
    let table = section_table(&exe);
    let text = table.iter().find(|(n, ..)| n == ".text").map(|&(_, a, _)| a).unwrap();
    assert_eq!(sym(&exe, "start"), text, "{table:?}");
}

/// With nothing loaded after it, LLD puts an orphan past the script's
/// trailing commands. An empty `.bss` (ld.lld drops its unused
/// copy-relocation section) does not count, so writable data must not sit
/// before `. = ALIGN(0x1000)` on the code page. The assembler's own empty
/// `.data` and `.bss` are discarded to leave only the linker's.
#[test]
fn lld_orphan_after_only_empty_descriptions_goes_past_the_alignment() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .mydata,\"aw\"\n.long 1\n");
    let exe = link_ok(
        &t,
        "orphan_end",
        "SECTIONS { /DISCARD/ : { *a.o(.data .bss) } . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text*) }\n\
         . = ALIGN(0x1000); .data : { *(.data*) } .bss : { *(.bss*) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let table = section_table(&exe);
    let data = table.iter().find(|(n, ..)| n == ".mydata").map(|&(_, a, _)| a).unwrap();
    assert_eq!(data, 0x401000, "{table:?}");
}

/// Under an INSERT-only script GNU packs the RELRO run back from the page
/// end. Bald forgot that the layout aligns the cursor to an over-aligned
/// `.tbss`, so the run crossed the page and RELRO grew by a whole page (on
/// ppc64 that pushed `.toc` out of the TOC pointer's reach).
#[test]
fn gnu_insert_relro_run_respects_tbss_alignment() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .tbss,\"awT\",@nobits\n.balign 64\n.zero 100\n\
         .section .init_array,\"aw\"\n.quad 0\n.data\n.quad 1\n",
    );
    let exe = link_ok(
        &t,
        "tbss_relro",
        "SECTIONS { .mydata : { *(.mydata*) } } INSERT AFTER .data;\n",
        &["-flavor", "ld.bfd", "-z", "relro"],
    );
    let headers = readelf_ok(&["-lW"], &exe);
    let relro = headers.lines().find(|line| line.trim_start().starts_with("GNU_RELRO")).unwrap();
    let field = |index: usize| {
        u64::from_str_radix(relro.split_whitespace().nth(index).unwrap().trim_start_matches("0x"), 16).unwrap()
    };
    assert!(field(5) < 0x1000 && (field(2) + field(5)) % 0x1000 == 0, "{headers}");
}

/// Under INSERT, LLD moves a linker-made section such as `.eh_frame` into
/// the description whose pattern claims it. Bald left it in place and the
/// symbols bracketing it enclosed nothing.
#[test]
fn lld_insert_description_claims_linker_made_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: .cfi_startproc\nret\n.cfi_endproc\n.section .rodata,\"a\"\n.long 1\n",
    );
    let exe = link_ok(
        &t,
        "insert_eh",
        "SECTIONS { .myeh : { __eh_s = .; KEEP(*(.eh_frame)) __eh_e = .; } } INSERT AFTER .rodata;\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let table = section_table(&exe);
    assert!(sym(&exe, "__eh_e") > sym(&exe, "__eh_s"), "{table:?}");
    assert!(!table.iter().any(|(name, ..)| name == ".eh_frame"), "{table:?}");
}

/// ld.lld puts an orphan such as `.rodata.str1.1` into an OVERWRITE_SECTIONS
/// description of its output name, merging its strings there. Bald merged
/// them into the built-in section and then stopped with "merge fragment
/// extends past its output section".
#[test]
fn lld_overwrite_description_hosts_orphan_merge_strings() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: lea str(%rip), %rsi\nret\n.section .rodata,\"a\"\n.quad 1\n\
         .section .rodata.str1.1,\"aMS\",@progbits,1\nstr: .asciz \"hello\"\n",
    );
    let exe = link_ok(
        &t,
        "overwrite_merge",
        "OVERWRITE_SECTIONS { .rodata : { *(.rodata) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let table = section_table(&exe);
    let rodata = table.iter().find(|(n, ..)| n == ".rodata").map(|&(_, a, _)| a).unwrap();
    assert_eq!(sym(&exe, "str"), rodata + 8, "{table:?}");
}

/// A section placed back on the page of an earlier LOAD of the same
/// permission must join that LOAD: its own LOAD at another file page would
/// map those bytes over the earlier section's and crash the program.
#[test]
fn lld_section_placed_back_on_an_earlier_page_joins_its_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.section .text.a,\"ax\"\n_start: call far\ncall far2\nret\n\
         .section .text.far,\"ax\"\nfar: ret\n.section .text.far2,\"ax\"\nfar2: ret\n",
    );
    let exe = link_ok(
        &t,
        "backward_page",
        "SECTIONS { .text 0x400000 : { *(.text.a) } .far 0x400800 : { *(.text.far) }\n\
         .far2 0x400100 : { *(.text.far2) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let headers = readelf_ok(&["-lW"], &exe);
    assert_eq!(headers.lines().filter(|line| line.trim_start().starts_with("LOAD")).count(), 1, "{headers}");
}

/// After CLASS inputs spill to the next output, the source keeps only the
/// padding `. = ALIGN(16)` really needs. Bald counted that padding a second
/// time and reported the region overflowed.
#[test]
fn lld_class_spill_counts_alignment_padding_once() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .rodata.a,\"a\"\n.fill 0x30,1,1\n\
         .section .rodata.b,\"a\"\n.fill 0x30,1,2\n.section .rodata.c,\"a\"\n.fill 0x30,1,3\n\
         .section .rodata.d,\"a\"\n.fill 0x10,1,4\n",
    );
    let exe = link_ok(
        &t,
        "class_spill",
        "MEMORY { r1 : ORIGIN = 0x1000, LENGTH = 0x50\n r2 : ORIGIN = 0x2000, LENGTH = 0x1000 }\n\
         SECTIONS { CLASS(c) { *(.rodata.a .rodata.b .rodata.c) }\n .text : { *(.text) } > r1\n\
         .ro1 : { *(.rodata.d) . = ALIGN(16); CLASS(c) } > r1\n .ro2 : { CLASS(c) } > r2 }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let table = section_table(&exe);
    let (_, addr, size) = table.iter().find(|(n, ..)| n == ".ro1").unwrap().clone();
    assert_eq!(addr + size, 0x1050, "{table:?}");
}

/// ld.lld spills CLASS members when the LMA region overflows too, and
/// spills an earlier member to make room for later inputs. Bald spilled only
/// a member that itself overflowed the VMA region, and refused both links.
#[test]
fn lld_class_spills_for_lma_regions_and_earlier_members() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".section .one,\"a\"\n.fill 1\n.section .two,\"a\"\n.fill 2\n");
    for (name, script, first) in [
        (
            "class_lma",
            "MEMORY { va : ORIGIN = 0, LENGTH = 3\n vb : ORIGIN = 3, LENGTH = 3\n\
             la : ORIGIN = 6, LENGTH = 2\n lb : ORIGIN = 8, LENGTH = 2 }\n\
             SECTIONS { CLASS(c) { *(.two) }\n .first : { *(.one) CLASS(c) } >va AT>la\n\
             .last : { CLASS(c) } >vb AT>lb }\n",
            1,
        ),
        (
            "class_earlier",
            "MEMORY { a : ORIGIN = 0, LENGTH = 2\n b : ORIGIN = 2, LENGTH = 1 }\n\
             SECTIONS { CLASS(c) { *(.one) }\n .first : { CLASS(c) *(.two) } >a\n .last : { CLASS(c) } >b }\n",
            2,
        ),
    ] {
        let exe = link_ok(&t, name, script, &["-flavor", "ld.lld", "--no-fork"]);
        let table = section_table(&exe);
        assert!(table.iter().any(|(n, _, size)| n == ".first" && *size == first), "{name}: {table:?}");
        assert!(table.iter().any(|(n, _, size)| n == ".last" && *size == 3 - first), "{name}: {table:?}");
    }
}

/// A class member that fails the INPUT_SECTION_FLAGS of its class's first
/// reference goes to the next reference, as in ld.lld. Bald made it an
/// orphan instead.
#[test]
fn lld_narrowed_class_reference_leaves_members_to_the_next() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .rodata.a,\"a\"\n.byte 1\n\
         .section .rodata.c,\"ax\"\n.byte 3\n.section .rodata.d,\"a\"\n.byte 4\n",
    );
    let exe = link_ok(
        &t,
        "class_narrowed",
        "SECTIONS { CLASS(cd) { *(.rodata.c) *(.rodata.d) }\n\
         .rodata : { *(.rodata.a) INPUT_SECTION_FLAGS(SHF_EXECINSTR) CLASS(cd) }\n\
         .x : { CLASS(cd) }\n .text : { *(.text) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert!(readelf_ok(&["-x", ".rodata"], &exe).contains(" 0103 "));
    assert!(readelf_ok(&["-x", ".x"], &exe).contains(" 04 "));
    let table = section_table(&exe);
    assert!(!table.iter().any(|(name, ..)| name == ".rodata.d"), "{table:?}");
}

/// After a CLASS spill moves a linked section, ld.lld sorts SHF_LINK_ORDER
/// inputs by their links' new outputs and links the output to the first.
/// Bald kept the order and link from before the spill.
#[test]
fn lld_class_spill_sorts_link_order_again() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".section .a,\"a\"\n.fill 1\n.section .b,\"a\"\n.fill 1\n.section .c,\"a\"\n.fill 1\n\
         .section .lo.a,\"ao\",@progbits,.a\n.byte 1\n.section .lo.b,\"ao\",@progbits,.b\n.byte 2\n\
         .section .lo.c,\"ao\",@progbits,.c\n.byte 3\n",
    );
    let exe = link_ok(
        &t,
        "class_link_order",
        "MEMORY { order : ORIGIN = 0, LENGTH = 3\n pa : ORIGIN = 3, LENGTH = 0\n\
         bc : ORIGIN = 3, LENGTH = 2\n aa : ORIGIN = 5, LENGTH = 1 }\n\
         SECTIONS { CLASS(a) { *(.a) }\n .order : { *(.lo.*) } > order\n .pa : { CLASS(a) } > pa\n\
         .bc : { *(.b) *(.c) } > bc\n .aa : { CLASS(a) } > aa }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert!(readelf_ok(&["-x", ".order"], &exe).contains(" 020301 "));
    let headers = readelf_ok(&["-SW"], &exe);
    let order = headers.lines().find(|line| line.contains(" .order ")).unwrap();
    let link: usize = order.split_whitespace().rev().nth(2).unwrap().parse().unwrap();
    assert!(headers.contains(&format!("[{link:>2}] .bc ")), "{headers}");
}

/// GNU ld cannot write its dynamic tables into a NOLOAD output and fails
/// the link. Bald made them SHT_NOBITS, so the library loaded with an empty
/// dynamic table, GOT or symbol table.
#[test]
fn gnu_noload_dynamic_tables_have_no_contents() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl f\nf: mov g@GOTPCREL(%rip), %rax\ncall h@PLT\nret\n.data\n.globl g\ng: .quad 1\n",
    );
    for name in [".dynamic", ".got", ".got.plt", ".plt", ".rela.dyn", ".dynsym", ".gnu.hash"] {
        let script = format!(
            "SECTIONS {{ .text : {{ *(.text) }} {name} (NOLOAD) : {{ *({name}) }} . = ALIGN(4096);\n\
             .data : {{ *(.data) }} }}\n"
        );
        let error = link_err(&t, &format!("noload{name}.so"), &script, &["-shared", "--hash-style=gnu"]);
        assert!(error.contains("has no contents"), "{name}: {error}");
    }
}

/// Under INSERT, ld.lld honours the address a description of a linker-made
/// section's own name gives it. Bald ignored the address.
#[test]
fn lld_insert_description_addresses_a_linker_made_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl f\n.text\nf: mov g@GOTPCREL(%rip), %rax\nret\n.data\n.globl g\ng: .quad 1\n");
    let exe = link_ok(
        &t,
        "insert_got",
        "SECTIONS { .got 0x900000 : { *(.got) } } INSERT AFTER .data;\n",
        &["-flavor", "ld.lld", "--no-fork", "-shared"],
    );
    let table = section_table(&exe);
    assert!(table.iter().any(|&(ref name, addr, _)| name == ".got" && addr == 0x900000), "{table:?}");
}

/// Under `-z now` ld.lld protects whatever output hosts `.got.plt`, here a
/// renamed `.mygot`. Bald ended RELRO before it, leaving the PLT's GOT
/// writable at run time.
#[test]
fn lld_now_protects_a_renamed_got_plt_host() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl f\n.text\nf: call ext@PLT\nret\n.data\n.quad 1\n");
    let exe = link_ok(
        &t,
        "now_mygot",
        "SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } . = ALIGN(0x1000); .dynamic : { *(.dynamic) }\n\
         .got : { *(.got) } .mygot : { *(.got.plt) } . = ALIGN(0x1000); .data : { *(.data) } }\n",
        &["-flavor", "ld.lld", "--no-fork", "-shared", "-z", "now"],
    );
    let headers = readelf_ok(&["-lW"], &exe);
    let relro = headers.lines().find(|line| line.trim_start().starts_with("GNU_RELRO")).unwrap();
    let field = |index: usize| {
        u64::from_str_radix(relro.split_whitespace().nth(index).unwrap().trim_start_matches("0x"), 16).unwrap()
    };
    let table = section_table(&exe);
    let (_, addr, size) = table.iter().find(|(n, ..)| n == ".mygot").unwrap().clone();
    assert!(field(2) + field(5) >= addr + size, "{headers}");
}

/// ld.lld's ASSERT yields `.`, so `. = ASSERT(...)` inside a section leaves
/// the counter where it is. Bald took the address as an offset from the
/// section start and moved `.` past it.
#[test]
fn lld_dot_assert_in_a_section_keeps_the_counter() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n");
    let exe = link_ok(
        &t,
        "dot_assert",
        "SECTIONS { . = 0x1000; .text : { *(.text) } .chk : { . = ASSERT(1, \"never\"); after = .; } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert_eq!(sym(&exe, "after"), 0x1001);
}

/// A section address read from a symbol defined later (here by --defsym, as
/// cortex-m-rt's `_stext` is overridden) is 0 on layout's first pass. Bald
/// refused the link there as outside its region; GNU ld places it.
#[test]
fn gnu_forward_section_address_in_a_region_links() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n");
    let exe = link_ok(
        &t,
        "forward_region",
        "MEMORY { FLASH : ORIGIN = 0x20000, LENGTH = 64K }\n\
         SECTIONS { .text _stext : { *(.text) } > FLASH }\n",
        &["-flavor", "ld.bfd", "--defsym=_stext=0x20100"],
    );
    let table = section_table(&exe);
    assert!(table.iter().any(|&(ref name, addr, _)| name == ".text" && addr == 0x20100), "{table:?}");
}

/// A divisor defined later reads as 0 on layout's first pass. A byte command
/// refused the link as a division by zero, and an output ALIGN kept the
/// counter as its provisional value, which alignment never shrinks back from.
#[test]
fn forward_divisor_in_data_and_output_alignment_waits_for_its_value() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.long 1\n");
    for flavor in ["ld.bfd", "ld.lld"] {
        let exe = link_ok(
            &t,
            &format!("forward_divisor_{flavor}"),
            "SECTIONS {\n .text 0x1000 : { *(.text) }\n\
             .data : ALIGN(0x1000 / _div) { *(.data) LONG((_end_ - _start_ + SECTOR - 1) / SECTOR) }\n\
             _start_ = ADDR(.text); _end_ = .;\n\
             /DISCARD/ : { *(.note*) *(.comment) }\n}\n_div = 4;\n",
            &["-flavor", flavor, "--no-fork", "--defsym=SECTOR=512"],
        );
        let table = section_table(&exe);
        assert!(table.iter().any(|&(ref name, addr, _)| name == ".data" && addr == 0x1400), "{flavor}: {table:?}");
        assert_eq!(contents(&exe, ".data"), [1, 0, 0, 0, 3, 0, 0, 0], "{flavor}");
    }
}

/// A script can make `.interp` NOBITS. Bald panicked copying the interpreter
/// path into its empty file range; LLD writes no path there.
#[test]
fn lld_nobits_interp_links() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n");
    for (name, kind) in [("noload", "(NOLOAD)"), ("typed", "(TYPE = SHT_NOBITS)")] {
        let exe = link_ok(
            &t,
            &format!("nobits_interp_{name}"),
            &format!(
                "SECTIONS {{ . = 0x10000 + SIZEOF_HEADERS; .interp {kind} : {{ *(.interp) }} .text : {{ *(.text) }} }}\n"
            ),
            &["-flavor", "ld.lld", "--no-fork", "-pie", "--dynamic-linker=/lib64/ld-linux-x86-64.so.2"],
        );
        assert!(section_table(&exe).iter().any(|s| s.0 == ".interp"), "{name}");
    }
}

/// LLD keeps the linker's own sections in `<internal>`, so a pattern naming
/// the first input file does not claim the GOT. Bald used GNU's rule and put
/// `.got` in the startup code: a writable, executable section and segment.
#[test]
fn lld_file_pattern_leaves_linker_made_sections_alone() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("crt0.s", ".globl _start\n.section .text.start,\"ax\"\n_start: movq var@GOTPCREL(%rip), %rax\nret\n");
    t.add_source("main.s", ".globl var\n.text\nret\n.data\nvar: .quad 5\n");
    let exe = link_ok(
        &t,
        "lld_file_pattern_got",
        "SECTIONS { . = 0x10000; .startup : { *crt0.o(.*) } .text : { *(.text*) }\n\
         . = ALIGN(0x1000); .data : { *(.data*) } .got : { *(.got) } }\n",
        &["-flavor", "ld.lld", "--no-fork", "--no-relax"],
    );
    let table = section_table(&exe);
    let startup = table.iter().find(|s| s.0 == ".startup").unwrap();
    assert_eq!(startup.2, 8, "{table:?}");
    assert!(table.iter().any(|s| s.0 == ".got" && s.2 == 8), "{table:?}");
}

/// LLD narrows a class reference by the INPUT_SECTION_FLAGS before it. Bald
/// read `CLASS` there as a file name and refused the class as unreferenced.
#[test]
fn lld_flag_narrowed_class_reference_places_its_members() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.text\n_start: ret\n.section .rodata.a,\"a\",@progbits\n.byte 1\n\
         .section .rodata.c,\"ax\",@progbits\n.byte 3\n.section .rodata.d,\"a\",@progbits\n.byte 4\n",
    );
    let exe = link_ok(
        &t,
        "lld_flag_class",
        "SECTIONS { CLASS(c) { *(.rodata.c) }\n\
         .rodata : { *(.rodata.*) INPUT_SECTION_FLAGS(SHF_EXECINSTR) CLASS(c) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert_eq!(contents(&exe, ".rodata"), [1, 4, 3]);
}

/// An INSERT script adds to GNU ld's default script, so a section-ordering
/// file can still name the default `.text`. Bald took the script as replacing
/// the default and refused `.text` as missing.
#[test]
fn gnu_section_ordering_file_with_an_insert_script() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.section .text._start,\"ax\"\n_start: ret\n.section .text.f2,\"ax\"\n.globl f2\nf2: ret\n\
         .section .text.f1,\"ax\"\n.globl f1\nf1: ret\n.data\n.quad 1\n",
    );
    let order = t.write("order.txt", ".text : { *(.text.f2) }\n");
    let exe = link_ok(
        &t,
        "ordering_insert",
        "SECTIONS { .extra : { LONG(1) } } INSERT AFTER .data;\n",
        &["-flavor", "ld.bfd", &format!("--section-ordering-file={}", order.display())],
    );
    assert!(sym(&exe, "f2") < sym(&exe, "_start"));
    assert!(sym(&exe, "_start") < sym(&exe, "f1"));
}

/// LLD discards an empty linker-made section's description (here `.got`
/// past a reserved MMIO window, as in Rust bare-metal kernels). Bald kept it
/// in its PHDRS LOAD and stored `.bss` and the whole window in the file.
#[test]
fn lld_empty_linker_made_section_does_not_stretch_its_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.bss\n.zero 32\n");
    let exe = link_ok(
        &t,
        "lld_empty_got_load",
        "PHDRS { text PT_LOAD; data PT_LOAD; }\n\
         SECTIONS { . = 0x10000; .text : { *(.text) } :text\n\
         . = ALIGN(0x1000); .data : { *(.data) } :data\n\
         .bss (NOLOAD) : { *(.bss) } :data\n\
         . += 0x800000;\n\
         .got : { *(.got) } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let loads = load_segments(&exe);
    assert!(loads.iter().all(|&(_, _, filesz, memsz)| filesz <= 0x1000 && memsz <= 0x1000), "{loads:x?}");
}

/// LLD's orphan continues the region of the last section it kept. Bald took
/// an empty, discarded description's region, putting RAM orphans in FLASH.
#[test]
fn lld_orphan_region_skips_discarded_empty_descriptions() {
    let Some(t) = TestDir::x86_64() else { return };
    if !available("clang") {
        eprintln!("skipping: clang is not available");
        return;
    }
    let source = "\t.syntax unified\n\t.thumb\n\t.section .Reset,\"ax\",%progbits\n\t.globl Reset\n\
                  \t.thumb_func\nReset: b .\n\t.data\n\t.long 1\n\t.bss\n\t.long 0\n\
                  \t.section .ramfunc_data,\"aw\",%progbits\n\t.long 2\n\
                  \t.section .noinit,\"aw\",%nobits\n\t.zero 16\n";
    let object = clang_object(&t.path("fw.s"), source, &["--target=thumbv7em-none-eabihf"]);
    let script = t.write(
        "fw.ld",
        "MEMORY { FLASH : ORIGIN = 0x08000000, LENGTH = 256K RAM : ORIGIN = 0x20000000, LENGTH = 64K }\n\
         ENTRY(Reset)\n\
         SECTIONS { .text : { *(.Reset) *(.text*) } > FLASH\n\
         .ramdata : { *(.ramfunc_data) } > RAM AT > FLASH\n\
         .extra : { *(.extra_flash) } > FLASH\n_end = .; }\n",
    );
    let exe = t.path("fw.elf");
    bald_ok(&exe, &["-flavor", "ld.lld", "-T", script.to_str().unwrap()], &[&object]);
    let table = section_table(&exe);
    for name in [".data", ".bss", ".noinit"] {
        let addr = table.iter().find(|s| s.0 == name).unwrap_or_else(|| panic!("{table:?}")).1;
        assert!((0x2000_0000..0x2001_0000).contains(&addr), "{name}: {table:?}");
    }
}

/// LLD discards a description whose only statement is an unused PROVIDE, so
/// it needs no MEMORY region. Bald refused the link.
#[test]
fn lld_unused_provide_description_needs_no_region() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .bss.buf,\"aw\",@nobits\n.zero 64\n");
    let exe = link_ok(
        &t,
        "lld_unused_provide_region",
        "MEMORY { FLASH : ORIGIN = 0x08000000, LENGTH = 256K RAM : ORIGIN = 0x20000000, LENGTH = 64K }\n\
         SECTIONS { .text : { *(.text*) } > FLASH\n\
         .bss (NOLOAD) : { *(.bss*) } > RAM\n\
         .heap (NOLOAD) : { PROVIDE(__heap_start = .); } }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    assert!(!section_table(&exe).iter().any(|s| s.0 == ".heap"));
}

/// Padding in a code section is no-ops even when every input is empty (GNU
/// ld's pr18963). Bald left zeros, which a symbol there would execute.
#[test]
fn gnu_code_padding_after_only_empty_inputs_is_nops() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .text.e,\"ax\"\n");
    let exe = link_ok(
        &t,
        "empty_code_padding",
        "SECTIONS { .text 0x1000 : { *(.text) } .t2 : { stub = .; *(.text.e) . += 8; } }\n",
        &["-flavor", "ld.bfd"],
    );
    assert_eq!(contents(&exe, ".t2"), [0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
}

/// GNU ld takes a linker-made table's contents as a typed input, so `TYPE`
/// leaves the output typed by those contents (GNU ld 2.44: DYNSYM, STRTAB,
/// RELA and PROGBITS). A NOBITS table would reach the loader as zeros.
#[test]
fn gnu_type_leaves_linker_made_tables_their_own_type() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("lib.s", ".text\n.globl f\nf: call ext@PLT\nret\n.data\n.globl gv\ngv: .quad ext\n");
    let mut script = String::from("SECTIONS {\n .text : { *(.text) }\n");
    for name in [".dynsym", ".dynstr", ".rela.dyn", ".got.plt"] {
        script.push_str(&format!(" {name} (TYPE = SHT_NOBITS) : {{ *({name}) }}\n"));
    }
    script.push_str(" . = ALIGN(4096);\n .data : { *(.data) }\n}\n");
    let lib = link_ok(&t, "lib.so", &script, &["-shared"]);
    let sections = readelf_ok(&["-SW"], &lib);
    for (name, kind) in [(".dynsym", "DYNSYM"), (".dynstr", "STRTAB"), (".rela.dyn", "RELA"), (".got.plt", "PROGBITS")]
    {
        let line =
            sections.lines().find(|line| line.contains(&format!("] {name} "))).unwrap_or_else(|| panic!("{name}"));
        assert!(line.split_whitespace().any(|word| word == kind), "{name} keeps {kind}:\n{line}");
    }
}

/// GNU ld's ld-elf/seg.d: a reset vector's last byte may be the top of the
/// 64-bit address space, after which `.` wraps to 0. GNU ld 2.44 maps
/// `reset` and `boot` in one LOAD at 0xfffffffffffff000 of 0x1000 bytes.
#[test]
fn gnu_section_may_end_at_the_top_of_the_address_space() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".section reset,\"ax\"\n.4byte 0xfedcba98\n.section boot,\"ax\"\n.4byte 0x76543210\n\
         .text\n.globl _start\n_start: .4byte 0x12345678\n",
    );
    let exe = link_ok(
        &t,
        "seg",
        "SECTIONS {\n reset - 4 : { *(reset) }\n boot - 0x1000 : { *(boot) } = 0xffff\n\
         . = + SIZEOF_HEADERS;\n .text : { *(.text) }\n .data : { *(.data) }\n .bss : { *(.bss) }\n}\n",
        &[],
    );
    assert_eq!(contents(&exe, "reset"), 0xfedcba98u32.to_le_bytes());
    let top = load_segments(&exe).into_iter().find(|load| load.0 == 0xffff_ffff_ffff_f000);
    assert_eq!(top.map(|load| (load.2, load.3)), Some((0x1000, 0x1000)), "{:?}", load_segments(&exe));
}

/// LLD drops the LOAD of an empty first section (kept for its symbol) but
/// still loads the headers below it on their own read-only LOAD; the data
/// after it, loaded from FLASH, does not have to make room for them. LLD 23
/// links with an R LOAD at 0x20000000 and the RW data's LOAD from 0x08000000.
#[test]
fn lld_headers_keep_their_load_when_the_empty_first_section_is_dropped() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".text\n.globl _start\n_start: ret\n.data\n.quad 2\n");
    let exe = link_ok(
        &t,
        "headers",
        "MEMORY { FLASH : ORIGIN = 0x08000000, LENGTH = 256K\n FAST : ORIGIN = 0x30000000, LENGTH = 16K }\n\
         SECTIONS { .o0 0x20000200 : { s1 = .; } > FAST .o2 : { *(.data) } > FAST AT > FLASH\n\
         .text : { *(.text) } > FAST }\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let loads = load_segments(&exe);
    assert_eq!(loads.first().map(|load| (load.0, load.1)), Some((0x2000_0000, 0x2000_0000)), "{loads:?}");
    assert!(loads.iter().any(|load| (load.0, load.1, load.2) == (0x3000_0000, 0x0800_0000, 8)), "{loads:?}");
    assert_eq!(sym(&exe, "s1"), 0x2000_0200);
}

/// LLD adds an orphan to the INSERTed description of its name, even an
/// empty one, so `text.N : {}` puts each `text.N` where its INSERT says
/// (lld/test/ELF/linkerscript/insert-multi.test; LLD 23's order below).
#[test]
fn lld_empty_insert_descriptions_take_their_orphans() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = String::from(".globl _start\n.text\n_start: nop\n");
    for i in 0..9 {
        source.push_str(&format!(".section text.{i},\"ax\"\nnop\n"));
    }
    source.push_str(".data\n.byte 0\n");
    t.add_source("a.s", &source);
    let exe = link_ok(
        &t,
        "multi",
        "SECTIONS { text.6 : {} text.7 : {} text.8 : {} } INSERT AFTER .data;\n\
         SECTIONS { text.0 : {} text.1 : {} text.2 : {} } INSERT AFTER .data;\n\
         SECTIONS { text.3 : {} text.4 : {} text.5 : {} } INSERT BEFORE .text;\n",
        &["-flavor", "ld.lld", "--no-fork"],
    );
    let mut sections = section_table(&exe);
    sections.retain(|s| s.0.starts_with("text.") || s.0 == ".text" || s.0 == ".data");
    sections.sort_by_key(|s| s.1);
    let names: Vec<_> = sections.iter().map(|s| s.0.as_str()).collect();
    let want =
        ["text.3", "text.4", "text.5", ".text", ".data", "text.0", "text.1", "text.2", "text.6", "text.7", "text.8"];
    assert_eq!(names, want);
}

/// LLD runs OVERWRITE_SECTIONS before INSERT, whichever script file names
/// either and in whatever order: the default layout stays, with `.foo.text`
/// after `.foo.data` (lld/test/ELF/linkerscript/overwrite-sections.test).
#[test]
fn lld_separate_overwrite_and_insert_scripts_keep_the_default_layout() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n_start:\n.section .foo.text,\"ax\"\n.byte 1\n.section .foo.data,\"aw\"\n.byte 2\n\
         .section .text.1,\"ax\"\n.byte 3\n.section .data.1,\"aw\"\n.byte 4\n",
    );
    let insert = t.write("ins.lds", "SECTIONS { .foo.text : { *(.foo.text) } } INSERT AFTER .foo.data;\n");
    let overwrite = t.write("ow.lds", "OVERWRITE_SECTIONS { .foo.data : { *(.foo.data) } }\n");
    let (insert, overwrite) = (insert.to_str().unwrap(), overwrite.to_str().unwrap());
    for scripts in [[insert, overwrite], [overwrite, insert]] {
        let exe = t.link_ok(&[&["-flavor", "ld.lld", "--no-fork"][..], &scripts].concat());
        let address = |name: &str| section_table(&exe).iter().find(|s| s.0 == name).map(|s| s.1);
        let (text, data) = (address(".text").unwrap(), address(".data").unwrap());
        assert!(text >= 0x200000 && data > text, "{scripts:?}: the default layout");
        assert_eq!(address(".text.1"), None, "{scripts:?}: .text.1 joins .text");
        assert!(address(".foo.data") > Some(data) && address(".foo.text") > address(".foo.data"), "{scripts:?}");
    }
}
