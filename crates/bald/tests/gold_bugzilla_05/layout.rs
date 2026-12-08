//! Output layout: code padding, RELRO coverage, `-Ttext`, TLS sections,
//! page sizes and linker scripts that empty or discard sections.

use super::*;

/// Gold PR 13617: the padding gold put between code input sections was a
/// jump over zero bytes rather than valid no-op instructions. Code that
/// falls through such padding, as `.init` fragments from separate objects
/// do, must keep running: `_myinit` in one object falls through the
/// alignment gap to the `ret` that another object contributes (GNU ld and
/// gold both pad with NOPs; the program exits with 42).
#[test]
#[ignore = "Bald shares gold PR 13617: padding between code input sections is int3, so falling through an .init alignment gap traps"]
fn pr_13617_code_padding_falls_through_to_next_fragment() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    let start = "\t.text\n\t.globl _start\n_start:\n\tmovl $1, %edi\n\tcall _myinit\n\tmovl $60, %eax\n\tsyscall\n\
                 \t.section .init,\"ax\",@progbits\n\t.globl _myinit\n_myinit:\n\tmovl $42, %edi\n";
    let end = "\t.section .init,\"ax\",@progbits\n\t.p2align 5\n\tret\n";
    f.asm("start", start);
    f.asm("end", end);
    f.gold_ok(&["start.o", "end.o", "-o", "prog"]);
    let run = f.exec("prog");
    assert_eq!(run.status.code(), Some(42), "{:?}\n{}", run.status, f.objdump(&["-d", "-j", ".init"], "prog"));
}

/// The (start, end) virtual address range of `PT_GNU_RELRO` in `file`.
fn relro(f: &Fixture, file: &str) -> (u64, u64) {
    let phdrs = f.readelf(&["-l"], file);
    let line =
        phdrs.lines().find(|line| line.trim_start().starts_with("GNU_RELRO")).unwrap_or_else(|| panic!("{phdrs}"));
    let fields: Vec<&str> = line.split_whitespace().collect();
    let hex = |i: usize| u64::from_str_radix(fields[i].trim_start_matches("0x"), 16).unwrap();
    (hex(2), hex(2) + hex(5))
}

/// Gold PR 13850: with `-z relro`, gold only put `SHT_PROGBITS` sections
/// into `PT_GNU_RELRO`, leaving `.init_array` and `.fini_array` writable.
/// Both must lie inside the RELRO segment, and still run.
#[test]
fn pr_13850_init_and_fini_arrays_are_relro() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let src = "#include <stdio.h>\nstatic void ctor(void) { puts(\"ctor\"); }\nstatic void dtor(void) { puts(\"dtor\"); }\n\
               void (*const ia[])(void) __attribute__((section(\".init_array\"), used)) = { ctor };\n\
               void (*const fa[])(void) __attribute__((section(\".fini_array\"), used)) = { dtor };\n\
               int main(void) { return 0; }\n";
    f.cc("gcc", "a.c", src, &[]);
    f.driver_link_ok("gcc", &["a.o", "-Wl,-z,relro", "-o", "a"]);
    let (start, end) = relro(&f, "a");
    for name in [".init_array", ".fini_array"] {
        let (addr, _, size) = f.section("a", name).unwrap_or_else(|| panic!("no {name}"));
        assert!(start <= addr && addr + size <= end, "{name} {addr:#x}+{size:#x} outside RELRO {start:#x}..{end:#x}");
    }
    let run = f.exec("a");
    assert_eq!(stdout(&run), "ctor\ndtor\n", "{}", stderr(&run));
}

/// Gold PR 14187: gold rejected `-Ttext 7C00` ("expected an integer"),
/// though GNU ld documents the address as hexadecimal with the `0x`
/// optional (as `--section-start` already accepted). It must be read as
/// 0x7c00 by both personalities.
#[test]
fn pr_14187_ttext_address_is_hex_without_prefix() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("test", "\t.text\n\t.globl _start\n_start:\n\tnop\n");
    for linker in ["ld.gold", "ld"] {
        let out = f
            .command(f.bald(linker))
            .args(["test.o", "-o", "a.out", "-Ttext", "7C00", "--image-base=0"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{linker}: {}", stderr(&out));
        assert_eq!(f.section("a.out", ".text").map(|s| s.0), Some(0x7c00), "{linker}");
    }
}

/// Gold PR 14196: GRUB's `-N -Ttext 0x8200` link of a 32-bit object whose
/// `.text` is empty (`_start:` alone) put `.text` at 0x9000. `.text` must
/// start at 0x8200 (as with GNU ld and gold 2.42), with or without `-N`,
/// and also when `.text` holds code (an empty `.text` may be dropped).
/// GNU semantics (Bald as `ld`, staged as ld.bfd): the empty `.text` with
/// `-N` used to panic (subtract overflow) in header planning.
#[test]
fn pr_14196_ttext_with_omagic_places_text_gnu() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    let failures = ttext_with_omagic_failures(&f, "ld");
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Gold PR 14196 under the `ld.gold` name.
#[test]
#[ignore = "Bald follows LLD here: as ld.gold, a .text at 0x8200 is rejected as below the 0x400000 image base, as LLD 19+ does (gold PR 14196)"]
fn pr_14196_ttext_with_omagic_places_text() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    let failures = ttext_with_omagic_failures(&f, "ld.gold");
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Link empty and non-empty 32-bit `.text`s with `-Ttext 0x8200`, with and
/// without `-N`, and describe each link whose `.text` is not at 0x8200.
fn ttext_with_omagic_failures(f: &Fixture, linker: &str) -> Vec<String> {
    f.gas("as", "empty", "\t.text\n\t.globl _start\n_start:\n", &["--32"]);
    f.gas("as", "code", "\t.text\n\t.globl _start\n_start:\n\tnop\n", &["--32"]);
    let mut failures = Vec::new();
    for input in ["empty.o", "code.o"] {
        for omagic in [true, false] {
            let _ = std::fs::remove_file(f.path("1.img"));
            let mut args = vec!["-m", "elf_i386", "-Ttext", "0x8200", "--build-id=none", input, "-o", "1.img"];
            if omagic {
                args.push("-N");
            }
            let out = f.command(f.bald(linker)).args(&args).output().unwrap();
            let text = out.status.success().then(|| f.section("1.img", ".text")).flatten().map(|s| s.0);
            // An empty `.text` may also be dropped, as long as the link works.
            let dropped = input == "empty.o" && out.status.success() && text.is_none();
            if text != Some(0x8200) && !dropped {
                let first = stderr(&out).lines().find(|line| !line.trim().is_empty()).unwrap_or("").to_owned();
                failures.push(format!("{linker} {args:?}: {:?} .text {text:x?} {first}", out.status));
            }
        }
    }
    failures
}

/// Gold PR 14217: with `-z relro`, a `.tdata` followed by a 1024-aligned
/// `.tbss` as the only RELRO sections caused an internal error in
/// `set_offset` (binutils' ld-elf/tdata3 test). The link must succeed with
/// a correct TLS segment inside `PT_GNU_RELRO`.
#[test]
fn pr_14217_relro_with_tdata_and_aligned_tbss() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    let src = "\t.globl main\n\t.globl start\n\t.globl _start\n\t.globl __start\n\t.text\nmain:\nstart:\n_start:\n__start:\n\t.byte 0\n\
               \t.section .tdata,\"awT\",%progbits\n\t.type tdata,%object\n\t.size tdata,1\ntdata:\n\t.byte 17\n\
               \t.section .tbss,\"awT\",%nobits\n\t.p2align 10\n\t.type tbss, %object\n\t.size tbss, 1024\ntbss:\n\t.zero 1024\n";
    f.asm("tdata3", src);
    f.gold_ok(&["-o", "tdata3", "-z", "relro", "tdata3.o"]);
    let phdrs = f.readelf(&["-l"], "tdata3");
    let tls = phdrs.lines().find(|line| line.trim_start().starts_with("TLS")).unwrap_or_else(|| panic!("{phdrs}"));
    let fields: Vec<&str> = tls.split_whitespace().collect();
    assert_eq!((fields[4], fields[5], fields[7]), ("0x000001", "0x000800", "0x400"), "{tls}");
    let (start, end) = relro(&f, "tdata3");
    let (addr, offset, _) = f.section("tdata3", ".tdata").unwrap();
    assert!(start <= addr && addr < end, ".tdata {addr:#x} outside RELRO {start:#x}..{end:#x}");
    assert_eq!(std::fs::read(f.path("tdata3")).unwrap()[offset as usize], 17);
}

/// No two `PT_LOAD`s share a `page`-sized page, every one is aligned to
/// `page`, and file offsets match addresses modulo `page`.
#[track_caller]
fn assert_page_separated(f: &Fixture, file: &str, page: u64) {
    let loads = f.loads(file);
    assert!(loads.len() >= 2, "{loads:?}");
    for load in &loads {
        assert_eq!(load.align, page, "{file}: {load:?}");
        assert_eq!(load.offset % page, load.vaddr % page, "{file}: {load:?}");
    }
    for pair in loads.windows(2) {
        let last_page = (pair[0].vaddr + pair[0].memsz.max(1) - 1) / page;
        assert!(pair[1].vaddr / page > last_page, "{file}: segments share a {page:#x} page: {pair:?}");
    }
}

/// Gold PR 14356: `-z max-page-size` did not change the `p_align` of the
/// `PT_LOAD`s, and on ARM the segments were not separated by the larger
/// page. Every `PT_LOAD` must be aligned to, and separated by, the
/// requested page size (x86-64 program runs; ARM shared library checked).
#[test]
fn pr_14356_max_page_size_sets_load_alignment() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "m.c", "int x = 3;\nint main(void) { return x - 3; }\n", &[]);
    f.driver_link_ok("gcc", &["m.o", "-Wl,-z,max-page-size=0x200000", "-o", "m"]);
    assert_page_separated(&f, "m", 0x200000);
    let run = f.exec("m");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    if have(&["arm-linux-gnueabihf-gcc"]) {
        f.cc("arm-linux-gnueabihf-gcc", "arm.c", "int x = 3;\nint get(void) { return x; }\n", &["-fPIC"]);
        f.driver_link_ok(
            "arm-linux-gnueabihf-gcc",
            &["-shared", "arm.o", "-Wl,-z,max-page-size=0x8000", "-o", "arm.so"],
        );
        assert_page_separated(&f, "arm.so", 0x8000);
    }
}

/// Gold PR 14566: with `-z max-page-size` larger than
/// `-z common-page-size`, the RW segment could start inside the last
/// max-page-size page of the RX one (64K/4K on PowerPC), so `_start` was
/// mapped non-executable. Segments must stay on separate max-size pages and
/// the program must run.
#[test]
fn pr_14566_common_page_size_keeps_segments_on_separate_max_pages() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "m.c", "int x = 3;\nint y[100];\nint main(void) { return x - 3 + y[5]; }\n", &[]);
    f.driver_link_ok("gcc", &["m.o", "-Wl,-z,max-page-size=0x10000", "-Wl,-z,common-page-size=0x1000", "-o", "m"]);
    assert_page_separated(&f, "m", 0x10000);
    let run = f.exec("m");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}

/// Gold PR 14465: a script that discards everything but `.text`
/// (`/DISCARD/ : { *(*) }`) made gold segfault because it assumed `.plt`
/// and `.rel.plt` survive. The link may fail, but cleanly.
#[test]
fn pr_14465_discarding_plt_does_not_crash() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("discard.t", "SECTIONS\n{\n  .text : { *(.text) }\n  /DISCARD/ : { *(*) }\n}\n");
    f.cc("gcc", "m.c", "int puts(const char *);\nint main(void) { puts(\"x\"); return 0; }\n", &[]);
    let out = f.driver_link("gcc", &["m.o", "-Wl,-T,discard.t", "-o", "m"]);
    no_crash(&out, "/DISCARD/ *(*)");
}

/// Gold PR 14592: on ARM, a script with an empty `NOLOAD` output section
/// containing only `. = ALIGN(8)` caused an internal error in
/// `set_address`. The link must succeed.
#[test]
fn pr_14592_empty_noload_section_with_align() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-as"]) else { return };
    f.gas("arm-linux-gnueabihf-as", "foo", "_start:\n", &[]);
    f.write("foo.ld", "SECTIONS {\n        .stack (NOLOAD) : {\n               . = ALIGN(8);\n        }\n}\n");
    let out = f.gold(&["-T", "foo.ld", "foo.o", "-o", "foo"]);
    assert!(out.status.success(), "{:?}\n{}", out.status, stderr(&out));
}
