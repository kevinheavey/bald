//! Linker-script issues reported against cross targets.

use crate::support::{Case, section, section_bytes, stderr, symbol_value};

/// LLD #115266: GNU's AVR scripts collect constructors with
/// `KEEP(SORT(*)(.ctors))`, a file-name pattern wrapped in SORT. LLD fails to
/// parse it ("`)` expected, but got `(`"); GNU ld accepts it and sorts the
/// matching input sections by file name.
#[test]
fn lld_115266_sort_around_file_name_pattern_is_parsed() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let ctor = |byte: u8| format!(".section .ctors,\"aw\"\n.byte {byte:#x}\n");
    let Some(b) = c.mc("riscv64", "b.s", &ctor(0xb2), &[]) else { return };
    let Some(a) = c.mc("riscv64", "a.s", &format!(".text\n.globl _start\n_start: nop\n{}", ctor(0xa1)), &[]) else {
        return;
    };
    let script = c.write("s.ld", "SECTIONS { .text : { *(.text) KEEP(SORT(*)(.ctors)) } }\n");
    let out = c.link_ok("out", &["-T", script.to_str().unwrap()], &[&b, &a]);
    // The nop, then a.o's constructor byte before b.o's.
    assert_eq!(section_bytes(&out, ".text")[4..], [0xa1, 0xb2]);
}

/// LLD #130058: several FILL commands in one output section. Each FILL covers
/// only the gaps after it (GNU ld's documented behaviour); LLD fills every
/// gap with the last FILL's pattern.
#[test]
fn lld_130058_each_fill_covers_only_later_gaps() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let Some(empty) = c.mc("aarch64", "empty.s", "", &[]) else { return };
    let script = c.write(
        "fill.ld",
        "SECTIONS {\n .fills : {\n  . = 0x0;\n  . = 0x10;\n  FILL(0xaaaaaaaa);\n  . = 0x20;\n  FILL(0xbbbbbbbb);\n\
         \x20 . = 0x30;\n  empty.o(*)\n }\n}\n",
    );
    let out = c.link_ok("out", &["-T", script.to_str().unwrap()], &[&empty]);
    let expected: Vec<u8> = [0x00, 0xaa, 0xbb].iter().flat_map(|&byte| [byte; 16]).collect();
    assert_eq!(section_bytes(&out, ".fills"), expected);
}

/// LLD #140514: with `. = ORIGIN(v); . += pad;` and output sections placed
/// at `.`, the location counter must advance past each section and the
/// `. += pad` between them, as GNU ld does. LLD placed the sections back to
/// back from ORIGIN(v), ignoring the padding.
#[test]
fn lld_140514_dot_advances_between_sections_placed_at_dot() {
    let Some(c) = Case::new(&["clang", "llvm-readelf"]) else { return };
    let source = "int a() { return 1; }\nint b() { return 2; }\nint c() { return 3; }\n\
                  const char *d() { return \"d\"; }\nvoid _start() { a(); b(); c(); d(); }\n";
    let Some(object) = c.clang("riscv64-unknown-elf", "test.c", source, &["-ffunction-sections", "-mno-relax"]) else {
        return;
    };
    let script = c.write(
        "test.ld",
        "MEMORY {\n v : ORIGIN = 0x0000000010000000, LENGTH = 0x80000000\n\
         \x20p : ORIGIN = 0x1000000000000000, LENGTH = 0x80000000\n}\n\
         SECTIONS {\n va_pad = 0x1000;\n . = ORIGIN(v);\n . += va_pad;\n paddr = ORIGIN(p);\n\
         \x20.a . : AT(paddr) { *(.text.a) } >v\n . += va_pad;\n paddr += SIZEOF(.a);\n\
         \x20.b . : AT(paddr) { *(.text.b); . += va_pad * 3; } >v\n . += va_pad;\n paddr += SIZEOF(.b);\n\
         \x20.c . : AT(paddr) { *(.text.c) } >v\n . += va_pad;\n paddr += SIZEOF(.c);\n\
         \x20.d . : AT(paddr) { *(.text.d) } >v\n}\n",
    );
    let out = c.link_ok("out", &["-T", script.to_str().unwrap()], &[&object]);
    let mut expected = 0x1000_1000;
    for name in [".a", ".b", ".c", ".d"] {
        let s = section(&out, name).unwrap();
        assert_eq!(s.addr, expected, "{name}");
        expected = s.addr + s.size + 0x1000;
    }
}

/// LLD #202266: in a non-SHF_ALLOC output section placed at an address
/// (`.bss ADDR(.x) (OVERLAY) : { __bss_start = .; ... }`, as U-Boot does),
/// `.` must start at that address as in GNU ld. LLD counts it from zero.
#[test]
fn lld_202266_dot_in_nonalloc_section_starts_at_its_address() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".globl _start\n.text\n_start: .word 0\n.section .relinfo,\"a\"\n.word 1,2,3,4\n\
                  .section .bss,\"aw\",%nobits\n.space 16\n";
    let Some(object) = c.mc("armv7", "a.s", source, &[]) else { return };
    let script = c.write(
        "s.ld",
        "SECTIONS {\n . = 0x10000;\n .text : { *(.text) }\n .relinfo : { *(.relinfo) }\n\
         \x20.bss ADDR(.relinfo) (OVERLAY) : { __bss_start = .; *(.bss*) . = ALIGN(4); __bss_end = .; }\n}\n",
    );
    let out = c.link_ok("out", &["-T", script.to_str().unwrap()], &[&object]);
    let start = section(&out, ".relinfo").unwrap().addr;
    assert_eq!(symbol_value(&out, "__bss_start"), start);
    assert_eq!(symbol_value(&out, "__bss_end"), start + 16);
}

/// defmt's script starts the ids it numbers at 1, in a section no program
/// loads: nothing to warn every defmt user about.
#[test]
fn an_unloaded_section_may_start_off_its_alignment() {
    let Some(c) = Case::new(&["llvm-mc"]) else { return };
    let source = ".globl _start\n_start: .word 0\n.section .defmt.info,\"\"\n.balign 4\n.word 5\n";
    let Some(object) = c.mc("armv7", "a.s", source, &[]) else { return };
    let script = c.write("s.ld", "SECTIONS { .text 0x8000 : { *(.text) }\n .defmt 1 (INFO) : { *(.defmt.*) } }\n");
    let result = c.link(&["-T", script.to_str().unwrap(), "-o", "out"], &[&object]);
    assert!(result.status.success());
    assert_eq!(stderr(&result), "");
}

/// LLD #222577: OVERLAY members may be assigned to a PHDRS segment, either
/// as `OVERLAY ... { ... } :text` or per member. LLD fails to parse the first
/// form and gives both members one load address and file offset in the
/// second; GNU ld places them one after the other in the segment.
#[test]
fn lld_222577_overlay_members_in_a_phdrs_segment() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".section .text.1, \"ax\", %progbits\nnop\n.section .text.2, \"ax\", %progbits\nnop\n";
    let Some(object) = c.mc("armv7", "a.s", source, &[]) else { return };
    for (name, body) in [
        ("whole", "OVERLAY 0x1000 : {\n  .text.1 { *(.text.1) }\n  .text.2 { *(.text.2) }\n } :text"),
        ("members", "OVERLAY 0x1000 : {\n  .text.1 { *(.text.1) } :text\n  .text.2 { *(.text.2) } :text\n }"),
    ] {
        let script = c.write(&format!("{name}.ld"), &format!("PHDRS {{ text PT_LOAD; }}\nSECTIONS {{\n {body}\n}}\n"));
        let result = c.link(&["-T", script.to_str().unwrap(), "-o", name], &[&object]);
        assert!(result.status.success(), "{name}: {}", stderr(&result));
        let out = c.path(name);
        let (first, second) = (section(&out, ".text.1").unwrap(), section(&out, ".text.2").unwrap());
        assert_eq!((first.addr, second.addr), (0x1000, 0x1000), "{name}");
        assert_eq!(second.offset, first.offset + first.size, "{name}: members share file bytes");
    }
}

/// LLD #222593: with PHDRS, GNU ld lets the sections of one segment have
/// different LMA-to-VMA offsets (`.data 0x1000000 : AT(LOADADDR(.text) +
/// SIZEOF(.text))`), keeping the segment's file image compact. LLD ignores
/// the AT and writes one 16 MiB segment spanning both VMAs.
#[test]
fn lld_222593_sections_of_one_phdr_keep_their_own_load_addresses() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let Some(object) = c.mc("armv7", "a.s", ".text\nnop\n.data\n.word 4\n.bss\n.space 4\n", &[]) else { return };
    let script = c.write(
        "s.ld",
        "PHDRS { text PT_LOAD ; }\nSECTIONS {\n .text 0x8000 : { *(.text) } :text\n\
         \x20.data 0x1000000 : AT(LOADADDR(.text) + SIZEOF(.text)) { *(.data) } :text\n\
         \x20.bss : AT(LOADADDR(.data) + SIZEOF(.data)) { *(.bss) } :text\n}\n",
    );
    let out = c.link_ok("out", &["-T", script.to_str().unwrap(), "-e", "0"], &[&object]);
    let (text, data) = (section(&out, ".text").unwrap(), section(&out, ".data").unwrap());
    assert_eq!(data.addr, 0x100_0000);
    assert_eq!(data.offset, text.offset + text.size, ".data's bytes follow .text's in the segment");
    let size = std::fs::metadata(&out).unwrap().len();
    assert!(size < 0x10_0000, "output is {size:#x} bytes");
}

/// A PT_LOAD maps all its sections at one offset: `AT>` in a declared one
/// may not put a later section elsewhere, though its flags differ or one
/// without an `AT>` lies between.
#[test]
fn sections_sent_to_one_load_region_keep_their_declared_segment_offset() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = "nop\n.section .rw,\"aw\"\n.space 100\n.section .ro,\"a\"\n.p2align 6\n.long 0x22222222\n\
                  .section .last,\"aw\"\n.long 1\n";
    let Some(object) = c.mc("riscv32", "a.s", source, &[]) else { return };
    for (name, between) in [("flags", ""), ("reserved", ".rsv (NOLOAD) : { . += 16; } >RAM :ram")] {
        let script = c.write(
            "s.ld",
            &format!(
                "MEMORY {{ FLASH (rx) : ORIGIN = 0x20000000, LENGTH = 1M\n RAM (rwx) : ORIGIN = 0x80000000, LENGTH = 1M }}\n\
                 PHDRS {{ flash PT_LOAD; ram PT_LOAD; }}\nSECTIONS {{\n .text : {{ *(.text) }} >FLASH :flash\n\
                 .rwd : {{ *(.rw) }} >RAM AT>FLASH :ram\n {between}\n .rod : {{ *(.ro) }} >RAM AT>FLASH :ram\n\
                 .end : {{ *(.last) }} >RAM AT>FLASH :ram\n\
                 ASSERT(LOADADDR(.rod) - LOADADDR(.rwd) == ADDR(.rod) - ADDR(.rwd), \"rod\")\n\
                 ASSERT(LOADADDR(.end) - LOADADDR(.rwd) == ADDR(.end) - ADDR(.rwd), \"end\")\n}}\n"
            ),
        );
        let out = c.link_ok(name, &["-T", script.to_str().unwrap(), "-e", "0"], &[&object]);
        let first = section(&out, ".rwd").unwrap();
        for later in [".rod", ".end"] {
            let later = section(&out, later).unwrap();
            assert_eq!(later.offset - first.offset, later.addr - first.addr, "{name}");
        }
    }
}

/// RELRO data in two memory regions: a PT_GNU_RELRO over both would cover
/// what nothing maps, and end past the file, which `llvm-objcopy` refuses.
#[test]
fn relro_stays_in_one_memory_region() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf", "llvm-objcopy"]) else { return };
    let source = "nop\n.section .init_array,\"aw\",@init_array\n.long 1\n.section .tdata,\"awT\",@progbits\n.long 2\n";
    let Some(object) = c.mc("riscv32", "a.s", source, &[]) else { return };
    let script = c.write(
        "s.ld",
        "MEMORY { FLASH (rx) : ORIGIN = 0x80000000, LENGTH = 1M\n RAM (rwx) : ORIGIN = 0x80400000, LENGTH = 1M }\n\
         SECTIONS {\n .text : { *(.text) } >FLASH\n .init_array : { *(.init_array) } >FLASH\n\
         .tdata : { *(.tdata) } >RAM AT>FLASH\n}\n",
    );
    let out = c.link_ok("out", &["-T", script.to_str().unwrap(), "-e", "0"], &[&object]);
    let raw = out.with_extension("bin");
    let copied =
        std::process::Command::new("llvm-objcopy").args(["-O", "binary"]).arg(&out).arg(&raw).output().unwrap();
    assert!(copied.status.success(), "{}", String::from_utf8_lossy(&copied.stderr));
    assert_eq!(std::fs::read(&raw).unwrap(), [0x13, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0]);
}

/// An empty section aligned in RAM takes room in FLASH too: what goes to FLASH
/// next must not be loaded over what follows it.
#[test]
fn an_aligned_empty_section_leaves_its_load_region_consistent() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = "nop\n.section .e,\"aw\"\n.p2align 8\n.data\n.word 1, 2\n.section .other,\"aw\"\n.word 3\n";
    let Some(object) = c.mc("riscv32", "a.s", source, &[]) else { return };
    let script = c.write(
        "s.ld",
        "MEMORY { FLASH (rx) : ORIGIN = 0x20000000, LENGTH = 1M\n RAM (rwx) : ORIGIN = 0x80000000, LENGTH = 1M\n\
         RAM2 (rwx) : ORIGIN = 0x90000000, LENGTH = 1M }\n\
         SECTIONS { .text : { *(.text) } >FLASH\n .e : { *(.e) } >RAM AT>FLASH\n .data : { *(.data) } >RAM AT>FLASH\n\
         .other : { *(.other) } >RAM2 AT>FLASH\n\
         ASSERT(LOADADDR(.other) >= LOADADDR(.data) + SIZEOF(.data), \"other\") }\n",
    );
    c.link_ok("out", &["-T", script.to_str().unwrap(), "-e", "0"], &[&object]);
}

/// The LOAD of an empty section, moved off a neighbour's page, may not start
/// past the end of the file: llvm-objcopy and llvm-strip refuse it.
#[test]
fn an_empty_load_stays_inside_the_file() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-objcopy"]) else { return };
    let source = "nop\n.section .e,\"aw\"\n.p2align 4\n";
    let Some(object) = c.mc("riscv32", "a.s", source, &[]) else { return };
    let script = c.write(
        "s.ld",
        "PHDRS { text PT_LOAD; empty PT_LOAD; }\n\
         SECTIONS { . = 0x20000000; .text : { *(.text) } :text\n .e : { *(.e) } :empty }\n",
    );
    let out = c.link_ok("out", &["-T", script.to_str().unwrap(), "-e", "0"], &[&object]);
    crate::support::view("llvm-objcopy", &["-O", "binary"], &out);
}

/// `.tbss` first in RAM, with no `.tdata`, goes there: LLD leaves it at `.`,
/// in FLASH, from where its PT_LOAD cannot reach `.data`.
#[test]
fn a_leading_tbss_goes_in_its_own_region() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = "nop\n.section .tbss,\"awT\",@nobits\n.word 0\n.data\n.word 1\n.bss\n.space 8\n";
    let Some(object) = c.mc("riscv32", "a.s", source, &[]) else { return };
    for load in ["AT>FLASH", ""] {
        let script = c.write(
            "s.ld",
            &format!(
                "MEMORY {{ FLASH (rx) : ORIGIN = 0x20000000, LENGTH = 1M\n RAM (rwx) : ORIGIN = 0x80000000, LENGTH = 1M }}\n\
                 PHDRS {{ flash PT_LOAD; ram PT_LOAD; tls PT_TLS; }}\n\
                 SECTIONS {{ .text : {{ *(.text) }} >FLASH :flash\n .tbss : {{ *(.tbss) }} >RAM {load} :ram :tls\n\
                 .data : {{ *(.data) }} >RAM AT>FLASH :ram\n .bss : {{ *(.bss) }} >RAM :ram\n\
                 loaded = LOADADDR(.data); }}\n"
            ),
        );
        let out = c.link_ok("out", &["-T", script.to_str().unwrap(), "-e", "0"], &[&object]);
        let (tbss, data) = (section(&out, ".tbss").unwrap(), section(&out, ".data").unwrap());
        assert_eq!((tbss.addr, data.addr), (0x8000_0000, 0x8000_0000));
        let headers = crate::support::view("llvm-readelf", &["-lW"], &out);
        let wanted = format!(" 0x80000000 {:#x} ", crate::support::symbol_value(&out, "loaded"));
        assert!(headers.lines().any(|line| line.contains("LOAD") && line.contains(&wanted)), "{load}: {headers}");
    }
}

/// Relaxation puts the check of MEMORY regions off to the final layout. It then
/// read only what each held at its end, which hid a section outside its region
/// ahead of one inside.
#[test]
fn a_relaxed_link_refuses_a_section_outside_its_region() {
    let Some(c) = Case::new(&["llvm-mc"]) else { return };
    let source = "nop\n.section .a,\"aw\"\n.word 1\n.section .b,\"aw\"\n.word 1\n";
    for triple in ["riscv64", "loongarch64", "x86_64"] {
        let Some(object) = c.mc(triple, "a.s", source, &[]) else { continue };
        for (at, refused) in [("0x90000000", true), ("0x80000100", false)] {
            let script = c.write(
                "s.ld",
                &format!(
                    "MEMORY {{ RAM (rwx) : ORIGIN = 0x80000000, LENGTH = 64K }}\n\
                     SECTIONS {{ .a {at} : {{ *(.a) }} >RAM\n .b 0x80000000 : {{ *(.b) }} >RAM\n\
                     .text 0x80000200 : {{ *(.text) }} >RAM }}\n"
                ),
            );
            let out = c.path("out");
            let args = ["-T", script.to_str().unwrap(), "-e", "0", "-o", out.to_str().unwrap()];
            let linked = c.link(&args, &[&object]);
            let error = stderr(&linked);
            assert_eq!(!linked.status.success(), refused, "{triple} {at}: {error}");
            assert!(!refused || error.contains("section `.a' will not fit in region `RAM'"), "{triple}: {error}");
        }
    }
}
