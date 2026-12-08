//! Linker-script issues reported against cross targets.

use crate::support::{Case, section, section_bytes, stderr, symbol_value};

/// LLD #115266: GNU's AVR scripts collect constructors with
/// `KEEP(SORT(*)(.ctors))`, a file-name pattern wrapped in SORT. LLD fails to
/// parse it ("`)` expected, but got `(`"); GNU ld accepts it and sorts the
/// matching input sections by file name.
#[test]
#[ignore = "Bald shares LLD #115266: ld.lld mode refuses SORT around a file-name pattern"]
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
#[ignore = "Bald shares LLD #130058: ld.lld mode fills every gap with the last FILL pattern"]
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
#[ignore = "Bald shares LLD #202266: `.` counts from zero inside a non-SHF_ALLOC section"]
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

/// LLD #222577: OVERLAY members may be assigned to a PHDRS segment, either
/// as `OVERLAY ... { ... } :text` or per member. LLD fails to parse the first
/// form and gives both members one load address and file offset in the
/// second; GNU ld places them one after the other in the segment.
#[test]
#[ignore = "Bald shares LLD #222577: OVERLAY `:phdr` is a parse error, members in a phdr overlap"]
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
#[ignore = "Bald shares LLD #222593: one LMA-VMA offset per segment, the AT is ignored"]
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
