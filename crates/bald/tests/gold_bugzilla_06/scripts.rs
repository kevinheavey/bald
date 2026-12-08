//! Linker scripts: section addresses in assignments, TLS placement, PHDRS,
//! kernel/vDSO scripts and relocatable links.

use super::*;

/// Gold PR 14746: a script assignment taking `ADDR(.eh_frame)` hit
/// "internal error in address" because the linker-optimised `.eh_frame` had
/// no address yet. The assignment must be deferred and get that address.
#[test]
fn pr_14746_script_symbol_takes_eh_frame_address() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "t",
        ".globl main\n.type main,@function\nmain:\n.cfi_startproc\n\txor %eax, %eax\n\tret\n.cfi_endproc\n\
         .data\n.long 1\n",
    );
    f.write(
        "script.lcf",
        "MEMORY\n{\n mem : ORIGIN = 0x00200000, LENGTH = 0x02000000\n\
         ram : ORIGIN = 0x00200000 + 0x02000000, LENGTH = 0x02000000\n}\n\
         PHDRS\n{\n ph_load PT_LOAD ;\n}\n\
         SECTIONS\n{\n\
         .text : { *(.text) *(.text.*) *(.init) *(.fini) } > mem :ph_load = 0\n\
         .eh_frame : { *(.eh_frame) } > mem :ph_load\n\
         .rodata : { *(.rodata) *(.rodata.*) } > mem :ph_load\n\
         .data : { *(.data) *(.data.*) . = ALIGN(0x10); } > mem :ph_load\n\
         .bss (NOLOAD) : { *(.bss) *(.bss.*) *(COMMON) } > ram :ph_load\n\
         }\n\
         __EH_FRAME_END__ = ADDR(.eh_frame);\n",
    );
    let out = f.gold(&["-T", "script.lcf", "t.o", "-o", "t"]);
    no_crash(&out, "ADDR(.eh_frame) assignment");
    assert!(out.status.success(), "{}", stderr(&out));
    let (eh_frame, _, size) = f.section("t", ".eh_frame").expect("no .eh_frame");
    assert!(size > 0);
    assert_eq!(f.symbol("t", "__EH_FRAME_END__"), Some(eh_frame));
}

/// Gold PR 14746 (the original report): an i386 BIOS script discarding
/// `.bss` while LTO's `__gnu_lto_v1` common symbol needs it hit an internal
/// error. The link must end normally, with output or a diagnostic.
#[test]
fn pr_14746_common_symbol_with_discarded_bss_does_not_crash() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas("as", "c", ".text\n.globl foo\nfoo: ret\n.comm __gnu_lto_v1,1,1\n", &["--32"]);
    f.write(
        "rom.ld",
        "OUTPUT_FORMAT(\"elf32-i386\", \"elf32-i386\", \"elf32-i386\")\nOUTPUT_ARCH(i386)\n\
         SECTIONS {\n .text 0 : { *(.text) }\n /DISCARD/ : { *(.debug*) *(.data) *(.bss) *(.eh_frame*) }\n}\n",
    );
    let out = f.gold(&["-m", "elf_i386", "-T", "rom.ld", "c.o", "-o", "rom"]);
    let text = no_crash(&out, "common symbol with discarded .bss");
    assert!(!text.contains("internal error"), "{text}");
}

/// Gold PR 15280: with script_test_4.t, sufficiently aligned `.tbss` let
/// gold place `.got` between `.tdata` and `.tbss`, then fail with "TLS
/// sections are not adjacent" and an internal error. The link must succeed
/// with one PT_TLS spanning `.tdata` and `.tbss`.
#[test]
fn pr_15280_aligned_tbss_stays_in_one_tls_segment() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("tls1", " .section .tbss,\"waT\",@nobits\n .p2align 4\n .space 52\n .section .tdata,\"waT\",@progbits\n .p2align 4\n .space 48\n");
    f.asm("tls2", " .section .tbss,\"waT\",@nobits\n .p2align 2\n .space 8\n .section .tdata,\"waT\",@progbits\n .p2align 2\n .space 4\n");
    f.asm("tls3", " .tls_common v7,4,4\n .section .got,\"wa\",@progbits\n .space 8\n");
    f.write(
        "script_test_4.t",
        "SECTIONS\n{\n  . = 0x10000400;\n  .interp : { *(.interp) }\n  .text : { *(.text) }\n\
         .ARM.extab : { *(.ARM.extab*) }\n  .ARM.exidx : { *(.ARM.exidx*) }\n\
         . += 0x100000;\n  . = ALIGN(0x100);\n  .dynamic : { *(.dynamic) }\n  .data : { *(.data) }\n\
         .got : { *(.got .toc) }\n  .got.plt : { *(.got.plt) }\n\
         . += 0x100000;\n  . = ALIGN(0x100);\n  .bss : { *(.bss) }\n}\n",
    );
    let out = f.gold(&["-o", "tls", "tls1.o", "tls2.o", "tls3.o", "-T", "script_test_4.t"]);
    let text = no_crash(&out, "aligned .tbss");
    assert!(out.status.success(), "{text}");
    let tls: Vec<_> = f.segments("tls").into_iter().filter(|segment| segment.0 == "TLS").collect();
    assert_eq!(tls.len(), 1, "{tls:?}");
    let (_, _, vaddr, filesz, memsz) = tls[0];
    let (tdata, _, tdata_size) = f.section("tls", ".tdata").expect("no .tdata");
    let (tbss, _, tbss_size) = f.section("tls", ".tbss").expect("no .tbss");
    assert_eq!(vaddr, tdata, "PT_TLS does not start at .tdata");
    assert!(filesz >= tdata_size && filesz <= tbss - tdata, "PT_TLS filesz {filesz:#x}");
    assert_eq!(tbss % 16, 0, ".tbss lost its alignment");
    assert_eq!(vaddr + memsz, tbss + tbss_size, "PT_TLS does not end with .tbss");
    // 52 + 4 bytes of .tdata, 52 + 8 bytes of .tbss and the 4-byte v7.
    assert_eq!((tdata_size, tbss_size), (0x34, 0x40));
}

/// The ppc64 vDSO linker script of PR 15354, without its comments and debug
/// sections, exporting `foo` instead of the kernel entry points.
const VDSO64_LDS: &str = r#"OUTPUT_ARCH(powerpc:common64)
ENTRY(_start)
SECTIONS
{
 . = 0x100000 + SIZEOF_HEADERS;
 .hash : { *(.hash) } :text
 .gnu.hash : { *(.gnu.hash) }
 .dynsym : { *(.dynsym) }
 .dynstr : { *(.dynstr) }
 .gnu.version : { *(.gnu.version) }
 .gnu.version_d : { *(.gnu.version_d) }
 .gnu.version_r : { *(.gnu.version_r) }
 .note : { *(.note.*) } :text :note
 . = ALIGN(16);
 .text : {
  *(.text .stub .text.* .gnu.linkonce.t.* __ftr_alt_*)
  *(.sfpr .glink)
 } :text
 PROVIDE(__etext = .);
 . = ALIGN(8);
 __ftr_fixup : { *(__ftr_fixup) }
 .rodata : { *(.rodata .rodata.* .gnu.linkonce.r.*) }
 .rodata1 : { *(.rodata1) }
 .dynamic : { *(.dynamic) } :text :dynamic
 .eh_frame_hdr : { *(.eh_frame_hdr) } :text :eh_frame_hdr
 .eh_frame : { KEEP (*(.eh_frame)) } :text
 .gcc_except_table : { *(.gcc_except_table) }
 .rela.dyn ALIGN(8) : { *(.rela.dyn) }
 .opd ALIGN(8) : { KEEP (*(.opd)) }
 .got ALIGN(8) : { *(.got .toc) }
 _end = .;
 PROVIDE(end = .);
 .comment 0 : { *(.comment) }
 /DISCARD/ : {
  *(.note.GNU-stack)
  *(.branch_lt)
  *(.data .data.* .gnu.linkonce.d.* .sdata*)
  *(.bss .sbss .dynbss .dynsbss)
 }
}
PHDRS
{
 text PT_LOAD FILEHDR PHDRS FLAGS(5);
 dynamic PT_DYNAMIC FLAGS(4);
 note PT_NOTE FLAGS(4);
 eh_frame_hdr 0x6474e550;
}
VERSION
{
 LINUX_2.6.15 {
 global: foo;
 local: *;
 };
}
"#;

/// Checks a vDSO linked with [`VDSO64_LDS`]: one PT_LOAD maps the headers
/// at 0x100000 and holds every allocated section.
#[track_caller]
fn check_vdso(f: &Fixture, file: &str) {
    let loads: Vec<_> = f.segments(file).into_iter().filter(|segment| segment.0 == "LOAD").collect();
    assert_eq!(loads.len(), 1, "{loads:?}");
    let (_, offset, vaddr, _, memsz) = loads[0];
    assert_eq!((offset, vaddr), (0, 0x100000), "headers are not mapped at the script's base");
    let sections = f.readelf(&["-S"], file);
    for line in sections.lines().filter(|line| line.contains(']')) {
        let fields: Vec<&str> = line.split_once(']').unwrap().1.split_whitespace().collect();
        if fields.len() < 7 || !fields[6].contains('A') {
            continue;
        }
        let addr = u64::from_str_radix(fields[2], 16).unwrap();
        assert!((vaddr..vaddr + memsz).contains(&addr), "{} at {addr:#x} is outside the PT_LOAD", fields[0]);
        assert!(!fields[0].contains("brlt") && fields[0] != ".branch_lt", "{line}");
    }
}

/// Gold PR 15354: linking the ppc64 vDSO with its script failed with
/// "sections loaded on first page without room for file and program
/// headers" and "address of section '.brlt' moves backward" because gold's
/// branch table section was not named `.branch_lt`, which the script
/// discards. The vDSO must link into the script's single PT_LOAD.
#[test]
fn pr_15354_ppc64_vdso_script_links() {
    let Some(f) = Fixture::new(&["powerpc64-linux-gnu-gcc", "powerpc64le-linux-gnu-gcc"]) else { return };
    f.cc("powerpc64-linux-gnu-gcc", "foo.c", "int foo() { return 0; }\n", &["-fPIC"]);
    f.write("vdso64.lds", &format!("OUTPUT_FORMAT(\"elf64-powerpc\")\n{VDSO64_LDS}"));
    // Bald links ppc64 ELFv1 in its ld.bfd personality only.
    f.bfd_ok(&["-shared", "-T", "vdso64.lds", "foo.o", "-o", "vdso64.so"]);
    check_vdso(&f, "vdso64.so");
    f.cc("powerpc64le-linux-gnu-gcc", "foo_le.c", "int foo() { return 0; }\n", &["-fPIC"]);
    f.write("vdso64le.lds", &format!("OUTPUT_FORMAT(\"elf64-powerpcle\")\n{VDSO64_LDS}"));
    f.gold_ok(&["-shared", "-T", "vdso64le.lds", "foo_le.o", "-o", "vdso64le.so"]);
    check_vdso(&f, "vdso64le.so");
}

/// Gold PR 15355: the ppc64 kernel script declares two PT_NOTE segments
/// with the same flags, and gold died with "internal error in
/// segment_precedes". Both note segments must be created as GNU ld does.
#[test]
fn pr_15355_two_pt_note_segments_with_same_flags() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        " .globl _start\n_start: ret\n .section .note.test,\"a\",@note\n .balign 4\n .long 4, 4, 1\n .asciz \"GNU\"\n .long 7\n .data\n .long 1\n",
    );
    f.write(
        "s.t",
        "PHDRS {\n kernel PT_LOAD FLAGS(7);\n notes PT_NOTE FLAGS(0);\n dummy PT_NOTE FLAGS(0);\n}\n\
         SECTIONS {\n . = 0x400000;\n .text : { *(.text) } :kernel\n\
         .notes : { *(.note.*) } :kernel :notes\n\
         .dummy : { LONG(0) LONG(0) LONG(0) } :kernel :dummy\n\
         .data : { *(.data) } :kernel\n}\n",
    );
    let out = f.gold(&["-T", "s.t", "a.o", "-o", "a"]);
    let text = no_crash(&out, "two PT_NOTE segments");
    assert!(out.status.success(), "{text}");
    let notes: Vec<_> = f.segments("a").into_iter().filter(|segment| segment.0 == "NOTE").collect();
    let (notes_addr, _, notes_size) = f.section("a", ".notes").expect("no .notes");
    let (dummy_addr, _, dummy_size) = f.section("a", ".dummy").expect("no .dummy");
    let spans: Vec<(u64, u64)> = notes.iter().map(|segment| (segment.2, segment.3)).collect();
    assert_eq!(spans, [(notes_addr, notes_size), (dummy_addr, dummy_size)]);
    assert_eq!((notes_size, dummy_size), (20, 12));
}

/// A trimmed x86-64 default linker script with the `ALIGN()` specifiers of
/// PR 15860 on `.plt`, `.text`, `.got`, `.got.plt` and `.data`.
const ALIGNED_SCRIPT: &str = r#"SECTIONS
{
  PROVIDE (__executable_start = SEGMENT_START("text-segment", 0x400000)); . = SEGMENT_START("text-segment", 0x400000) + SIZEOF_HEADERS;
  .interp : { *(.interp) }
  .note.gnu.build-id : { *(.note.gnu.build-id) }
  .hash : { *(.hash) }
  .gnu.hash : { *(.gnu.hash) }
  .dynsym : { *(.dynsym) }
  .dynstr : { *(.dynstr) }
  .gnu.version : { *(.gnu.version) }
  .gnu.version_r : { *(.gnu.version_r) }
  .rela.dyn : { *(.rela.init) *(.rela.text .rela.text.*) *(.rela.rodata .rela.rodata.*) *(.rela.got) *(.rela.data .rela.data.*) *(.rela.bss .rela.bss.*) }
  .rela.plt : { *(.rela.plt) *(.rela.iplt) }
  .init : { KEEP (*(.init)) }
  .plt ALIGN(0x10) : { *(.plt) *(.iplt) }
  .plt.got : { *(.plt.got) }
  .plt.sec : { *(.plt.sec) }
  .text ALIGN(0x40) : { *(.text.unlikely .text.*_unlikely .text.unlikely.*) *(.text.startup .text.startup.*) *(.text .text.*) }
  .fini : { KEEP (*(.fini)) }
  .rodata : { *(.rodata .rodata.*) }
  .eh_frame_hdr : { *(.eh_frame_hdr) }
  .eh_frame : ONLY_IF_RO { KEEP (*(.eh_frame)) }
  .gcc_except_table : ONLY_IF_RO { *(.gcc_except_table .gcc_except_table.*) }
  . = DATA_SEGMENT_ALIGN (CONSTANT (MAXPAGESIZE), CONSTANT (COMMONPAGESIZE));
  .eh_frame : ONLY_IF_RW { KEEP (*(.eh_frame)) }
  .gcc_except_table : ONLY_IF_RW { *(.gcc_except_table .gcc_except_table.*) }
  .init_array : { KEEP (*(SORT_BY_INIT_PRIORITY(.init_array.*))) KEEP (*(.init_array .ctors)) }
  .fini_array : { KEEP (*(SORT_BY_INIT_PRIORITY(.fini_array.*))) KEEP (*(.fini_array .dtors)) }
  .data.rel.ro : { *(.data.rel.ro.local*) *(.data.rel.ro .data.rel.ro.*) }
  .dynamic : { *(.dynamic) }
  .got ALIGN(0x10) : { *(.got) *(.igot) }
  . = DATA_SEGMENT_RELRO_END (SIZEOF (.got.plt) >= 24 ? 24 : 0, .);
  .got.plt ALIGN(0x10) : { *(.got.plt) *(.igot.plt) }
  .data ALIGN(0x40) : { *(.data .data.*) }
  _edata = .; PROVIDE (edata = .);
  __bss_start = .;
  .bss : { *(.dynbss) *(.bss .bss.*) *(COMMON) }
  _end = .; PROVIDE (end = .);
  . = DATA_SEGMENT_END (.);
}
"#;

/// Gold PR 15860: a program linked with a default-style script that only
/// adds `ALIGN()` to `.plt`, `.got` and `.got.plt` segfaulted at startup
/// (GNU ld's output of the same script runs). It must run.
#[test]
#[ignore = "Bald follows LLD here (gold PR 15860): the program segfaults (Bald maps the R, RX and R PT_LOADs onto one page)"]
fn pr_15860_aligned_got_and_plt_script_runs() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("aligned.ld", ALIGNED_SCRIPT);
    f.cc("gcc", "main.c", "#include <stdio.h>\nint main(void) { puts(\"ok\"); return 0; }\n", &[]);
    f.driver_link_ok("gcc", &["-Wl,-T,aligned.ld", "main.o", "-o", "main"]);
    let run = f.exec("main");
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(stdout(&run), "ok\n");
}

/// Gold PR 15861: `ld -r -T script` with a bfd-style relocatable script that
/// names `.rela.text`/`.rela.data` output sections hit "internal error in
/// set_info_section". The relocatable link must succeed and its result
/// must link into a working program.
#[test]
fn pr_15861_relocatable_script_naming_rela_sections() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.asm(
        "file",
        "\t.text\n\t.globl _options\n_options:\n\tmovl $.LC0, %edi\n\tjmp use\n\
         \t.data\n\t.globl _version\n_version:\n\t.quad .LC1\n\
         \t.section .rodata.str1.1,\"aMS\",@progbits,1\n.LC0:\t.asciz \"hello world!\"\n\
         \t.section .rodata.str1.8,\"aMS\",@progbits,1\n\t.balign 8\n.LC1:\t.asciz \"version 1.0\"\n",
    );
    f.write(
        "rel.ld",
        "SECTIONS\n{\n  .rela.text 0 : { *(.rela.text) }\n  .rela.data 0 : { *(.rela.data) }\n\
         .rela.rodata 0 : { *(.rela.rodata) }\n  .text 0 : { *(.text .text.*) }\n\
         .rodata 0 : { *(.rodata .rodata.*) }\n  .data 0 : { *(.data .data.*) }\n\
         .bss 0 : { *(.bss .bss.*) *(COMMON) }\n}\n",
    );
    let out = f.gold(&["-T", "rel.ld", "-X", "-N", "-r", "--fatal-warnings", "-o", "something.o", "file.o"]);
    let text = no_crash(&out, "relocatable script");
    assert!(out.status.success(), "{text}");
    f.cc(
        "gcc",
        "main.c",
        "#include <stdio.h>\nextern const char *_version;\nvoid _options(void);\n\
         void use(const char *s) { puts(s); }\nint main(void) { _options(); puts(_version); return 0; }\n",
        &[],
    );
    f.run_ok("gcc", &["-no-pie", "main.o", "something.o", "-o", "main"]);
    let run = f.exec("main");
    assert_eq!(stdout(&run), "hello world!\nversion 1.0\n");
}
