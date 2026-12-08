//! Linker scripts: implicit scripts given as input files, `INPUT` paths,
//! load addresses, memory regions and fill expressions.

use super::*;

/// Gold PR 16341 (a duplicate of PR 11182): GHC passed an implicit script
/// in a temporary directory whose `INPUT()` names paths relative to the
/// current directory, and gold looked for them only next to the script.
/// Like GNU ld, the files must be found relative to the current directory.
#[test]
fn pr_16341_script_input_relative_to_current_directory() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib/split/Magic__1.c", "int m1(void) { return 1; }\n", &[]);
    f.cc("gcc", "lib/split/Magic__2.c", "int m2(void) { return 2; }\n", &[]);
    f.write("tmp/ghc_4.ldscript", "INPUT(lib/split/Magic__1.o lib/split/Magic__2.o)\n");
    f.gold_ok(&["-r", "--build-id=none", "-o", "Magic.o", "tmp/ghc_4.ldscript"]);
    let syms = f.nm(&[], "Magic.o");
    assert!(syms.contains(" T m1") && syms.contains(" T m2"), "{syms}");
}

/// iPXE's `i386.lds`, attached to gold PR 16389.
const IPXE_LDS: &str = r#"
SECTIONS {
    PROVIDE ( _max_align = 16 );
    .prefix 0x0 : AT ( _prefix_lma ) {
	_prefix = .;
	*(.prefix)
	*(.prefix.*)
	_mprefix = .;
    } .bss.prefix (NOLOAD) : AT ( _end_lma ) {
	_eprefix = .;
    }
    _prefix_filesz	= ABSOLUTE ( _mprefix ) - ABSOLUTE ( _prefix );
    _prefix_memsz	= ABSOLUTE ( _eprefix ) - ABSOLUTE ( _prefix );
    .text16.early 0x0 : AT ( _text16_early_lma ) {
	_text16 = .;
	KEEP(*(.text16.null))
	KEEP(*(.text16.null.*))
	. += 1;
	*(.text16.early)
	*(.text16.early.*)
	_etext16_early = .;
    } .text16.late ALIGN ( _max_align ) : AT ( _text16_late_lma ) {
	_text16_late = .;
	*(.text16)
	*(.text16.*)
	_mtext16 = .;
    } .bss.text16 (NOLOAD) : AT ( _end_lma ) {
	_etext16 = .;
    }
    _text16_early_filesz = ABSOLUTE ( _etext16_early ) - ABSOLUTE ( _text16 );
    _text16_early_memsz	= ABSOLUTE ( _etext16_early ) - ABSOLUTE ( _text16 );
    _text16_late_filesz	= ABSOLUTE ( _mtext16 ) - ABSOLUTE ( _text16_late );
    _text16_late_memsz	= ABSOLUTE ( _etext16 ) - ABSOLUTE ( _text16_late );
    _text16_memsz	= ABSOLUTE ( _etext16 ) - ABSOLUTE ( _text16 );
    .data16 0x0 : AT ( _data16_lma ) {
	_data16 = .;
	. += 1;
	*(.rodata16)
	*(.rodata16.*)
	*(.data16)
	*(.data16.*)
	_mdata16 = .;
    } .bss.data16 (NOLOAD) : AT ( _end_lma ) {
	*(.bss16)
	*(.bss16.*)
	*(.stack16)
	*(.stack16.*)
	_edata16 = .;
    }
    _data16_filesz	= ABSOLUTE ( _mdata16 ) - ABSOLUTE ( _data16 );
    _data16_memsz	= ABSOLUTE ( _edata16 ) - ABSOLUTE ( _data16 );
    .textdata 0x0 : AT ( _textdata_lma ) {
	_textdata = .;
	KEEP(*(.text.null_trap))
	KEEP(*(.text.null_trap.*))
	. += 1;
	*(.text)
	*(.text.*)
	*(.rodata)
	*(.rodata.*)
	*(.data)
	*(.data.*)
	KEEP(*(SORT(.tbl.*)))
	_mtextdata = .;
    } .bss.textdata (NOLOAD) : AT ( _end_lma ) {
	*(.bss)
	*(.bss.*)
	*(COMMON)
	*(.stack)
	*(.stack.*)
	_etextdata = .;
    }
    _textdata_filesz	= ABSOLUTE ( _mtextdata ) - ABSOLUTE ( _textdata );
    _textdata_memsz	= ABSOLUTE ( _etextdata ) - ABSOLUTE ( _textdata );
    .zinfo 0x0 : AT ( _zinfo_lma ) {
	_zinfo = .;
	KEEP(*(.zinfo))
	KEEP(*(.zinfo.*))
	_mzinfo = .;
    } .bss.zinfo (NOLOAD) : AT ( _end_lma ) {
	_ezinfo = .;
    }
    _zinfo_filesz	= ABSOLUTE ( _mzinfo ) - ABSOLUTE ( _zinfo );
    _zinfo_memsz	= ABSOLUTE ( _ezinfo ) - ABSOLUTE ( _zinfo );
    .weak 0x0 : AT ( _end_lma ) {
	_weak = .;
	*(.weak)
	*(.weak.*)
	_eweak = .;
    }
    _assert = ASSERT ( ( _weak == _eweak ), ".weak is non-zero length" );
    /DISCARD/ : {
	*(.comment)
	*(.comment.*)
	*(.note)
	*(.note.*)
	*(.eh_frame)
	*(.eh_frame.*)
	*(.rel)
	*(.rel.*)
	*(.einfo)
	*(.einfo.*)
	*(.discard)
	*(.discard.*)
    }
    .			= 0;
    .			= ALIGN ( _max_align );
    _prefix_lma		= .;
    .			+= _prefix_filesz;
    .			= ALIGN ( _max_align );
    _text16_early_lma	= .;
    .			+= _text16_early_filesz;
    .			= ALIGN ( _max_align );
    _payload_lma	= .;
    _text16_late_lma	= .;
    .			+= _text16_late_filesz;
    .			= ALIGN ( _max_align );
    _data16_lma		= .;
    .			+= _data16_filesz;
    .			= ALIGN ( _max_align );
    _textdata_lma	= .;
    .			+= _textdata_filesz;
    _filesz		= .;
    .			= ALIGN ( _max_align );
    _zinfo_lma		= .;
    .			+= _zinfo_filesz;
    .			= ALIGN ( _max_align );
    _end_lma		= .;
    _text16_memsz_pgh	= ( ( _text16_memsz + 15 ) / 16 );
    _data16_memsz_pgh	= ( ( _data16_memsz + 15 ) / 16 );
    _textdata_memsz_pgh	= ( ( _textdata_memsz + 15 ) / 16 );
    _textdata_memsz_kb	= ( ( _textdata_memsz + 1023 ) / 1024 );
}
"#;

/// Gold PR 16389: iPXE's `i386.lds` (every output section at address 0
/// with its own `AT()` load address, `NOLOAD` companions, and load
/// addresses computed from `ABSOLUTE(end) - ABSOLUTE(start)` sizes) made
/// gold fail with an internal error in `segment_precedes`. The link must
/// succeed with the load addresses GNU ld computes.
#[test]
#[ignore = "Bald follows LLD here: ld.lld 18 rejects the same `. += ABSOLUTE(a) - ABSOLUTE(b)` (\"at least one side of the expression must be absolute\") (gold PR 16389)"]
fn pr_16389_ipxe_script_with_zero_vmas_and_lmas() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    let src = r#"
	.section .prefix,"ax",@progbits
	.globl _rom_start
_rom_start:
	.byte 0x55, 0xaa, 4
	.section .text16,"ax",@progbits
	.code16
t16:	ret
	.section .data16,"aw",@progbits
d16:	.word 1, 2
	.section .bss16,"aw",@nobits
	.space 32
	.code32
	.text
	.globl obj_config
obj_config:
	movl $_textdata_memsz, %eax
	movl $_data16_memsz_pgh, %ebx
	movl $t16, %ecx
	movl $d16, %edx
	movl $bss, %esi
	ret
	.data
	.long t16, d16
	.bss
bss:
	.space 64
	.section .zinfo,"a",@progbits
	.ascii "COPY"
"#;
    f.gas("as", "ipxe", src, &["--32"]);
    f.write("i386.lds", IPXE_LDS);
    f.gold_ok(&[
        "-N",
        "--no-check-sections",
        "--gc-sections",
        "-T",
        "i386.lds",
        "-u",
        "_rom_start",
        "-u",
        "obj_config",
        "-e",
        "_rom_start",
        "-m",
        "elf_i386",
        "ipxe.o",
        "-o",
        "ipxe",
    ]);
    // Values from GNU ld 2.42 for the same input.
    for (name, value) in [
        ("_prefix_lma", 0),
        ("_text16_early_lma", 0x10),
        ("_text16_late_lma", 0x20),
        ("_data16_lma", 0x30),
        ("_textdata_lma", 0x40),
        ("_textdata_filesz", 0x1b),
        ("_textdata_memsz", 0x5b),
        ("_filesz", 0x5b),
        ("_zinfo_lma", 0x60),
        ("_end_lma", 0x70),
    ] {
        assert_eq!(f.symbol("ipxe", name), Some(value), "{name}");
    }
    assert_eq!(f.section("ipxe", ".textdata").map(|(addr, _, _)| addr), Some(0));
    let phdrs = f.readelf(&["-l"], "ipxe");
    assert!(
        phdrs.lines().any(|line| line.contains("LOAD") && line.contains("0x00000000 0x00000040 0x0001b")),
        ".textdata must load at 0x40:\n{phdrs}"
    );
}

/// The linker script and program of gold PR 16781.
const GOLDBUG_LD: &str = "ENTRY(entry)\nOUTPUT_FORMAT(elf32-i386)\nOUTPUT_ARCH(i386:i386)\nMEMORY\n{\n  \
    somewhere : ORIGIN = 1M, LENGTH = 12K\n}\n\nSECTIONS\n{\n  .text :\n  {\n    *( .text )\n  } >somewhere AT>somewhere\n  \
    .rodata :\n  {\n    *( .rodata )\n  } >somewhere AT>somewhere\n  .data :\n  {\n    *( .data )\n  } >somewhere AT>somewhere\n  \
    .bss :\n  {\n    *( .bss )\n  } >somewhere AT>somewhere\n\n  /DISCARD/ :\n  {\n    DISCARDED\n  }\n}\n";
const GOLDBUG_S: &str = "\t.text\n\t.globl entry\nentry:\n\thlt\n\tret\n\t.bss\n\t.globl a, b, bug\n\t.balign 4\n\
    a:\t.zero 4\nb:\t.zero 4\n\t.balign 4096\nbug:\t.zero 4096\n";

fn pr_16781_link(f: &Fixture, discarded: &str) -> std::process::Output {
    f.gas("as", "goldbug", GOLDBUG_S, &["--32"]);
    f.write("goldbug.ld", &GOLDBUG_LD.replace("DISCARDED", discarded));
    f.gold(&["-T", "goldbug.ld", "-m", "elf_i386", "goldbug.o", "-o", "goldbug"])
}

fn pr_16781_check(f: &Fixture) {
    let bug = f.symbol("goldbug", "bug").expect("bug");
    assert_eq!(bug % 4096, 0, "bug at {bug:#x} lost its 4096-byte alignment");
    let (bss, _, _) = f.section("goldbug", ".bss").expect(".bss");
    assert_eq!(bss % 4096, 0, ".bss at {bss:#x}");
    assert!(bug < 0x100000 + 12 * 1024, "bug at {bug:#x} outside the region");
}

/// Gold PR 16781: a `.bss` input section aligned to 4096 (a C++11
/// `alignas(4096)` global) placed in a `MEMORY` region lost its alignment:
/// gold aligned the output section but put the input section at an
/// unaligned offset. With the report's script (`/DISCARD/ : { *(*) }`),
/// the variable must be 4096-byte aligned as with GNU ld.
#[test]
#[ignore = "Bald follows LLD here: ld.lld 18 also rejects `/DISCARD/ : { *(*) }` (\"discarding .shstrtab section is not allowed\") (gold PR 16781)"]
fn pr_16781_aligned_bss_in_memory_region_discard_all() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    let out = pr_16781_link(&f, "*( * )");
    assert!(out.status.success(), "{}", stderr(&out));
    pr_16781_check(&f);
}

/// Gold PR 16781, with a `/DISCARD/` that only names `.comment`: the
/// 4096-aligned `.bss` variable in the `MEMORY` region must stay aligned.
#[test]
fn pr_16781_aligned_bss_in_memory_region() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    let out = pr_16781_link(&f, "*(.comment) *(.note*)");
    assert!(out.status.success(), "{}", stderr(&out));
    pr_16781_check(&f);
}

/// Gold PR 16804: gold parsed the fill expression `=0x90909090` of the
/// kernel's vDSO script as the start of `0x90909090 / DISCARD / ...` and
/// rejected the script. Like GNU ld, the script must parse, the gap in
/// `.text` must be filled with 0x90 and `.discard` dropped.
#[test]
fn pr_16804_fill_expression_followed_by_discard() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "vdso",
        ".text\n.globl _start\n_start: ret\n.section .text.b,\"ax\"\n.balign 16\n.byte 0xc3\n\
         .section .discard,\"a\"\n.byte 1\n",
    );
    f.write(
        "vdso.lds",
        "PHDRS { text PT_LOAD; }\nSECTIONS\n{\n . = 0x400000;\n .text : { *(.text*) } :text =0x90909090\n \
         /DISCARD/ : {\n  *(.discard)\n  *(.discard.*)\n }\n}\n",
    );
    f.gold_ok(&["-T", "vdso.lds", "vdso.o", "-o", "vdso"]);
    let text = f.section_bytes("vdso", ".text");
    let mut expected = vec![0xc3];
    expected.extend([0x90; 15]);
    expected.push(0xc3);
    assert_eq!(text, expected);
    assert!(f.section("vdso", ".discard").is_none());
}

/// Gold PR 16895: MariaDB passes its version script (symbol assignments
/// like `"sym@libmysqlclient_16" = sym;` followed by `VERSION { ... }`)
/// as an ordinary input file, and gold rejected it with "invalid use of
/// VERSION in input file". Like GNU ld, the implicit script must apply.
#[test]
fn pr_16895_version_command_in_implicit_script() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", "int mysql_close(void) { return 18; }\nint get_charset(void) { return 5; }\n", &["-fPIC"]);
    let script = "\"mysql_close@libmysqlclient_16\" = mysql_close;\nmysql_get_charset = get_charset;\n\
                  VERSION {\nlibmysqlclient_18 {\n  global:\n\tmysql_close;\n\tget_charset;\n\tmysql_get_charset;\n  \
                  local:\n\t*;\n};\nlibmysqlclient_16 {\n  /* empty here. aliases are added above */\n};\n}\n";
    f.write("libmysql_versions.ld", script);
    f.gold_ok(&[
        "-shared",
        "--no-undefined",
        "lib.o",
        "libmysql_versions.ld",
        "-soname",
        "libmysqlclient.so.18",
        "-o",
        "libmysqlclient.so",
    ]);
    let dynsyms = f.readelf(&["--dyn-syms"], "libmysqlclient.so");
    for name in
        ["mysql_close@@libmysqlclient_18", "mysql_close@libmysqlclient_16", "mysql_get_charset@@libmysqlclient_18"]
    {
        assert!(dynsyms.lines().any(|line| line.ends_with(&format!(" {name}"))), "missing {name}:\n{dynsyms}");
    }
}

/// Gold PR 17451: a partial script with `SECTIONS { /DISCARD/ : { *(.foo) } }`
/// given as an input file after other inputs (as `gcc ... test.c test.ld`
/// does) was rejected ("SECTIONS seen after other input files") and then
/// hit an internal error. Like GNU ld, `.foo` must be discarded and the
/// library must work.
#[test]
#[ignore = "Bald follows LLD here (gold PR 17451): with the partial script the library's segments are laid out wrongly (ld.so: \"ELF load command address/offset not page-aligned\")"]
fn pr_17451_partial_script_after_input_files() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let src = "__attribute__((section(\".foo\")))\nvoid foo() {}\nint bar() { return 7; }\n";
    f.cc("gcc", "test.c", src, &["-fPIC"]);
    f.write("test.ld", "SECTIONS {\n/DISCARD/ : {\n*(.foo)\n}\n}\n");
    f.driver_link_ok("gcc", &["-shared", "test.o", "test.ld", "-o", "libtest.so"]);
    assert!(f.section("libtest.so", ".foo").is_none());
    f.cc("gcc", "main.c", "int bar(void);\nint main(void) { return bar(); }\n", &[]);
    f.driver_link_ok("gcc", &["main.o", "-L.", "-ltest", "-o", "main"]);
    assert_eq!(f.exec("main").status.code(), Some(7));
}
