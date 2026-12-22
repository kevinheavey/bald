//! Linker scripts and layout options: MEMORY lengths, PHDRS with empty
//! segments, `.` inside output sections, dot-only output sections and
//! `-Ttext-segment`.

use super::*;

const START: &str = ".globl _start\n_start:\n  ret\n.data\n  .quad 1\n.section .note.GNU-stack,\"\",@progbits\n";

/// The script and checks of PR 12652, with MEMORY attributes `attributes`
/// on the `ram` region.
fn memory_lengths(f: &Fixture, attributes: &str) {
    f.asm("start", START);
    f.write(
        "memory.t",
        &format!(
            "MEMORY {{\n    flash (rx) :    ORIGIN = 0x00000000, LENGTH = 2M\n\
             ram ({attributes}) :    ORIGIN = 0x20000000, LENGTH = 512k\n\
             big (rw) : ORIGIN = 0x40000000, LENGTH = 2 * 1024 * 1024\n}}\n\
             SECTIONS {{\n  .text : {{ *(.text) }} > flash\n  .data : {{ *(.data) }} > ram\n\
             flash_len = LENGTH(flash);\n  ram_len = LENGTH(ram);\n  big_len = LENGTH(big);\n}}\n"
        ),
    );
    f.gold_ok(&["-T", "memory.t", "-o", "prog", "start.o"]);
    for (name, value) in [("flash_len", 2 << 20), ("ram_len", 512 << 10), ("big_len", 2 << 20)] {
        assert_eq!(f.symbol("prog", name), Some(value), "{name}");
    }
    assert_eq!(f.section("prog", ".data").map(|(address, ..)| address), Some(0x2000_0000));
}

/// Gold PR 12652: gold did not accept `K`/`M` suffixes (or expressions) on
/// MEMORY `LENGTH`s ("syntax error, unexpected STRING"). `2M`, `512k` and
/// `2 * 1024 * 1024` must be the lengths GNU ld gives them.
#[test]
fn pr_12652_memory_lengths_take_suffixes() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    memory_lengths(&f, "wax");
}

/// Gold PR 12652, the report's exact script: its `ram` region has the
/// attributes `(wiax)`, which GNU ld and gold accept (`i` is "initialized
/// data").
#[test]
fn pr_12652_memory_attributes_with_i_are_accepted() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    memory_lengths(&f, "wiax");
}

/// The kvm tool's `bios/rom.ld.S` (PR 12898): six PHDRS, of which only
/// `text` gets a section.
const ROM_SCRIPT: &str = "OUTPUT_FORMAT(\"elf32-i386\", \"elf32-i386\", \"elf32-i386\")\nOUTPUT_ARCH(i386)\n\n\
                          PHDRS {\n\ttext PT_LOAD FLAGS(5);\t\t/* R_E */\n\tdata PT_LOAD FLAGS(7);\t\t/* RWE */\n\
                          \tuser PT_LOAD FLAGS(5);\t\t/* R_E */\n\tpercpu PT_LOAD FLAGS(6);\t/* RW_ */\n\
                          \tinit PT_LOAD FLAGS(7);\t\t/* RWE */\n\tnote PT_NOTE FLAGS(0);\t\t/* ___ */\n}\n\n\
                          SECTIONS {\n\t. = 0;\n\t.text : { *(.text) } :text = 0x9090\n}\n";

/// Link the kvm BIOS stand-in: i386 code with `.rodata` and `.eh_frame`
/// orphans, as the report's objects have.
fn link_rom(f: &Fixture) {
    link_rom_as(f, |f, args| f.gold_ok(args));
}

/// A personality's link of the test directory.
type Link = fn(&Fixture, &[&str]) -> std::process::Output;

fn link_rom_as(f: &Fixture, link: Link) {
    for (name, body) in
        [("bios", "bios_intfake:\n  iret\n  call e820_query_map\n"), ("e820", "e820_query_map:\n  ret\n")]
    {
        f.asm32(name, &format!(
                ".text\n.globl {}\n{body}\n.section .rodata\n.long 1\n.text\nf_{name}:\n.cfi_startproc\n  ret\n.cfi_endproc\n",
                body.split(':').next().unwrap()
            ));
    }
    f.write("rom.ld", ROM_SCRIPT);
    link(f, &["-T", "rom.ld", "-o", "bios.elf", "bios.o", "e820.o"]);
}

/// Gold PR 12898: a PHDRS script declaring segments that get no sections
/// (the kvm tool's BIOS) gave "allocated section not in any segment" and
/// then an internal error in `segment_precedes`. The link must succeed with
/// `.text` in the first, R+E, PT_LOAD.
#[test]
fn pr_12898_phdrs_with_empty_segments_links() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    link_rom(&f);
    let headers = f.readelf(&["-l"], "bios.elf");
    let load =
        headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap_or_else(|| panic!("{headers}"));
    assert!(load.contains("R E"), "{headers}");
    let mapping = headers.split("Segment Sections...").nth(1).unwrap_or_default();
    assert!(mapping.lines().nth(1).is_some_and(|line| line.contains(".text")), "{headers}");
}

/// Gold PR 12898, the program headers: GNU ld and fixed gold write every
/// PHDRS entry of the script (five PT_LOADs and the PT_NOTE), empty or not.
/// ld.lld, whose rules Bald follows under the gold name, drops the LOADs
/// that get no section and keeps the note.
#[test]
fn pr_12898_every_phdrs_entry_is_written() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    let links: [(Link, _); 2] = [(|f, args| f.bfd_ok(args), (5, 1)), (|f, args| f.gold_ok(args), (1, 1))];
    for (link, expected) in links {
        link_rom_as(&f, link);
        let headers = f.readelf(&["-l"], "bios.elf");
        let loads = headers.lines().filter(|line| line.trim_start().starts_with("LOAD ")).count();
        let notes = headers.lines().filter(|line| line.trim_start().starts_with("NOTE ")).count();
        assert_eq!((loads, notes), expected, "{headers}");
    }
}

/// Gold PR 13023: an absolute value assigned to `.` inside an output
/// section (`. = 16;`, as in the kernel's `.vsyscall`) was taken as an
/// address, giving "dot may not move backward". As in GNU ld (and gold
/// since the fix) it is an offset from the section start: `. = 16` puts
/// `b` at 0x1010 and `. = 0x1010` at 0x2010.
#[test]
fn pr_13023_dot_assignment_in_section_is_relative() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc("foo.c", "__attribute__((section(\".a\"))) char a = 1;\n__attribute__((section(\".b\"))) char b = 2;\n", &[]);
    for (name, dot, want) in [("small", "16", 0x1010), ("large", "0x1010", 0x2010)] {
        let script = format!("{name}.lds");
        f.write(&script, &format!("SECTIONS {{\n .test 0x1000 : {{\n   *(.a)\n\n   . = {dot};\n   *(.b);\n }}\n}}\n"));
        let out = format!("{name}.o");
        f.gold_ok(&["-o", out.as_str(), "-T", script.as_str(), "foo.o"]);
        assert_eq!(f.symbol(&out, "a"), Some(0x1000), "{name}");
        assert_eq!(f.symbol(&out, "b"), Some(want), "{name}: `. = {dot}` is relative to .test");
    }
}

/// Gold PR 13023 under the `ld.lld` name: LLD 23.1.5 takes the value as an
/// address, so `. = 0x1010` puts `b` there. It refuses one behind `.`, such
/// as `. = 16`, which keeps GNU ld's meaning instead of failing the link.
/// `ld`, which scripts written for GNU ld reach, keeps that meaning for both.
#[test]
fn pr_13023_dot_assignment_ahead_is_an_address_under_ld_lld() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc("foo.c", "__attribute__((section(\".a\"))) char a = 1;\n__attribute__((section(\".b\"))) char b = 2;\n", &[]);
    for (driver, name, dot, want) in [
        ("ld.lld", "small", "16", 0x1010),
        ("ld.lld", "large", "0x1010", 0x1010),
        ("ld.lld", "absolute", "ABSOLUTE(0x1010)", 0x1010),
        ("ld", "small", "16", 0x1010),
        ("ld", "large", "0x1010", 0x2010),
    ] {
        let script = format!("{name}.lds");
        f.write(&script, &format!("SECTIONS {{\n .test 0x1000 : {{\n   *(.a)\n   . = {dot};\n   *(.b);\n }}\n}}\n"));
        let out = format!("{name}.o");
        let run = f
            .command(f.bald_plain(driver))
            .args(["-e", "0", "-o", out.as_str(), "-T", script.as_str(), "foo.o"])
            .output()
            .expect("run bald as ld.lld");
        assert!(run.status.success(), "{driver} {name}: {}", stderr(&run));
        assert_eq!(f.symbol(&out, "b"), Some(want), "{name}: `. = {dot}` under {driver}");
    }
}

/// Gold PR 13162: gold had no `-Ttext-segment` (it overloaded `-Ttext`
/// instead); gold has accepted it since 2013, as GNU ld does. It must set
/// the address of the first (text) segment.
#[test]
fn pr_13162_ttext_segment_sets_the_first_segment() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("start", START);
    f.gold_ok(&["-Ttext-segment=0x800000", "-o", "prog", "start.o"]);
    let headers = f.readelf(&["-l"], "prog");
    let first =
        headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap_or_else(|| panic!("{headers}"));
    assert!(first.contains(" 0x0000000000800000 "), "{headers}");
}

/// Gold PR 13163: an output section holding nothing but a dot assignment
/// (NaCl's `.reserve : { . = RESERVE_TOP - RESERVE_START; } :reserve`)
/// hit an internal error in `set_segment_offsets`; after the fix gold made
/// it PROGBITS file contents. As in GNU ld it must be NOBITS, ending at
/// `RESERVE_TOP`, in a PT_LOAD with no file contents. `RESERVE_TOP -
/// RESERVE_START` is a number (an absolute symbol less a symbol set from `.`
/// between sections: a number less a location is a length, though the
/// location alone would be an address, GNU ld PR 32867), so it is an offset
/// from the start of `.reserve`, by GNU ld's rules. ld.lld reads it as an
/// address and writes a shorter `.reserve`, as Bald does under that name.
#[test]
fn pr_13163_dot_only_section_takes_no_file_space() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm32(
        "boot",
        ".text\n.globl _start\n_start:\n  movl $1, %eax\n  int $0x80\n.section .rodata\n.long 1\n\
         .data\n.long 2\n.bss\n.long 0\n",
    );
    f.write(
        "boot.x",
        "ENTRY(_start)\nTEXT_START = 0x10000;\nRESERVE_TOP = 1 << 20;\n\
         PHDRS {\n  text PT_LOAD FILEHDR PHDRS;\n  data PT_LOAD;\n  reserve PT_LOAD FLAGS(0);\n\
         stack PT_GNU_STACK FLAGS(6);\n}\n\
         SECTIONS {\n  .text TEXT_START + SIZEOF_HEADERS : {\n    *(.note.gnu.build-id)\n    *(.text*)\n\
         *(.rodata*)\n    *(.eh_frame*)\n  } :text\n  etext = .;\n\
         . = (ALIGN(CONSTANT(MAXPAGESIZE)) -\n       ((CONSTANT(MAXPAGESIZE) - .) & (CONSTANT(MAXPAGESIZE) - 1)));\n\
         . = DATA_SEGMENT_ALIGN(CONSTANT(MAXPAGESIZE), CONSTANT(COMMONPAGESIZE));\n\
         .data : {\n    *(.data*)\n  } :data\n  .bss : {\n    *(.bss*)\n  }\n\
         . = ALIGN(CONSTANT(COMMONPAGESIZE));\n  RESERVE_START = .;\n\
         .reserve : {\n    . = RESERVE_TOP - RESERVE_START;\n  } :reserve\n\
         /DISCARD/ : {\n    *(.iplt)\n    *(.rel*)\n    *(.igot.plt)\n  }\n}\n",
    );
    f.gold_ok(&[
        "--build-id",
        "-m",
        "elf_i386",
        "-o",
        "boot",
        "--script=boot.x",
        "-z",
        "max-page-size=0x1000",
        "boot.o",
    ]);
    let sections = f.readelf(&["-S"], "boot");
    let reserve = sections.lines().find(|line| line.contains(" .reserve ")).unwrap_or_else(|| panic!("{sections}"));
    assert!(reserve.contains("NOBITS"), "{reserve}");
    let (address, _, size) = f.section("boot", ".reserve").unwrap();
    assert_eq!(address + size, 1 << 20, "{reserve}");
    let headers = f.readelf(&["-l"], "boot");
    let load = headers
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .find(|line| line.contains(&format!("{address:#010x}")))
        .unwrap_or_else(|| panic!("{headers}"));
    let fields: Vec<&str> = load.split_whitespace().collect();
    assert_eq!(fields[4], "0x00000", "the reserve PT_LOAD must have no file contents: {load}");
}

/// gold's `-r` keeps each COMDAT group's members in their own sections even
/// when a script pattern covers several groups. Bald merged them into one
/// `.data` listed in both groups: an invalid object whose final link loses
/// one group's symbols when the other group is a duplicate.
#[test]
fn relocatable_script_keeps_comdat_groups_apart() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "groups",
        ".section .data.k1,\"awG\",@progbits,k1,comdat\n.globl k1\nk1: .long 1\n\
         .section .data.k2,\"awG\",@progbits,k2,comdat\n.globl k2\nk2: .long 2\n",
    );
    f.write("r.t", "SECTIONS { .data : { *(.data .data.*) } }\n");
    f.gold_ok(&["-r", "-T", "r.t", "-o", "r.o", "groups.o"]);
    let groups = f.readelf(&["-gW"], "r.o");
    assert!(groups.contains(".data.k1") && groups.contains(".data.k2"), "{groups}");
}
