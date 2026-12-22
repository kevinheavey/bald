//! Load addresses of OVERLAY members beside orphans and omitted members, and
//! of the sections after an empty or discarded one.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::PathBuf;

const SOURCE: &str = ".text\n.globl _start\n_start: ret\n\
    .section .one,\"a\",@progbits\n.long 1,1,1\n\
    .section .two,\"aw\",@progbits\n.fill 40,1,2\n\
    .section .loose,\"a\",@progbits\n.long 3,3\n\
    .section .after,\"aw\",@progbits\n.long 4\n\
    .section .note.GNU-stack,\"\",@progbits\n";

fn image(t: &TestDir, script: &str) -> PathBuf {
    t.write("script.ld", script);
    let image = t.path("image");
    let _ = std::fs::remove_file(&image);
    uncached(bald_bfd_executable())
        .args(["--no-fork", "--no-warn-rwx-segments", "-T"])
        .arg(t.path("script.ld"))
        .input_output(t.path("o.o"), &image)
        .checked_output();
    image
}

/// Each PT_LOAD's (address, load address, bytes in the file).
fn loads(image: &std::path::Path) -> Vec<(u64, u64, u64)> {
    let hex = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
    readelf_stdout(&["-lW"], image)
        .lines()
        .filter_map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            (fields.first() == Some(&"LOAD")).then(|| (hex(fields[2]), hex(fields[3]), hex(fields[4])))
        })
        .collect()
}

/// `.loose` has no place in the script and follows `.one`, the last read-only
/// section and the first member.
/// `.two` must load after both of them: it was given its run address, which
/// is where `.one` loads, and the link failed.
#[test]
fn a_member_loads_after_an_orphan_between_the_members() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object("o.s", SOURCE);
    let script = "SECTIONS { . = 0x10000; .text : { *(.text) }
        OVERLAY 0x20000 : { .one { *(.one) } .two { *(.two) } } }";
    let image = image(&t, script);
    let mut placed: Vec<_> = loads(&image).into_iter().map(|(_, load, size)| (load, load + size)).collect();
    placed.sort_unstable();
    assert!(placed.windows(2).all(|pair| pair[0].1 <= pair[1].0), "loads share load addresses: {placed:x?}");
    let two = loads(&image).into_iter().filter(|load| load.0 == 0x20000).map(|load| load.1).max();
    assert!(two >= Some(0x2000c + 8), "{:x?}", loads(&image));
}

/// GNU ld 2.44: with nothing in the first member, the overlay loads where it
/// runs or at its `AT`; `.text`'s load offset does not carry into it.
#[test]
fn an_omitted_first_member_does_not_pass_on_an_earlier_load_offset() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object("o.s", SOURCE);
    for (at, load) in [("", 0x20000), ("AT(0x8000000)", 0x0800_0000)] {
        let script = format!(
            "SECTIONS {{ . = 0x10000; .text : AT(0x9000000) {{ *(.text) }}
             OVERLAY 0x20000 : {at} {{ .none {{ *(.none) }} .two {{ *(.two) }} }}
             .after : {{ *(.after .one .loose) }} }}"
        );
        let loads = loads(&image(&t, &script));
        assert!(loads.iter().any(|l| (l.0, l.1) == (0x20000, load)), "`{at}': {loads:x?}");
        assert!(loads.iter().any(|l| (l.0, l.1) == (0x10000, 0x900_0000)), "`{at}': {loads:x?}");
    }
}

/// An object always has an empty `.bss`. GNU ld 2.44 moves past the output it
/// lands in when that assigns a symbol or `.`, and ignores it, aligned or
/// not, when it assigns nothing. Either way the next section keeps the load
/// offset of `.data`; bald gave it none, so a flash image lost it.
#[test]
fn sections_after_an_empty_bss_keep_the_load_offset() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object("o.s", &format!("{SOURCE}.data\n.long 7,7,7\n"));
    for (bss, after) in [
        (".bss : ALIGN(256) { bss = .; *(.bss) ebss = .; }", 0x20100),
        (".bss : ALIGN(256) { *(.bss) . = ALIGN(8); }", 0x20100),
        (".bss : ALIGN(256) { *(.bss) }", 0x2000c),
        (".bss : AT(0xa000000) ALIGN(256) { *(.bss) }", 0x2000c),
    ] {
        let script = format!(
            "SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} . = 0x20000;
             .data : AT(0x9000000) {{ *(.data) }} {bss}
             .after : {{ *(.after .one .two .loose) }} }}"
        );
        let image = image(&t, &script);
        let sections = readelf_stdout(&["-SW"], &image);
        assert!(sections.contains(&format!(" {after:016x} ")), "{bss}: {sections}");
        let covers = |l: &(u64, u64, u64)| l.0 <= after && after < l.0 + l.2;
        let loaded: Vec<_> = loads(&image).iter().filter(|l| covers(l)).map(|l| after - l.0 + l.1).collect();
        assert_eq!(loaded, [0x900_0000 + after - 0x20000], "{bss}: {:x?}", loads(&image));
    }
}

/// `AT>` carries to the next section in the same region only when it follows
/// directly: `/DISCARD/`, which is in no region, ends it in GNU ld.
#[test]
fn a_discard_ends_an_inherited_load_region() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object("o.s", &format!("{SOURCE}.data\n.long 7,7,7\n"));
    for (discard, load) in [("", 0x1_000d), ("/DISCARD/ : { *(.none) }", 0x2_000c)] {
        let script = format!(
            "MEMORY {{ rom (rx) : ORIGIN = 0x10000, LENGTH = 64K  ram (rwx) : ORIGIN = 0x20000, LENGTH = 64K }}
             SECTIONS {{ .text : {{ *(.text) }} > rom
             .data : {{ *(.data) }} > ram AT> rom {discard}
             .after : {{ *(.after) }} > ram
             .rest : {{ *(.one .two .loose) }} > rom }}"
        );
        let loads = loads(&image(&t, &script));
        let covers = |l: &&(u64, u64, u64)| l.0 <= 0x2000c && 0x2000c < l.0 + l.2;
        let after = loads.iter().find(covers).map(|l| 0x2000c - l.0 + l.1);
        assert_eq!(after, Some(load), "`{discard}': {loads:x?}");
    }
}
