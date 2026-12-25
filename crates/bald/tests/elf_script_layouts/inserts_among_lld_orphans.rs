//! `INSERT` beside a section no script describes, in LLD mode: the places
//! and errors are LLD 23.1.5's.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;

const SOURCE: &str = ".globl _start\n.text\n_start: ret\n.section .text.hot,\"ax\"\nnop\n\
    .section .rodata,\"a\"\n.quad 1\n.section .extra,\"a\"\n.quad 2\n.section .more,\"a\"\n.quad 3\n\
    .section .even,\"a\"\n.quad 4\n.data\n.quad 5\n.section .kept,\"aw\"\n.quad 6\n\
    .bss\n.zero 8\n.section .bss.y,\"aw\",@nobits\n.zero 8\n\
    .section .note.GNU-stack,\"\",@progbits\n";
const MAIN: &str = "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { *(.data) } }";

/// The allocated sections in order, each with its address, or the error.
fn link(script: &str) -> Option<Result<String, String>> {
    let mut t = TestDir::x86_64()?;
    t.add_source("a.s", SOURCE);
    let script = t.write("s.ld", script);
    let (image, output) = t.link(&["-flavor", "ld.lld", "-T", script.to_str().unwrap()]);
    if !output.status.success() {
        return Some(Err(String::from_utf8_lossy(&output.stderr).into_owned()));
    }
    let sections = readelf_stdout(&["-SW"], &image);
    let allocated = sections.lines().filter_map(|line| {
        let fields: Vec<_> = line.split_once("] ")?.1.split_whitespace().collect();
        let address = || u64::from_str_radix(fields[2], 16).unwrap();
        (fields.len() > 7 && fields[6].contains('A')).then(|| format!("{}@{:x}", fields[0], address()))
    });
    Some(Ok(allocated.collect::<Vec<_>>().join(" ")))
}

/// LLD puts a description beside the orphan it names and then sorts the
/// orphans by kind, so it stays there only among sections of its own kind.
/// An orphan may be one LLD makes itself, or another such description.
#[test]
fn lld_inserts_go_beside_orphans() {
    let more = "SECTIONS { .mine : { *(.more) } } INSERT";
    let after = ".text@10020 .text.hot@10021 .data@10022";
    let kept = "@1002a .bss@10032 .bss.y@1003a";
    for (inserts, read_only, writable) in [
        (format!("{more} AFTER .rodata;"), ".rodata@10000 .mine@10008 .extra@10010 .even@10018", ".kept"),
        (format!("{more} BEFORE .extra;"), ".rodata@10000 .mine@10008 .extra@10010 .even@10018", ".kept"),
        (format!("{more} BEFORE .bss.y;"), ".rodata@10000 .extra@10008 .even@10010 .mine@10018", ".kept"),
        (
            "SECTIONS { .mine : { *(.more) } .other : { *(.even) } } INSERT AFTER .extra;
             SECTIONS { .third : { *(.kept) } } INSERT BEFORE .mine;"
                .into(),
            ".rodata@10000 .extra@10008 .mine@10010 .other@10018",
            ".third",
        ),
        (
            "SECTIONS { .mine : { *(.kept) } } INSERT AFTER .got;".into(),
            ".rodata@10000 .extra@10008 .more@10010 .even@10018",
            ".mine",
        ),
        (
            format!("{more} AFTER .extra; SECTIONS {{ .third : {{ *(.rodata) }} }} INSERT AFTER .mine;"),
            ".extra@10000 .mine@10008 .third@10010 .even@10018",
            ".kept",
        ),
    ] {
        let Some(found) = link(&format!("{MAIN} {inserts}")) else { return };
        assert_eq!(found.as_deref(), Ok(&*format!("{read_only} {after} {writable}{kept}")), "{inserts}");
    }
}

/// `INSERT`s apply in order: where the anchor's own comes later, the first
/// goes beside it while it is still the script's last description.
#[test]
fn an_lld_insert_beside_a_description_moved_later_stays_in_the_script() {
    let script = format!(
        "{MAIN} SECTIONS {{ .third : {{ *(.rodata) }} }} INSERT AFTER .mine;
         SECTIONS {{ .mine : {{ *(.more) }} }} INSERT AFTER .extra;"
    );
    let Some(found) = link(&script) else { return };
    let places = ".text@10000 .text.hot@10001 .data@10002 .kept@1000a .bss@10012 .bss.y@1001a \
        .third@10022 .extra@1002a .mine@10032 .even@1003a";
    assert_eq!(found.as_deref(), Ok(places));
}

/// The orphans behind such a description continue its memory region.
#[test]
fn lld_orphans_continue_the_region_of_an_insert_among_them() {
    let script = "MEMORY { a : ORIGIN = 0x10000, LENGTH = 0x1000 b : ORIGIN = 0x20000, LENGTH = 0x1000 }
        SECTIONS { .text : { *(.text) } > a .data : { *(.data) } > a }
        SECTIONS { .mine : { *(.more) } > b } INSERT AFTER .extra;";
    let Some(found) = link(script) else { return };
    let places = ".text@10000 .text.hot@10001 .rodata@10002 .extra@1000a .mine@20000 .even@20008 \
        .data@10012 .kept@1001a .bss@10022 .bss.y@1002a";
    assert_eq!(found.as_deref(), Ok(places));
}

/// No link has such a section: not named by any input, or one LLD makes
/// that a pattern puts in another section.
#[test]
fn lld_refuses_an_insert_beside_nothing() {
    for (main, insert, side) in [
        (MAIN, "AFTER .nope", "after .nope"),
        ("SECTIONS { .text : { *(.text) } .zero : { *(.bss .bss.*) } }", "BEFORE .bss", "before .bss"),
    ] {
        let script = format!("{main} SECTIONS {{ .mine : {{ *(.more) }} }} INSERT {insert};");
        let Some(found) = link(&script) else { return };
        let error = found.expect_err(side);
        assert!(error.contains(&format!("unable to INSERT .mine {side}: section not found")), "{error}");
    }
}

/// A description beside the linker-made section of its own name, which moves
/// with it, is an error as in LLD.
#[test]
fn an_lld_insert_beside_its_own_linker_made_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", SOURCE);
    let script = "SECTIONS { .dynamic : { *(.dynamic) *(.more) } /DISCARD/ : { *(.dynamic) } } INSERT AFTER .dynamic;";
    let script = t.write("s.ld", script);
    let (_, output) = t.link(&["-flavor", "ld.lld", "-pie", "-T", script.to_str().unwrap()]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && error.contains("the group's own section .dynamic"), "{error}");
}
