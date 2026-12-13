#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

//! GNU positional archives. The validator sees only the original ordered
//! inputs and the linked image, never the extracted members or a linker map.

mod common;

use bald_validate::{Error, Options, validate};
use common::{assemble, link, run};
use std::fs;
use std::path::Path;
use std::process::Command;

fn archive(dir: &Path, name: &str, members: &[&str]) -> Vec<u8> {
    run(dir, Command::new("ar").args(["rcs", name]).args(members));
    fs::read(dir.join(name)).unwrap()
}

#[test]
fn an_extracted_member_can_pull_an_earlier_member() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ".globl _start\n_start: call first\nret\n");
    assemble(dir, "first.o", ".globl first\nfirst: call last\nret\n");
    assemble(dir, "last.o", ".globl last\nlast: ret\n");
    let lib = archive(dir, "lib.a", &["last.o", "first.o"]);
    let options = Options { gc_sections: true, ..Options::default() };
    let image = link(dir, &["entry.o", "lib.a"], options.gc_sections, options.stripped);
    let report = validate(&options, &[&entry, &lib], &image).unwrap();
    assert_eq!((report.sections, report.fields, report.bytes), (3, 2, 13));
    // An earlier archive would need Bald's backward-demand extension.
    assert!(matches!(validate(&options, &[&lib, &entry], &image), Err(Error::Unsupported(_))));
    run(dir, Command::new(env!("CARGO_BIN_EXE_bald-validate")).args(["--gc-sections", "out", "entry.o", "lib.a"]));
}

#[test]
fn same_size_competing_definitions_must_follow_archive_order() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ".globl _start\n_start: call pick\nret\n");
    assemble(dir, "left.o", ".globl pick\npick: mov $42,%eax\nret\n");
    let right = assemble(dir, "right.o", ".globl pick\npick: mov $71,%eax\nret\n");
    let left_first = archive(dir, "left.a", &["left.o", "right.o"]);
    let right_first = archive(dir, "right.a", &["right.o", "left.o"]);
    let options = Options { stripped: true, ..Options::default() };
    let left_image = link(dir, &["entry.o", "left.a"], options.gc_sections, options.stripped);
    let right_image = link(dir, &["entry.o", "right.a"], options.gc_sections, options.stripped);
    let inputs = [&entry[..], &left_first];
    let report = validate(&options, &inputs, &left_image).unwrap();
    assert_eq!(report, validate(&options, &[&entry, &right_first], &right_image).unwrap());
    assert_eq!(left_image.len(), right_image.len());
    assert!(matches!(validate(&options, &inputs, &right_image), Err(Error::Contradiction(_))));
    // As a direct input the losing member is now a duplicate strong definition.
    assert!(matches!(validate(&options, &[&entry, &left_first, &right], &left_image), Err(Error::Contradiction(_))));
}

#[test]
fn a_dead_strong_demand_pulls_the_member_that_satisfies_a_live_weak_reference() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let options = Options { gc_sections: true, ..Options::default() };
    let member = ".globl direct,relay\ndirect: ret\n.section .rodata\nrelay: .byte 101\n";
    assemble(dir, "member.o", member);
    let old_lib = archive(dir, "lib.a", &["member.o"]);
    let start = ".weak relay\n.globl _start\n_start: .quad relay\n.data\n.quad ";
    let active = assemble(dir, "entry.o", &format!("{start}direct\n"));
    let old_image = link(dir, &["entry.o", "lib.a"], options.gc_sections, options.stripped);
    let live = validate(&options, &[&active, &old_lib], &old_image).unwrap();
    assert_eq!((live.sections, live.fields, live.bytes), (2, 1, 9));

    let idle = assemble(dir, "entry.o", &format!("{start}0\n"));
    let retired = link(dir, &["entry.o", "lib.a"], options.gc_sections, options.stripped);
    let gone = validate(&options, &[&idle, &old_lib], &retired).unwrap();
    assert_eq!((gone.sections, gone.fields, gone.bytes), (1, 1, 8));
    assert!(matches!(validate(&options, &[&idle, &old_lib], &old_image), Err(Error::Contradiction(_))));

    // Restore the demand after changing one byte in the same member.
    fs::write(dir.join("entry.o"), &active).unwrap();
    assemble(dir, "member.o", &member.replace("101", "102"));
    let rebuilt = archive(dir, "lib.a", &["member.o"]);
    let restored = link(dir, &["entry.o", "lib.a"], options.gc_sections, options.stripped);
    let inputs = [&active[..], &rebuilt];
    assert_eq!(validate(&options, &inputs, &restored).unwrap(), live);
    for stale in [retired, old_image] {
        assert!(matches!(validate(&options, &inputs, &stale), Err(Error::Contradiction(_))));
    }
}
