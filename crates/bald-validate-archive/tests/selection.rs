#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_archive::{Error, select};
use std::fs;
use std::path::Path;
use std::process::Command;

fn run(dir: &Path, tool: &str, args: &[&str]) {
    let result = Command::new(tool).args(args).current_dir(dir).output().unwrap();
    assert!(result.status.success(), "{tool} {args:?} {result:?}");
}

fn object(dir: &Path, name: &str, source: &str) -> Vec<u8> {
    fs::write(dir.join("input.s"), source).unwrap();
    run(dir, "as", &["--64", "-o", name, "input.s"]);
    fs::read(dir.join(name)).unwrap()
}

fn archive(dir: &Path, name: &str, members: &[&str]) -> Vec<u8> {
    let mut args = vec!["rcs", name];
    args.extend_from_slice(members);
    run(dir, "ar", &args);
    fs::read(dir.join(name)).unwrap()
}

#[test]
fn entry_demand_then_continue_the_current_pass_before_rescanning() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let first = object(dir, "first.o", ".weak b\nb: ret\n.globl c\nc: ret\n");
    let entry = object(dir, "entry-point-in-an-archive.o", ".globl _start\n_start: .quad b,c\n");
    let last = object(dir, "last.o", ".globl b\nb: .byte 23\n");
    let lib = archive(dir, "lib.a", &["first.o", "entry-point-in-an-archive.o", "last.o"]);
    // Restarting at index zero after loading _start would let the weak b
    // satisfy both demands and incorrectly skip the strong definition.
    assert_eq!(select(&[&lib]).unwrap(), [&entry[..], &last, &first]);
}

#[test]
fn weak_use_only_observes_a_member_pulled_by_strong_demand() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let weak = object(dir, "weak.o", ".globl _start\n.weak f\n_start: .quad f\n");
    let dead = object(dir, "dead.o", ".data\n.quad f\n");
    let f = object(dir, "f.o", ".weak f\nf: ret\n");
    let strong = object(dir, "strong.o", ".globl f\nf: .byte 23\n");
    let lib = archive(dir, "lib.a", &["f.o", "strong.o"]);
    assert_eq!(select(&[&weak, &lib]).unwrap(), [&weak[..]]);
    assert_eq!(select(&[&weak, &dead, &lib]).unwrap(), [&weak[..], &dead, &f]);
    // A passed archive may appear again explicitly. Bald's implicit backward
    // fallback lies outside this contract.
    assert!(matches!(select(&[&weak, &lib, &dead]), Err(Error::Unsupported(_))));
    assert_eq!(select(&[&weak, &lib, &dead, &lib]).unwrap(), [&weak[..], &dead, &f]);
    assert_eq!(select(&[&weak, &lib, &dead, &strong]).unwrap(), [&weak[..], &dead, &strong]);
}

#[test]
fn selected_definitions_conflict_even_if_a_later_gc_would_drop_them() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "entry.o", ".globl _start\n_start: .quad a,b\n");
    let a = object(dir, "a.o", ".globl a,other\na: ret\n.data\nother: .byte 1\n");
    object(dir, "b.o", ".globl b,other\nb: ret\n.data\nother: .byte 2\n");
    let lib = archive(dir, "lib.a", &["a.o", "b.o"]);
    assert!(matches!(select(&[&caller, &lib]), Err(Error::Contradiction(_))));
    let one = object(dir, "one.o", ".globl _start\n_start: .quad a\n");
    assert_eq!(select(&[&one, &lib]).unwrap(), [&one[..], &a]);
}

#[test]
fn index_must_match_even_unused_members_and_offsets_disambiguate_equal_names() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "entry.o", ".globl _start\n_start: .quad b\n");
    object(dir, "a.o", ".globl a\n.hidden a\na: ret\n");
    let b = object(dir, "b.o", ".globl b\nb: ret\n");
    let mut lib = archive(dir, "lib.a", &["a.o", "b.o"]);
    // GNU32 index starts after the magic and the 60-byte header.
    let word = |i| u32::from_be_bytes(lib[i..i + 4].try_into().unwrap()) as usize;
    assert_eq!(word(68), 2);
    let first = word(72);
    let second = word(76);
    assert_eq!(&lib[80..84], b"a\0b\0");
    lib[first..first + 3].copy_from_slice(b"b.o");
    assert_eq!(select(&[&caller, &lib]).unwrap(), [&caller[..], &b]);
    for pos in [71, 75, 79, 80, 82, first + 60] {
        let mut bad = lib.clone();
        bad[pos] ^= 1;
        assert!(matches!(select(&[&caller, &bad]), Err(Error::Unsupported(_))), "offset {pos}");
    }
    // Omit the last member despite an otherwise intact archive index.
    assert!(matches!(select(&[&caller, &lib[..second]]), Err(Error::Unsupported(_))));
    assert!(matches!(select(&[&caller, &lib[..lib.len() - 1]]), Err(Error::Unsupported(_))));
    assert!(matches!(select(&[&caller, b"!<thin>\n"]), Err(Error::Unsupported(_))));
    run(dir, "ar", &["rcS", "no-index.a", "b.o"]);
    let no_index = fs::read(dir.join("no-index.a")).unwrap();
    assert!(matches!(select(&[&caller, &no_index]), Err(Error::Unsupported(_))));
}
