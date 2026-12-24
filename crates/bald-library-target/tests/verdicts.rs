//! Verdicts on files that GNU ld 2.44 takes or skips for x86-64.

use bald_library_target::{Library, Machine, object_suits, suits};

const X86_64: Machine = [2, 1, 62, 0];

struct Bytes(Vec<u8>);

impl Library for Bytes {
    fn head(&mut self, at: usize) -> Option<[u8; 20]> {
        self.0.get(at..)?.first_chunk().copied()
    }
    fn header(&mut self, at: usize) -> Option<[u8; 60]> {
        self.0.get(at..)?.first_chunk().copied()
    }
    fn text(&mut self) -> Option<Vec<u8>> {
        Some(self.0.clone())
    }
}

fn takes(file: impl Into<Vec<u8>>) -> bool {
    let mut file = Bytes(file.into());
    let first = file.head(0).unwrap();
    let name = b"elf64-x86-64";
    suits(X86_64, name, name, &first, &mut file).unwrap()
}

fn object(kind: u8, machine: u8) -> Vec<u8> {
    let mut head = b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0".to_vec();
    head.extend([kind, 0, machine, 0]);
    head
}

fn member(name: &str, contents: &[u8]) -> Vec<u8> {
    let mut out = format!("{name:<48}{:<10}`\n", contents.len()).into_bytes();
    out.extend(contents);
    out.resize(out.len().next_multiple_of(2), b'\n');
    out
}

#[test]
fn every_kind_of_object_is_judged() {
    for kind in 0..6 {
        assert!(takes(object(kind, 62)));
        assert!(!takes(object(kind, 3)));
    }
    assert!(object_suits(X86_64, b"some other file.....") && takes(*b"BC\xc0\xde\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0"));
}

#[test]
fn an_archive_is_judged_by_its_first_member() {
    let archive = |members: &[Vec<u8>]| [b"!<arch>\n".to_vec(), members.concat()].concat();
    let (good, wrong) = (object(1, 62), object(1, 3));
    for index in ["/", "//", "/SYM64/", "/<ECSYMBOLS>/", "__.SYMDEF", "__.SYMDEF SORTED"] {
        assert!(!takes(archive(&[member(index, b"odd"), member("a.o/", &wrong), member("b.o/", &good)])));
        assert!(takes(archive(&[member(index, b"odd"), member("a.o/", &good), member("b.o/", &wrong)])));
    }
    let long = [b"a long name\0".to_vec(), wrong.clone()].concat();
    assert!(!takes(archive(&[member("#1/12", &long)])));
    // What a later stage refuses or ignores.
    assert!(takes(archive(&[member("/", b"")])));
    assert!(takes(archive(&[member("a.o/", b"text"), member("b.o/", &wrong)])));
    assert!(takes(archive(&[b"a broken header, which is longer than sixty bytes in all..........".to_vec()])));
}

#[test]
fn a_script_is_judged_by_the_names_of_its_formats() {
    for text in [
        "OUTPUT_FORMAT(elf64-x86-64) GROUP(a.o)",
        "OUTPUT_FORMAT(\"elf64-x86-64\", \"elf32-i386\", \"elf32-i386\")",
        "/* OUTPUT_FORMAT(elf32-i386) */ GROUP(a.o)",
        "# OUTPUT_FORMAT(elf32-i386)\nGROUP(a.o)",
        "INPUT(a.o) \"OUTPUT_FORMAT\" (elf32-i386)",
    ] {
        assert!(takes(text), "{text}");
    }
    for text in [
        "OUTPUT_FORMAT(elf32-i386) GROUP(a.o)",
        "GROUP(a.o) { OUTPUT_FORMAT ( elf32-i386 ) }",
        "INPUT(OUTPUT_FORMAT(elf32-i386)) INPUT(a.o)",
        "OUTPUT_FORMAT(elf64-x86-64-freebsd) INPUT(a.o)",
        "OUTPUT_FORMAT(\"elf32-i386\", \"elf64-x86-64\", \"elf64-x86-64\")",
        "OUTPUT_FORMAT(elf64-x86-64,elf64-x86-64,elf64-x86-64)",
        "OUTPUT_FORMAT(elf64-x86-64) OUTPUT_FORMAT(elf32-i386)",
    ] {
        assert!(!takes(text), "{text}");
    }
}
