#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

const ENTRY: &str = ".globl _start\n_start: call foo\nret\n";

// The only observable difference between the two candidates is *which*
// object the live pointer denotes. Retain both possible referents so either
// address looks plausible, even under GC and with no output symbol table.
#[test]
fn identical_code_does_not_authorize_the_losing_groups_pointer() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", &format!("{ENTRY}.section .rodata\n.globl x,y\nx: .quad 5\ny: .quad 5\n"));
    let candidate = r#"
.section .text.foo,"axG",@progbits,foo,comdat
.globl foo
foo: ret
.section .data.ptr,"awG",@progbits,foo,comdat
.globl ptr
ptr: .quad x
"#;
    let left = assemble(dir, "left.o", candidate);
    let right = assemble(dir, "right.o", &candidate.replace(".quad x", ".quad y"));
    let one = [&entry[..], &left, &right];
    let two = [&entry[..], &right, &left];
    for gc_sections in [false, true] {
        for stripped in [false, true] {
            let options = Options { gc_sections, stripped, ..Options::default() };
            let first = link(dir, &["entry.o", "left.o", "right.o"], gc_sections, stripped);
            let second = link(dir, &["entry.o", "right.o", "left.o"], gc_sections, stripped);
            let report = validate(&options, &one, &first).unwrap();
            assert_eq!(report, validate(&options, &two, &second).unwrap());
            assert_eq!((report.sections, report.fields, report.bytes), (4, 2, 31));
            let x = parse(&first).unwrap();
            let y = parse(&second).unwrap();
            for s in x.sections.iter().filter(|s| s.flags & 2 != 0 && s.size != 0) {
                let other = y.sections.iter().find(|t| t.name == s.name).unwrap();
                assert_eq!(s.data == other.data, s.name != b".data");
            }
            assert!(matches!(validate(&options, &one, &second), Err(Error::Contradiction(_))));
            assert!(matches!(validate(&options, &two, &first), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn link_order_metadata_follows_the_winning_text_section() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    // 'signature' is a local assembler label on the group header.
    let candidate = r#"
.section .text.foo,"axG",@progbits,signature,comdat
.globl foo
foo: ret
.section .rodata.meta,"ao",@progbits,.text.foo
.quad 17
"#;
    let first = assemble(dir, "one.o", candidate);
    let second = assemble(dir, "two.o", &candidate.replace("17", "19"));
    let inputs = [&entry[..], &first, &second];
    for gc_sections in [false, true] {
        let options = Options { gc_sections, ..Options::default() };
        let mut output = link(dir, &["entry.o", "one.o", "two.o"], gc_sections, false);
        let report = validate(&options, &inputs, &output).unwrap();
        assert_eq!((report.sections, report.fields, report.bytes), (3, 1, 15));
        let image = parse(&output).unwrap();
        let meta = image.sections.iter().position(|s| s.name == b".rodata").unwrap();
        assert_eq!(image.sections[meta].data, 17u64.to_le_bytes());
        let table = u64::from_le_bytes(output[40..48].try_into().unwrap()) as usize;
        let sh_link = table + meta * 64 + 40;
        output[sh_link..sh_link + 4].copy_from_slice(&(meta as u32).to_le_bytes());
        assert!(matches!(validate(&options, &inputs, &output), Err(Error::Contradiction(_))));
    }
}

#[test]
fn gcc_and_clang_template_instantiations_share_one_definition() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", &ENTRY.replace("foo", "_Z9candidateILi7EEii"));
    fs::write(
        dir.join("candidate.cc"),
        "template<int N> int candidate(int x) { return x + N; }\ntemplate int candidate<7>(int);\n",
    )
    .unwrap();
    for (compiler, name) in [("g++", "gcc.o"), ("clang++", "clang.o")] {
        let mut cmd = Command::new(compiler);
        if compiler == "clang++" {
            cmd.arg("-fno-addrsig");
        }
        run(
            dir,
            cmd.args([
                "-c",
                "-O2",
                "-fno-exceptions",
                "-fno-unwind-tables",
                "-fno-asynchronous-unwind-tables",
                "-ffunction-sections",
                "-fcf-protection=none",
                "-o",
                name,
                "candidate.cc",
            ]),
        );
    }
    let gcc = fs::read(dir.join("gcc.o")).unwrap();
    let clang = fs::read(dir.join("clang.o")).unwrap();
    let opts = Options { gc_sections: true, ..Options::default() };
    for (a, b, left, right) in [("gcc.o", "clang.o", &gcc, &clang), ("clang.o", "gcc.o", &clang, &gcc)] {
        let image = link(dir, &["entry.o", a, b], true, false);
        let report = validate(&opts, &[&entry, left, right], &image).unwrap();
        assert_eq!((report.sections, report.fields), (2, 1));
    }
}
