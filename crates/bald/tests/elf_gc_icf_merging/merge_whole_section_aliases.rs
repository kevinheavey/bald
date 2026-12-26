#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, run};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use std::fmt::Write;
use std::path::Path;
use std::process::Command;

#[test]
fn whole_section_aliases_respect_string_eligibility() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for terminated in [true, false] {
        let mut t = TestDir::new();
        let main = t.object("main.s", ".text\n.globl _start\n_start: mov $60,%eax; xor %edi,%edi; syscall\n");
        let merge = t.object(
            "merge.s",
            &format!(
                ".section .comment,\"MS\",@progbits,1\n.{} \"whole-merge-alias-payload\"\n",
                if terminated { "asciz" } else { "ascii" }
            ),
        );
        let image = t.path("image");
        let mut link = Command::new(bald_bfd_executable());
        link.env("BALD_CACHE", "0").args(["--no-fork", "--threads=4"]).arg(&main);
        for _ in 0..2_048 {
            link.arg(&merge);
        }
        let result = link.arg("-o").arg(&image).output().unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success(), "{error}");
        assert_eq!(run(&image).status.code(), Some(0));
        assert_eq!(
            readelf_stdout(&["-p", ".comment"], &image).matches("whole-merge-alias-payload").count(),
            if terminated { 1 } else { 2_048 }
        );
    }
}

/// LLD mode keeps `.gnu.linkonce.r.*` sections apart, while GNU's default
/// script puts them in `.rodata`. An equal section must not get the place of
/// the first one in another output section.
#[test]
fn whole_section_aliases_stay_in_their_output_sections() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let mut source = String::from(".text\n.globl _start\n_start:\n");
    for section in 0..300 {
        let first = b"abcdefg"[section % 7];
        writeln!(source, "cmpb ${first}, l{section}(%rip)\njne wrong").unwrap();
    }
    source.push_str("mov $60,%eax; xor %edi,%edi; syscall\nwrong: mov $60,%eax; mov $1,%edi; syscall\n");
    for section in 0..300 {
        let first = char::from(b"abcdefg"[section % 7]);
        writeln!(
            source,
            ".section .gnu.linkonce.r.s{section},\"aMS\",@progbits,1\nl{section}: .asciz \"{first}\", \"other\""
        )
        .unwrap();
    }
    let mut t = TestDir::new();
    let object = t.object("strings.s", &source);
    let script = t.write("script", "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } }");
    let script = format!("--script={}", script.display());
    for linker in [bald_bfd_executable(), bald_as(t.dir.path(), "ld.lld")] {
        let link = |options: &[&str], input: &Path, output: &Path| {
            let mut link = Command::new(&linker);
            link.env("BALD_CACHE", "0").arg("--no-fork").args(options).arg(input).arg("-o").arg(output);
            let result = link.output().unwrap();
            assert!(result.status.success(), "{options:?}: {}", String::from_utf8_lossy(&result.stderr));
        };
        let (image, partial) = (t.path("image"), t.path("partial.o"));
        for options in [&[][..], &["--threads=1"], &[&script], &["-shared", "-e", "_start"]] {
            link(options, &object, &image);
            assert_eq!(run(&image).status.code(), Some(0), "{} {options:?}", linker.display());
        }
        link(&["-r"], &object, &partial);
        link(&[], &partial, &image);
        assert_eq!(run(&image).status.code(), Some(0), "{} -r", linker.display());
    }
}
