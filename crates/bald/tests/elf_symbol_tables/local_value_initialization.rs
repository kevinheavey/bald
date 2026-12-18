#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_elf64_view::Elf64View;
use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, output_ok};
use bald_test_support_base::{bald_as, bald_bfd_executable};
use std::fmt::Write as _;
use std::process::Command;

#[test]
fn large_local_tables_keep_values_when_local_records_are_discarded() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for count in [64, 65536] {
        check_values(count);
    }
}

fn check_values(count: usize) {
    let mut t = TestDir::new();
    let last = count - 1;
    let mut source = format!(
        ".file \"locals.c\"\n.text\n.globl _start\n\
         _start: lea local{last}(%rip),%rax\nmovzbl (%rax),%edi\nmov $60,%eax\nsyscall\n\
         .local absolute_zero,absolute_answer\n.set absolute_zero,0\n.set absolute_answer,42\n\
         .weak missing\n.data\n.globl data_start\ndata_start:\n",
    );
    for index in 0..count {
        writeln!(source, "local{index}: .byte 42").unwrap();
    }
    for index in 0..256 {
        writeln!(source, ".section .data.padding{index},\"aw\",@progbits\n.Lpad{index}: .byte 0\n.section .debug_padding,\"\",@progbits\n.quad .Lpad{index}").unwrap();
    }
    source.push_str(".section .debug_values,\"\",@progbits\n");
    for index in 0..count {
        writeln!(source, ".quad local{index}").unwrap();
    }
    source.push_str(".quad absolute_zero,absolute_answer,missing\n.section .note.GNU-stack,\"\",@progbits\n");
    let object = t.object("locals.s", &source);
    let lld = bald_as(t.dir.path(), "ld.lld");
    for driver in [bald_bfd_executable(), lld] {
        for discard in [false, true] {
            let mut previous = None;
            for threads in ["--threads=1", "--threads=4"] {
                let image = t.path("image");
                if image.exists() {
                    std::fs::remove_file(&image).unwrap();
                }
                let mut command = Command::new(&driver);
                command.env("BALD_CACHE", "0").args(["--no-fork", "--build-id=none", threads]);
                if discard {
                    command.arg("--discard-all");
                }
                output_ok(command.arg(&object).arg("-o").arg(&image), "local values");
                assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
                let bytes = std::fs::read(&image).unwrap();
                let view = Elf64View::parse(&bytes).unwrap();
                let section =
                    |name: &[u8]| view.sections().find(|section| view.section_name(*section) == Some(name)).unwrap();
                let symbols = section(b".symtab");
                let names = view.section(symbols.link() as usize).unwrap();
                let names = &bytes[names.file_range(bytes.len()).unwrap()];
                let symbols = &bytes[symbols.file_range(bytes.len()).unwrap()];
                let symbol_name = |row: &[u8]| {
                    let offset = u32::from_le_bytes(row[..4].try_into().unwrap()) as usize;
                    let name = &names[offset..];
                    &name[..name.iter().position(|&byte| byte == 0).unwrap()]
                };
                let start = symbols
                    .as_chunks::<24>()
                    .0
                    .iter()
                    .find(|row| symbol_name(row.as_slice()) == b"data_start")
                    .unwrap();
                let base = u64::from_le_bytes(start[8..16].try_into().unwrap());
                let padding = &bytes[section(b".debug_padding").file_range(bytes.len()).unwrap()];
                assert_eq!(padding.len(), 256 * 8);
                for (index, row) in padding.as_chunks::<8>().0.iter().enumerate() {
                    assert_eq!(u64::from_le_bytes(*row), base + count as u64 + index as u64);
                }
                let refs = &bytes[section(b".debug_values").file_range(bytes.len()).unwrap()];
                assert_eq!(refs.len(), (count + 3) * 8);
                for (index, row) in refs.as_chunks::<8>().0.iter().enumerate() {
                    let expected = if index < count {
                        base + index as u64
                    } else if index == count + 1 {
                        42
                    } else {
                        0
                    };
                    assert_eq!(u64::from_le_bytes(*row), expected);
                }
                assert!(symbols[..24].iter().all(|&byte| byte == 0));
                let mut locals = 0;
                for row in symbols.as_chunks::<24>().0 {
                    if row[4] & 15 == 4 {
                        assert_eq!(u64::from_le_bytes(row[8..16].try_into().unwrap()), 0);
                        continue;
                    }
                    let name = symbol_name(row);
                    if let Some(index) = name.strip_prefix(b"local") {
                        let index: u64 = std::str::from_utf8(index).unwrap().parse().unwrap();
                        assert_eq!(u64::from_le_bytes(row[8..16].try_into().unwrap()), base + index);
                        locals += 1;
                    }
                }
                assert_eq!(locals, if discard { 0 } else { count });
                if let Some(previous) = previous {
                    assert_eq!(bytes, previous);
                }
                previous = Some(bytes);
            }
        }
    }
}

#[test]
fn lld_local_values_and_section_indices_follow_section_changes() {
    use crate::support::Dir;
    let dir = Dir::new("bald-local-section-switch");
    dir.assemble(
        "switch",
        r#"
        .text
        .globl _start, data_base
        _start:
        first: .byte 0
        second: .byte 0
        .data
        data_base:
        third: .long 0
        fourth: .long 0
        .text
        fifth: .byte 0
        .data
        sixth: .byte 0
    "#,
    );
    let result = dir.bald(&["-flavor", "ld.lld", "--no-incremental", "switch.o", "-o", "image"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let table = dir.readelf(&["-sW", "image"]);
    let lookup = |name: &str| {
        let fields: Vec<_> = table
            .lines()
            .find(|line| line.split_whitespace().last() == Some(name))
            .unwrap()
            .split_whitespace()
            .collect();
        (u64::from_str_radix(fields[1], 16).unwrap(), fields[6])
    };
    let (text, code) = lookup("_start");
    let (data, writable) = lookup("data_base");
    assert_ne!(code, writable);
    assert_eq!(lookup("first"), (text, code));
    assert_eq!(lookup("second"), (text + 1, code));
    assert_eq!(lookup("third"), (data, writable));
    assert_eq!(lookup("fourth"), (data + 4, writable));
    assert_eq!(lookup("fifth"), (text + 2, code));
    assert_eq!(lookup("sixth"), (data + 8, writable));
}
