#![cfg(target_os = "linux")]

use bald_elf64_view::Elf64View;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

fn put(bytes: &mut [u8], at: usize, value: u64, width: usize) {
    bytes[at..at + width].copy_from_slice(&value.to_le_bytes()[..width]);
}

#[test]
fn unsupported_or_inconsistent_tables_fail_instead_of_losing_relocations() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let original = t.obj(
        "tables.s",
        ".text\n.globl _start\n_start: mov $60,%eax\n xor %edi,%edi\n syscall\n\
         .section .data.a,\"aw\",@progbits\n .quad _start\n .quad 0\n\
         .section .data.b,\"aw\",@progbits\n .quad _start\n\
         .section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let original = std::fs::read(original).unwrap();
    let view = Elf64View::parse(&original).unwrap();
    let index = |name: &[u8]| view.sections().position(|s| view.section_name(s) == Some(name)).unwrap();
    let ra = index(b".rela.data.a");
    let rb = index(b".rela.data.b");
    let data = index(b".data.a");
    let shdr = |index| view.section_table_offset() + index * 64;
    let rela_offset = view.section(ra).unwrap().file_range(original.len()).unwrap().start;
    let rb_offset = view.section(rb).unwrap().file_range(original.len()).unwrap().start;
    for (case, expected) in [
        ("rel", "ELF64 REL relocations are not supported"),
        ("duplicate", "multiple relocation sections"),
        ("foreign-link", "does not link to the object's symbol table"),
        ("stride", "invalid RELA entry size"),
    ] {
        let mut bytes = original.clone();
        match case {
            "rel" => {
                put(&mut bytes, shdr(ra) + 4, 9, 4); // SHT_REL, one 16-byte record.
                put(&mut bytes, shdr(ra) + 32, 16, 8);
                put(&mut bytes, shdr(ra) + 56, 16, 8);
                // This is a genuine REL record with an in-place addend.
                put(&mut bytes, rela_offset, 0, 8);
            }
            "duplicate" => {
                put(&mut bytes, shdr(rb) + 44, data as u64, 4);
                put(&mut bytes, rb_offset, 8, 8);
            }
            "foreign-link" => put(&mut bytes, shdr(ra) + 40, data as u64, 4),
            "stride" => put(&mut bytes, shdr(ra) + 56, 16, 8),
            _ => unreachable!(),
        }
        let input = write_fixture(t.path(&format!("{case}.o")), bytes);
        for partial in [false, true] {
            for archive in [false, true] {
                let path = if archive {
                    let path = t.path("tables.a");
                    let _ = std::fs::remove_file(&path);
                    assert!(Command::new("ar").arg("rcs").arg(&path).arg(&input).status().unwrap().success());
                    path
                } else {
                    input.clone()
                };
                let mut command = Command::new(bald_bfd_executable());
                command.env("BALD_CACHE", "0").arg("--no-fork");
                if partial {
                    command.arg("-r");
                }
                if archive {
                    command.arg("--whole-archive");
                }
                let output = command.arg(&path).arg("-o").arg(t.path("image")).output().unwrap();
                let stderr = String::from_utf8_lossy(&output.stderr);
                assert!(!output.status.success(), "accepted {case}/{partial}/{archive}");
                assert!(stderr.contains(expected), "{case}/{partial}/{archive}: {stderr}");
                assert!(!stderr.contains("panicked"), "{stderr}");
            }
        }
    }
}

/// GNU ld 2.42 reads an object whose relocations link to a second symbol
/// table, as long as they all link to that one. Bald reads it if both tables
/// hold the same symbols.
#[test]
fn relocations_may_link_to_a_copy_of_the_symbol_table() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.obj(
        "copy.s",
        ".globl _start\n_start: mov value(%rip),%rax\n mov (%rax),%edi\n mov $60,%eax\n syscall\n\
         .data\nvalue: .quad number\nnumber: .long 42\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let original = std::fs::read(object).unwrap();
    let view = Elf64View::parse(&original).unwrap();
    let headers = view.section_table_offset();
    let count = view.sections().count();
    let symtab = view.sections().position(|section| section.section_type() == 2).unwrap();
    let relocations: Vec<usize> = view
        .sections()
        .enumerate()
        .filter(|(_, section)| section.section_type() == 4)
        .map(|(index, _)| index)
        .collect();
    assert_eq!(relocations.len(), 2);
    for (same, partial) in [(true, false), (true, true), (false, false)] {
        let mut bytes = original.clone();
        for &index in &relocations {
            put(&mut bytes, headers + index * 64 + 40, count as u64, 4);
        }
        let table = bytes[headers..headers + count * 64].to_vec();
        let mut copy = original[headers + symtab * 64..headers + (symtab + 1) * 64].to_vec();
        if !same {
            // One symbol fewer: an index may name something else.
            let size = u64::from_le_bytes(copy[32..40].try_into().unwrap());
            put(&mut copy, 32, size - 24, 8);
        }
        bytes.resize(bytes.len().next_multiple_of(8), 0);
        let moved = bytes.len();
        bytes.extend_from_slice(&table);
        bytes.extend_from_slice(&copy);
        put(&mut bytes, 40, moved as u64, 8); // e_shoff
        put(&mut bytes, 60, count as u64 + 1, 2); // e_shnum
        let input = write_fixture(t.path("two-tables.o"), bytes);
        let link = |input: &std::path::Path, output: &str, partial: bool| {
            let mut command = Command::new(bald_bfd_executable());
            command.env("BALD_CACHE", "0").arg("--no-fork");
            if partial {
                command.arg("-r");
            }
            command.arg(input).arg("-o").arg(t.path(output)).output().unwrap()
        };
        let output = link(&input, "image", partial);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !same {
            assert!(
                !output.status.success() && stderr.contains("does not link to the object's symbol table"),
                "{stderr}"
            );
            continue;
        }
        assert!(output.status.success(), "partial {partial}: {stderr}");
        if partial {
            let output = link(&t.path("image"), "final", false);
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        }
        let program = t.path(if partial { "final" } else { "image" });
        assert_eq!(Command::new(program).status().unwrap().code(), Some(42));
    }
}
