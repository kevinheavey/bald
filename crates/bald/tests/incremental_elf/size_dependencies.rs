use bald_test_support_incremental::{checked, fixture, fresh_equal, link, linked_output, null_link, x86_64_object};
use std::process::Command;

// Each table in this fixture has one zero-addend relocation. Encode those
// directly so the regression also runs with assemblers predating CREL.
fn compact_relocations(path: &std::path::Path) {
    let mut bytes = std::fs::read(path).unwrap();
    bald_test_support_incremental::crel::compact_single_relocations(&mut bytes, false);
    std::fs::write(path, bytes).unwrap();
}

#[test]
fn compressed_inputs_preserve_cross_object_size_dependencies() {
    for (compression, crel) in
        [("none", false), ("none", true), ("zlib", false), ("zstd", false), ("zlib", true), ("zstd", true)]
    {
        for archive in [false, true] {
            for size_reloc in [false, true] {
                let temp = fixture();
                let dir = temp.path();
                x86_64_object(
                    dir,
                    "ref",
                    &format!(
                        ".data\n.globl reference\nreference: .long {}\n\
                         .section .debug_info,\"\",@progbits\n.space 1024\n.quad foo\n",
                        if size_reloc { "foo@SIZE" } else { "7" },
                    ),
                );
                if compression != "none" {
                    checked(
                        Command::new("llvm-objcopy")
                            .current_dir(dir)
                            .args([&format!("--compress-debug-sections={compression}"), "ref.o"]),
                    );
                }
                if crel {
                    compact_relocations(&dir.join("ref.o"));
                }
                if archive {
                    checked(Command::new("llvm-ar").current_dir(dir).args(["rcs", "libref.a", "ref.o"]));
                }
                let args = [
                    "--no-fork",
                    "--threads=1",
                    "--stats",
                    "--incremental",
                    "-e",
                    "foo",
                    "-u",
                    "reference",
                    "entry.o",
                    if archive { "libref.a" } else { "ref.o" },
                ];
                for (step, size) in [32, 36, 40, 32].into_iter().enumerate() {
                    x86_64_object(
                        dir,
                        "entry",
                        &format!(
                            ".text\n.globl foo\n.type foo,@function\n\
                             foo: mov ${size},%eax; ret\n.space 64-(.-foo)\n.size foo,{size}\n",
                        ),
                    );
                    let log = link(dir, &args, false);
                    fresh_equal(dir, &args);
                    let bytes = linked_output(dir);
                    let view = bald_elf64_view::Elf64View::parse(&bytes).unwrap();
                    let data = (0..view.section_count())
                        .filter_map(|i| view.section(i))
                        .find(|s| {
                            s.section_type() == bald_elf_types::SHT_PROGBITS
                                && s.flags() & bald_elf_types::SHF_WRITE != 0
                        })
                        .unwrap();
                    let range = data.file_range(bytes.len()).unwrap();
                    assert_eq!(
                        u32::from_le_bytes(bytes[range.start..range.start + 4].try_into().unwrap()),
                        if size_reloc { size } else { 7 }
                    );
                    if step > 0 {
                        assert_eq!(log.contains("patch-link:"), !size_reloc, "{log}");
                    }
                    null_link(dir, &args);
                }
            }
        }
    }
}

#[test]
fn both_size_widths_and_signed_addends_survive_provider_extent_edits() {
    for scheme in ["none", "zlib", "zstd"] {
        let temp = fixture();
        let dir = temp.path();
        x86_64_object(
            dir,
            "ref",
            ".data\n.globl reference\nreference: .quad foo@SIZE+7\n.long foo@SIZE-3\n.section .debug_blob,\"\",@progbits\n.space 4096\n",
        );
        if scheme != "none" {
            checked(
                Command::new("llvm-objcopy")
                    .current_dir(dir)
                    .args([&format!("--compress-debug-sections={scheme}"), "ref.o"]),
            );
        }
        let args = ["--no-fork", "--threads=1", "--stats", "--incremental", "-e", "foo", "provider.o", "ref.o"];
        // SIZE32 uses signed bounds only in LLD. Preserve the negative-addend
        // extent regression through that frontend, and assert GNU's refusal.
        let lld = dir.join(format!("ld.lld{}", std::env::consts::EXE_SUFFIX));
        bald_test_support_base::fs::make_file_link(bald_test_support_base::bald_executable(), &lld).unwrap();
        let lld_link = |fresh: bool| {
            checked(
                Command::new(&lld)
                    .current_dir(dir)
                    .args(args)
                    .args(["-o", if fresh { "scratch/out" } else { "out" }])
                    .env("BALD_CACHE", bald_test_support_incremental::cache(dir, fresh)),
            )
        };
        for size in [8u64, 0, 32, 1, 8] {
            x86_64_object(
                dir,
                "provider",
                &format!(".text\n.globl foo\n.type foo,@function\nfoo: ret\n.space 63\n.size foo,{size}\n"),
            );
            let gnu = Command::new(bald_test_support_base::bald_bfd_executable())
                .current_dir(dir)
                .args(args)
                .args(["-o", "gnu-out"])
                .env("BALD_CACHE", "0")
                .output()
                .unwrap();
            assert_eq!(gnu.status.success(), size >= 3, "size={size}: {}", String::from_utf8_lossy(&gnu.stderr));
            if size < 3 {
                assert!(String::from_utf8_lossy(&gnu.stderr).contains("out of range for R_X86_64_SIZE32"));
            }
            lld_link(false);
            lld_link(true);
            bald_test_support_incremental::assert_scratch(dir);
            let bytes = linked_output(dir);
            let view = bald_elf64_view::Elf64View::parse(&bytes).unwrap();
            let section = (0..view.section_count())
                .filter_map(|i| view.section(i))
                .find(|s| {
                    s.section_type() == bald_elf_types::SHT_PROGBITS && s.flags() & bald_elf_types::SHF_WRITE != 0
                })
                .unwrap();
            let at = section.file_range(bytes.len()).unwrap().start;
            assert_eq!(u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()), size + 7);
            assert_eq!(u32::from_le_bytes(bytes[at + 8..at + 12].try_into().unwrap()), (size as u32).wrapping_sub(3));
            assert!(lld_link(false).contains("null-link:"));
        }
    }
}
