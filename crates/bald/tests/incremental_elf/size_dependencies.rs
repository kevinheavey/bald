use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::elf_tools::read_at_va;
use bald_test_support_drivers::command_in;
use bald_test_support_incremental::{checked, fixture, fresh_equal, link, linked_output, null_link, x86_64_object};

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
                        command_in("llvm-objcopy", dir)
                            .args([&format!("--compress-debug-sections={compression}"), "ref.o"]),
                    );
                }
                if crel {
                    compact_relocations(&dir.join("ref.o"));
                }
                if archive {
                    checked(command_in("llvm-ar", dir).args(["rcs", "libref.a", "ref.o"]));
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
            checked(command_in("llvm-objcopy", dir).args([&format!("--compress-debug-sections={scheme}"), "ref.o"]));
        }
        let args = ["--no-fork", "--threads=1", "--stats", "--incremental", "-e", "foo", "provider.o", "ref.o"];
        // SIZE32 uses signed bounds only in LLD. Preserve the negative-addend
        // extent regression through that frontend, and assert GNU's refusal.
        let lld = dir.join(format!("ld.lld{}", std::env::consts::EXE_SUFFIX));
        bald_test_support_base::fs::make_file_link(bald_test_support_base::bald_executable(), &lld).unwrap();
        let lld_link = |fresh: bool| {
            checked(
                command_in(&lld, dir)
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
            let gnu = command_in(bald_test_support_base::bald_bfd_executable(), dir)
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

/// Both links re-place `callee` alone. The size that `_start` exits with is in a file that did not change, so the
/// patch must ask for `_start` too. The first reader of a size has to be told to the cache by a full link.
#[test]
fn a_patch_that_replaces_a_function_repairs_the_readers_of_its_size() {
    for driver in ["ld.bfd", "ld.lld"] {
        let temp = fixture();
        let dir = temp.path();
        let linker = dir.join(format!("{driver}{}", std::env::consts::EXE_SUFFIX));
        bald_test_support_base::fs::make_file_link(bald_test_support_base::bald_executable(), &linker).unwrap();
        // Each ends in a return: Bald leaves a function in place if the code before it may run on into it.
        let function = |name: &str, body: &str| {
            let head =
                format!(".section .text.{name},\"ax\",@progbits\n.globl {name}\n.type {name},@function\n{name}:");
            let source = format!("{head}\n.cfi_startproc\n{body}\nret\n.cfi_endproc\n.size {name},.-{name}\n");
            x86_64_object(dir, name, &format!("{source}.section .note.GNU-stack,\"\",@progbits\n"));
        };
        let start = |status: &str| {
            function("_start", &format!("call callee\nmov ${status},%edi\nmov $60,%eax\nsyscall\n.quad callee"));
        };
        let run = |size: usize| {
            function("callee", &".byte 0x90\n".repeat(size - 1));
            let args = ["-static", "--incremental", "--eh-frame-hdr", "--no-fork", "--threads=1", "--stats"];
            let files = ["-o", "app", "_start.o", "callee.o", "other.o"];
            let cache = bald_test_support_incremental::cache(dir, false);
            let log = checked(command_in(&linker, dir).args(args).args(files).env("BALD_CACHE", cache));
            // The operand of the `mov` after the call that `_start` begins with, read from a copy: the next
            // patch needs an output that no process has open.
            let image = bald_test_support_incremental::read_output(dir.join("app")).unwrap();
            let copy = dir.join("copy");
            std::fs::write(&copy, &image).unwrap();
            let entry = u64::from_le_bytes(image[24..32].try_into().unwrap());
            let code = read_at_va(&copy, entry, 10);
            assert_eq!((code[0], code[5]), (0xe8, 0xbf), "{driver}: {code:x?}");
            let status = i32::from_le_bytes(code[6..].try_into().unwrap());
            if elf_x86_64_host() {
                let run = std::process::Command::new(dir.join("app")).status().unwrap();
                assert_eq!(run.code(), Some(status), "{driver}");
            }
            (log.contains("replace-link:"), status)
        };
        function("other", ".quad _start");
        start("7");
        assert_eq!(run(6), (false, 7), "{driver}");
        // Nothing reads a size, and the patch need not look for a reader.
        assert_eq!(run(35), (true, 7), "{driver}");
        start("callee@SIZE");
        assert_eq!(run(35), (false, 35), "{driver}");
        for size in [9, 150, 6, 196] {
            assert_eq!(run(size), (true, size as i32), "{driver}");
        }
    }
}
