#![cfg(target_os = "linux")]
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;

#[test]
fn memory_seal_without_input_properties_covers_elf_classes_and_endianness() {
    let t = TestDir::new();
    t.write("data.s", ".data\n.long 7\n");
    for (triple, big) in [
        ("x86_64-linux-gnu", false),
        ("i686-linux-gnu", false),
        ("aarch64-linux-gnu", false),
        ("riscv32-linux-gnu", false),
        ("riscv64-linux-gnu", false),
        ("aarch64_be-linux-gnu", true),
    ] {
        let object = t.path("data.o");
        Command::new("llvm-mc")
            .args(["-filetype=obj", "-triple", triple])
            .input_output(t.path("data.s"), &object)
            .checked_output();
        for seal in [true, false] {
            let image = t.path("image.so");
            let mut link = bald_ld();
            link.args(["--no-fork", "-shared", "-z", "memory-seal"]);
            if triple.starts_with("i686") {
                // GNU mode links for the host's x86-64 emulation unless told otherwise.
                link.args(["-m", "elf_i386"]);
            }
            if !seal {
                link.args(["-z", "nomemory-seal"]);
            }
            let out = link.arg(&object).arg("-o").arg(&image).env("BALD_CACHE", "0").output().unwrap();
            assert!(out.status.success(), "{triple}: {}", String::from_utf8_lossy(&out.stderr));
            if !seal {
                let out = Command::new("llvm-readelf").arg("-SW").arg(&image).output().unwrap();
                assert!(!String::from_utf8_lossy(&out.stdout).contains(".note.gnu.property"), "{triple}");
                continue;
            }
            let dump = t.path("note.bin");
            let _ = std::fs::remove_file(&dump);
            let out = Command::new("llvm-objcopy")
                .arg(format!("--dump-section=.note.gnu.property={}", dump.display()))
                .arg(&image)
                .arg(t.path("copy.so"))
                .output()
                .unwrap();
            assert!(out.status.success(), "{triple}: {}", String::from_utf8_lossy(&out.stderr));
            let note = std::fs::read(dump).unwrap();
            let word = |at: usize| {
                let bytes = note[at..at + 4].try_into().unwrap();
                if big { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) }
            };
            assert_eq!(&note[12..16], b"GNU\0", "{triple}");
            assert_eq!((word(4), word(16), word(20)), (8, 3, 0), "{triple}: {note:x?}");
        }
    }
}

#[test]
fn lld_warns_and_ignores_memory_sealing_like_the_pinned_reference() {
    let t = TestDir::new();
    t.write("data.s", ".data\n.long 7\n");
    Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple=x86_64-linux-gnu"])
        .input_output(t.path("data.s"), t.path("data.o"))
        .checked_output();
    for reference in [true, false] {
        let mut linker = if reference {
            bald_test_support_lld::reference_lld(bald_test_support_lld::Flavor::LdLld)
        } else {
            let mut command = bald_ld();
            command.args(["-flavor", "gnu"]);
            command
        };
        let out = linker
            .args(["-shared", "-z", "memory-seal"])
            .arg(t.path("data.o"))
            .arg("-o")
            .arg(t.path("ignored.so"))
            .env("BALD_CACHE", "0")
            .checked_output();
        let warnings = String::from_utf8_lossy(&out.stderr);
        // bald run as ld.lld words it as ld.lld does.
        assert!(warnings.contains("unknown -z value: memory-seal"), "{reference}: {warnings}");
        let out = Command::new("llvm-readelf").arg("-SW").arg(t.path("ignored.so")).output().unwrap();
        assert!(!String::from_utf8_lossy(&out.stdout).contains(".note.gnu.property"));
    }
}
