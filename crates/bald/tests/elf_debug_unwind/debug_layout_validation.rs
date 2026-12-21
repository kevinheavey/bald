#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_types::SHF_COMPRESSED;
use bald_elf64_view::Elf64View;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::uncached;
use std::path::PathBuf;

fn bad_object(t: &mut TestDir, name: &str, section: &str) -> PathBuf {
    // A plausible compression header followed by an invalid zlib stream.
    // Extend the input sparsely to exercise layout-time decoding.
    let path = t.object(name, &format!(
        ".section {section},\"\",@progbits\n.balign 8\n.long 1,0\n.quad 8388608,1\n.byte 0x78,0x9c,7\n.zero 1048576\n.section .note.GNU-stack,\"\",@progbits\n"
    ));
    let mut data = std::fs::read(&path).unwrap();
    let view = Elf64View::parse(&data).unwrap();
    let index = view.sections().position(|sh| view.section_name_eq(sh, section.as_bytes())).unwrap();
    let flags = view.section_table_offset() + 64 * index + 8;
    Le::put_at(&mut data, flags, SHF_COMPRESSED);
    std::fs::write(&path, data).unwrap();
    std::fs::OpenOptions::new().write(true).open(&path).unwrap().set_len(128 << 20).unwrap();
    path
}

#[test]
fn layout_validates_discarded_streams_and_reports_all_bad_inputs() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let entry = t.object("entry.s", ".text\n.global entry\nentry: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let info = bad_object(&mut t, "info.s", ".debug_info");
    let line = bad_object(&mut t, "line.s", ".debug_line");
    let discard = t.write("discard.ld", "SECTIONS { . = 0x401000; .text : { *(.text) } /DISCARD/ : { *(.debug*) } }\n");
    for driver in [bald_bfd_executable(), bald_as(t.dir.path(), "ld.lld")] {
        for option in ["--emit-relocs", "--compress-debug-sections=zlib", "--compress-debug-sections=zstd"] {
            for inputs in [vec![&info], vec![&line, &info]] {
                let out = t.path("discarded");
                let run = uncached(&driver)
                    .args(["--no-fork", option, "--threads=4", "-e", "entry", "-T"])
                    .arg(&discard)
                    .arg(&entry)
                    .args(&inputs)
                    .arg("-o")
                    .arg(&out)
                    .output()
                    .unwrap();
                let log = String::from_utf8_lossy(&run.stderr);
                assert!(!run.status.success() && !out.exists(), "{log}");
                assert_eq!(log.matches("cannot decompress section").count(), inputs.len(), "{log}");
                let second = log.find("cannot decompress section .debug_info").unwrap();
                if inputs.len() == 2 {
                    let first = log.find("cannot decompress section .debug_line").unwrap();
                    assert!(first < second, "{log}");
                }
            }
        }
    }
}
