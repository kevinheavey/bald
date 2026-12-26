//! The first object of an image to have DWARF sections, which a patch does
//! not write: the image must have them as a full link's would.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, readobj, stderr};

const TRIPLE: &str = "x86_64-w64-windows-gnu";

#[test]
fn an_object_gaining_the_first_dwarf_puts_it_in_the_image() {
    let Some(t) = P::with_tools() else { return };
    let entry = t.assemble("entry.s", TRIPLE, ".text\n.globl entry\nentry: call edited\nret\n");
    let plain = ".text\n.globl edited\nedited: ret\n";
    let debug = format!("{plain}nop\n.section .debug_info,\"dr\"\n.long 0x1111\n");
    for (flavor, kept, flags) in [
        ("ld.bfd", true, &["-m", "i386pep", "-e", "entry", "-o", "t.exe"][..]),
        ("ld.lld", true, &["-m", "i386pep", "-e", "entry", "-o", "t.exe"]),
        ("ld.bfd", false, &["-m", "i386pep", "-e", "entry", "-S", "-o", "t.exe"]),
        ("lld-link", true, &["/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:dwarf", "/out:t.exe"]),
    ] {
        let cache = t.path(&format!("cache-{flavor}-{kept}"));
        for (source, expected) in [(plain, false), (&debug, kept)] {
            let edited = t.assemble("edited.s", TRIPLE, source);
            let output = command_in(bald_executable(), t.path(""))
                .args(["-flavor", flavor, "--no-fork", "--stats", "--incremental"])
                .args(flags)
                .args([&entry, &edited])
                .env("BALD_CACHE", &cache)
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", stderr(&output));
            assert_eq!(
                readobj(&["--sections"], &t.path("t.exe")).contains(".debug_info"),
                expected,
                "{flavor}: {}",
                stderr(&output)
            );
            // Without it in the image, the object is still patched.
            assert!(kept || source == plain || stderr(&output).contains("patch-link"), "{}", stderr(&output));
        }
    }
}

/// `.zdebug_info` as gas compresses it: a unit whose last bytes are `mark`.
fn compressed_unit(mark: [u8; 4]) -> String {
    let mut unit = vec![12, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8, 0];
    unit.extend(mark);
    let (low, high) =
        unit.iter().fold((1, 0), |(low, high), &byte| (low + u32::from(byte), high + low + u32::from(byte)));
    let stored = unit.len() as u8;
    let mut bytes = b"ZLIB\0\0\0\0\0\0\0".to_vec();
    bytes.extend([stored, 0x78, 1, 1, stored, 0, !stored, 0xff]);
    bytes.extend(&unit);
    bytes.extend((high << 16 | low).to_be_bytes());
    let bytes: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!(".section .zdebug_info,\"drD\"\n.byte {}\n", bytes.join(","))
}

/// `--gc-sections` used to drop the compressed sections of an object a patch
/// laid out, and with them all that described it.
#[test]
fn an_edit_keeps_compressed_dwarf_in_the_image() {
    let Some(t) = P::with_tools() else { return };
    let entry = t.assemble("entry.s", TRIPLE, ".text\n.globl entry\nentry: call edited\nret\n");
    for (code, mark) in [("ret", *b"\0one"), ("nop\nret", *b"\0two"), ("nop\nnop\nret", *b"\0six")] {
        let source = format!(
            ".text\n.globl edited\nedited: {code}\n.section .debug_abbrev,\"dr\"\n.byte 0\n{}",
            compressed_unit(mark)
        );
        let edited = t.assemble("edited.s", TRIPLE, &source);
        let output = command_in(bald_executable(), t.path(""))
            .args(["-flavor", "ld.bfd", "--no-fork", "--stats", "--incremental", "--gc-sections"])
            .args(["-m", "i386pep", "-e", "entry", "-o", "t.exe"])
            .args([&entry, &edited])
            .env("BALD_CACHE", t.path("cache"))
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", stderr(&output));
        let image = std::fs::read(t.path("t.exe")).unwrap();
        assert!(image.windows(4).any(|bytes| bytes == mark), "{}", stderr(&output));
    }
}
