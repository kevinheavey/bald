// Mach-O patch links are recorded on Unix only (bald_macho_driver: record_patch).
#![cfg(unix)]
use bald_test_support_incremental::{cache, checked};
use std::path::Path;
use std::process::Command;
fn link(dir: &Path, arm: bool, fresh: bool) -> String {
    checked(
        Command::new(env!("CARGO_BIN_EXE_bald"))
            .current_dir(dir)
            .args([
                "--no-fork",
                "--threads=1",
                "--incremental",
                "--stats",
                "-arch",
                if arm { "arm64" } else { "x86_64" },
                "-dylib",
                "-platform_version",
                "macos",
                "11",
                "11",
                "-install_name",
                "/test/dic.dylib",
                "-e",
                "_entry",
                "fixed.o",
                "input.o",
                "-o",
                if fresh { "scratch/out" } else { "out" },
            ])
            .env("BALD_CACHE", cache(dir, fresh)),
    )
}
fn run(arm: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    std::fs::create_dir(dir.join("scratch")).unwrap();
    std::fs::write(
        dir.join("fixed.s"),
        ".text\n.globl _fixed\n_fixed: ret\n.data_region jt8\n.byte 0x22\n.end_data_region\n.subsections_via_symbols\n",
    )
    .unwrap();
    checked(Command::new("clang").current_dir(dir).args([
        "-target",
        if arm { "arm64-apple-macos11" } else { "x86_64-apple-macos11" },
        "-c",
        "fixed.s",
        "-o",
        "fixed.o",
    ]));
    for (step, (region, count)) in
        [("", 0), ("jt32", 1), ("jt16", 2), ("jt32", 3), ("jt32", 17), ("", 0), ("jt32", 1)].into_iter().enumerate()
    {
        let data = if count == 0 {
            String::new()
        } else {
            format!(".data_region {region}\n{}.end_data_region\n", ".long 0x11111111\n".repeat(count))
        };
        std::fs::write(
            dir.join("input.s"),
            format!(".text\n.globl _entry\n_entry: ret\n{data}.subsections_via_symbols\n"),
        )
        .unwrap();
        checked(Command::new("clang").current_dir(dir).args([
            "-target",
            if arm { "arm64-apple-macos11" } else { "x86_64-apple-macos11" },
            "-c",
            "input.s",
            "-o",
            "input.o",
        ]));
        let log = link(dir, arm, false);
        if step > 0 {
            assert!(log.contains("patch-link"), "arm={arm} step={step}: {log}");
        }
        link(dir, arm, true);
        let warm = bald_test_support_incremental::read_output(dir.join("out")).unwrap();
        let fresh = bald_test_support_incremental::read_output(dir.join("scratch/out")).unwrap();
        let entries = |bytes: &[u8]| {
            data_in_code(bytes)
                .as_chunks::<8>()
                .0
                .iter()
                .map(|entry| {
                    let offset = u32::from_le_bytes(entry[..4].try_into().unwrap()) as usize;
                    let len = u16::from_le_bytes(entry[4..6].try_into().unwrap()) as usize;
                    let kind = u16::from_le_bytes(entry[6..].try_into().unwrap());
                    let prefix = if arm { 4 } else { 1 };
                    (len, kind, bytes[offset - prefix..offset + len].to_vec())
                })
                .collect::<Vec<_>>()
        };
        // Re-placement keeps historical slack and public thunks. Compare
        // each current data span, its kind/length and preceding return bytes
        // against the fresh image, independent of the retained file positions.
        let a = entries(&warm);
        let b = entries(&fresh);
        assert!(a == b, "arm={arm} step={step}: data-in-code differs");
        assert_eq!(a.len(), 1 + usize::from(count > 0));
    }
}
fn data_in_code(bytes: &[u8]) -> Vec<u8> {
    let word = |at| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
    let mut at = 32;
    for _ in 0..word(16) {
        if word(at) == 0x29 {
            return bytes[word(at + 8)..][..word(at + 12)].to_vec();
        }
        at += word(at + 4);
    }
    panic!("missing LC_DATA_IN_CODE");
}

#[test]
fn x86_data_in_code_transitions() {
    run(false);
}
#[test]
fn arm_data_in_code_transitions() {
    run(true);
}

/// Data placed in `__TEXT,__text` is read through its address, not called.
/// When an edit moves such data, an unchanged object that loads it through a
/// page-relative or RIP-relative reference still reads the data's current
/// contents, exactly as in a fresh link.
#[test]
fn unchanged_readers_of_moved_text_data_read_the_data() {
    bald_test_support_host_tools::skip_unless!(bald_test_support_macho::macho::have_tools());
    let table = [10u32, 20, 30, 40].iter().flat_map(|word| word.to_le_bytes()).collect::<Vec<_>>();
    for arm in [true, false] {
        let t = bald_test_support_macho::macho::Md::new();
        let target = if arm { "arm64-apple-macos11" } else { "x86_64-apple-macos11" };
        let object = |name: &str, source: &str| {
            t.cc_for(target, &format!("{name}.s"), &format!("{source}\n.subsections_via_symbols\n"));
        };
        object(
            "reader",
            if arm {
                ".text\n.globl _reader\n_reader:\nadrp x8, _tbl@PAGE\nadd x8, x8, _tbl@PAGEOFF\nldr w0, [x8]\nret"
            } else {
                ".text\n.globl _reader\n_reader:\nleaq _tbl(%rip), %rax\nmovl (%rax), %eax\nretq"
            },
        );
        object("pad", if arm { ".text\n.globl _pad\n_pad: ret" } else { ".text\n.globl _pad\n_pad: retq" });
        let link = |fresh: bool| {
            let output = t.path(if fresh { "fresh.dylib" } else { "out.dylib" });
            let result = Command::new(env!("CARGO_BIN_EXE_bald"))
                .args([
                    "--no-fork",
                    "--threads=1",
                    "--incremental",
                    "--stats",
                    "-arch",
                    if arm { "arm64" } else { "x86_64" },
                    "-dylib",
                    "-platform_version",
                    "macos",
                    "11",
                    "11",
                    "-install_name",
                    "/test/text-data.dylib",
                ])
                .args(["reader.o", "table.o", "pad.o"].map(|name| t.path(name)))
                .arg("-o")
                .arg(&output)
                .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
                .output()
                .unwrap();
            bald_test_support_macho::macho::assert_success(&result, "text data link");
            (output, String::from_utf8_lossy(&result.stderr).into_owned())
        };
        for (step, tail) in ["", ".space 400"].into_iter().enumerate() {
            object("table", &format!(".text\n.globl _tbl\n.p2align 4\n_tbl:\n.long 10, 20, 30, 40\n{tail}"));
            let (cached, log) = link(false);
            if step > 0 {
                assert!(log.contains("patch-link:"), "arm={arm}: {log}");
            }
            let (fresh, _) = link(true);
            for image in [&fresh, &cached] {
                let bytes = std::fs::read(image).unwrap();
                let address =
                    referenced_address(&bytes, bald_test_support_macho::macho::sym_addr(image, "_reader"), arm);
                assert_eq!(
                    bald_test_support_macho::image::read_at_vmaddr(&bytes, address, 16).unwrap(),
                    table,
                    "arm={arm} step={step} {}: _reader loads from {address:#x}, _tbl is at {:#x}\n{log}",
                    image.display(),
                    bald_test_support_macho::macho::sym_addr(image, "_tbl"),
                );
            }
        }
    }
}
/// The address the `adrp`/`add` pair or `leaq` at `reader` computes.
fn referenced_address(bytes: &[u8], reader: u64, arm: bool) -> u64 {
    let code = bald_test_support_macho::image::read_at_vmaddr(bytes, reader, 8).unwrap();
    if arm {
        let adrp = u32::from_le_bytes(code[..4].try_into().unwrap());
        let add = u32::from_le_bytes(code[4..].try_into().unwrap());
        let pages = i64::from((((((adrp >> 5) & 0x7ffff) << 2) | ((adrp >> 29) & 3)) << 11) as i32 >> 11);
        let page = (reader & !0xfff).wrapping_add_signed(pages << 12);
        page + u64::from((add >> 10) & 0xfff)
    } else {
        assert_eq!(code[..3], [0x48, 0x8d, 0x05], "leaq _tbl(%rip), %rax");
        (reader + 7).wrapping_add_signed(i64::from(i32::from_le_bytes(code[3..7].try_into().unwrap())))
    }
}
