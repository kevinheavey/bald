#![cfg(unix)]
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::macho::{Md, Sdk};
use std::io::Read as _;
use std::os::unix::fs::MetadataExt;

/// Another link of the same output has checked its file and is about to patch
/// it. This one neither patches that file, nor empties it, nor calls it up to
/// date: it writes another.
#[test]
fn an_output_another_link_is_patching_is_left_alone() {
    let Some(t) = Md::with_tools() else { return };
    let sdk = Sdk::or_stand_in();
    let main = |code: u32| {
        t.cc_for(
            "arm64-apple-macos11",
            "main.s",
            &format!(".text\n.globl _main\n.p2align 2\n_main: mov w0, #{code}\nret\n.subsections_via_symbols\n"),
        )
    };
    let out = t.path("out");
    let returns = |code: u32| {
        let image = std::fs::read(&out).unwrap();
        let text = bald_test_support_macho::image::section(&image, "__text").unwrap();
        // mov w0, #code
        image[text.file_offset as usize..][..4] == (0x5280_0000 | code << 5).to_le_bytes()
    };
    for incremental in [false, true] {
        let link = || {
            let result = bald_test_support_macho::macho::link_command()
                .args(["--no-fork", "--stats", "-arch", "arm64", "-platform_version", "macos", "11", "11"])
                .args(incremental.then_some("--incremental"))
                .args(sdk.libs())
                .arg(t.path("main.o"))
                .arg("-o")
                .arg(&out)
                .env("BALD_CACHE", t.path(if incremental { "incremental" } else { "cache" }))
                .checked_output();
            String::from_utf8_lossy(&result.stderr).into_owned()
        };
        let edit = |code| {
            std::thread::sleep(std::time::Duration::from_millis(20));
            main(code);
        };
        edit(1);
        link();
        // An edit, then none.
        for (code, alone) in [(2, "patch-link"), (2, "null-link")] {
            edit(code);
            let log = link();
            assert!(log.contains(alone), "{log}");
        }
        for code in [3, 3] {
            let held = std::fs::File::open(&out).unwrap();
            held.try_lock().unwrap();
            let before = std::fs::read(&out).unwrap();
            edit(code);
            let log = link();
            assert_ne!(std::fs::metadata(&out).unwrap().ino(), held.metadata().unwrap().ino());
            let mut after = Vec::new();
            (&held).read_to_end(&mut after).unwrap();
            assert!(after == before);
            assert!(returns(3));
            assert!(log.contains("another link is writing the output"), "{log}");
        }
        // Released, the output is patched again.
        edit(4);
        let log = link();
        assert!(log.contains("patch-link"), "{log}");
        assert!(returns(4));
    }
}
