#![cfg(unix)]
use bald_test_support_macho::macho::{Md, assert_success, have_tools};

/// A same-size edit to a small object takes the plain-byte patch, as one
/// to a large object does: it is cheaper than the general placer, and the
/// placer's layout would leave no plain-byte coordinates for the next edit.
#[test]
fn small_same_size_edits_take_the_plain_patch_and_keep_taking_it() {
    if !have_tools() {
        return;
    }
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let object = |value: u32| {
        t.cc_for(
            "arm64-apple-macos11",
            "small.s",
            &format!(
                ".text\n.globl _main\n.p2align 2\n_main:\n  mov w0, #{value}\n  ret\n\
                 .data\n.globl _value\n_value: .quad _main\n.subsections_via_symbols\n"
            ),
        )
    };
    let link = |cold: bool, input: &std::path::Path| {
        let result = bald_test_support_macho::macho::link_command()
            .args([
                "--no-fork",
                "--stats",
                "--incremental",
                "-dylib",
                "-arch",
                "arm64",
                "-platform_version",
                "macos",
                "11",
                "11",
                "-install_name",
                "/small",
            ])
            .arg(input)
            .arg("-o")
            .arg(t.path(if cold { "fresh/out" } else { "out" }))
            .env("BALD_CACHE", if cold { "0".into() } else { t.path("cache").into_os_string() })
            .output()
            .unwrap();
        assert_success(&result, "incremental link");
        String::from_utf8_lossy(&result.stderr).into_owned()
    };
    link(false, &object(1));
    for value in [2, 3, 4] {
        std::thread::sleep(std::time::Duration::from_millis(20));
        let input = object(value);
        let log = link(false, &input);
        assert!(log.contains("patch-plain:"), "edit {value}: {log}");
        let patched = bald_test_support_incremental::read_output(t.path("out")).unwrap();
        link(true, &input);
        assert!(
            patched == bald_test_support_incremental::read_output(t.path("fresh/out")).unwrap(),
            "edit {value}: plain output differs from cold"
        );
    }
}
