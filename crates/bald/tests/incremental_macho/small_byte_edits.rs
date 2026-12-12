#![cfg(unix)]
use bald_test_support_macho::macho::Md;

/// A same-size edit to a small object takes the plain-byte patch, as one
/// to a large object does: it is cheaper than the general placer, and the
/// placer's layout would leave no plain-byte coordinates for the next edit.
#[test]
fn small_same_size_edits_take_the_plain_patch_and_keep_taking_it() {
    let Some(t) = Md::with_tools_quiet() else { return };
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
        let mut command = bald_test_support_macho::macho::link_command();
        command
            .args(bald_test_support_incremental::INCREMENTAL_STATS)
            .args(bald_test_support_incremental::dylib_args("arm64", "11", "/small"))
            .arg(input);
        crate::link_edit(&t, &mut command, cold)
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
