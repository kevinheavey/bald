#![cfg(unix)]
use bald_test_support_macho::macho::{Md, assert_success, exit_code, native_sdk};

/// After the general placer moves an object, same-size edits still take the
/// plain-byte patch: to the object it placed, whose coordinates it records
/// anew, and to one it left alone, whose coordinates stay as they were.
#[test]
fn same_size_edits_after_a_placed_patch_take_the_plain_patch() {
    let Some(sdk) = native_sdk() else {
        return;
    };
    let t = Md::new();
    let main = |add: u32, nops: usize| {
        t.cc_for(
            "arm64-apple-macos11",
            "main.s",
            &format!(
                ".text\n.globl _main\n.p2align 2\n_main:\n  stp x29, x30, [sp, #-16]!\n  bl _helper\n\
                 {}  add w0, w0, #{add}\n  ldp x29, x30, [sp], #16\n  ret\n.subsections_via_symbols\n",
                "  nop\n".repeat(nops)
            ),
        )
    };
    let helper = |value: u32| {
        t.cc_for(
            "arm64-apple-macos11",
            "helper.s",
            &format!(
                ".text\n.globl _helper\n.p2align 2\n_helper:\n  mov w0, #{value}\n  ret\n.subsections_via_symbols\n"
            ),
        )
    };
    let link = || {
        let result = bald_test_support_macho::macho::link_command()
            .args(["--no-fork", "--stats", "--incremental", "-arch", "arm64", "-platform_version", "macos", "11", "11"])
            .args(sdk.libs())
            .arg(t.path("main.o"))
            .arg(t.path("helper.o"))
            .arg("-o")
            .arg(t.path("out"))
            .env("BALD_CACHE", t.path("cache"))
            .output()
            .unwrap();
        assert_success(&result, "incremental link");
        String::from_utf8_lossy(&result.stderr).into_owned()
    };
    main(1, 0);
    helper(10);
    link();
    assert_eq!(exit_code(&t.path("out")), Some(11));
    // (main's add, its nops, helper's value), what the patch must be, and the exit code.
    for (step, (add, nops, value, kind, code)) in
        [(1, 1, 10, "patch-place:", 11), (2, 1, 10, "patch-plain:", 12), (2, 1, 20, "patch-plain:", 22)]
            .into_iter()
            .enumerate()
    {
        std::thread::sleep(std::time::Duration::from_millis(20));
        main(add, nops);
        helper(value);
        let log = link();
        assert!(log.contains(kind), "step {step}: expected {kind}\n{log}");
        assert_eq!(exit_code(&t.path("out")), Some(code), "step {step}");
    }
}
