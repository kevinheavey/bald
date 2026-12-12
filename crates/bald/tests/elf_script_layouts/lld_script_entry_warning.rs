#![cfg(target_os = "linux")]
//! LLD warns that it cannot find `_start` in any executable link, a
//! SECTIONS script or not.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::write_fixture;

#[test]
fn a_scripted_executable_without_start_warns() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.compile("t.s", ".data\n.quad 1\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    let script = write_fixture(t.path("t.lds"), "SECTIONS { .data 0x10000 : { *(.data) } }");
    for (extra, warns) in [(None, true), (Some("-shared"), false)] {
        let mut args = vec!["-flavor", "ld.lld", "-T", script.to_str().unwrap()];
        args.extend(extra);
        let (_, output) = t.link(&args);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{stderr}");
        assert_eq!(stderr.contains("cannot find entry symbol _start"), warns, "{extra:?}: {stderr}");
    }
}
