#![cfg(target_os = "linux")]
//! LLD warns about an `--image-base` that is not a multiple of the maximum
//! page size, so `--fatal-warnings` fails the link.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached};

#[test]
fn an_unaligned_image_base_warns_as_in_lld() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object = t.object("a.s", ".globl _start\n_start: ret\n");
    for (args, warns) in [
        (&["--image-base=0x123"][..], true),
        (&["--image-base=0x1000", "-z", "max-page-size=0x10000"], true),
        (&["--image-base=0x200000"], false),
    ] {
        let output = uncached(bald_bfd_executable())
            .args(["-flavor", "ld.lld", "--fatal-warnings"])
            .args(args)
            .input_output(&object, t.path("out"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stderr.contains("--image-base: address isn't multiple of page size"), warns, "{args:?}: {stderr}");
        assert_eq!(output.status.success(), !warns, "{args:?}: {stderr}");
    }
}
