//! GNU as and LLVM's assembler name the section, not the function, for a
//! same-object address of a local label (`.quad .Lf`; GCC also emits this
//! for a global `f`). When a patch moves `f`'s body behind a jump at its
//! public address, that reference must keep the public address too, or
//! two pointers to `f` stop comparing equal.

use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, export_rva, read_at_rva, stderr};
use std::process::Output;

fn link(t: &P, fresh: bool) -> Output {
    std::process::Command::new(bald_executable())
        .args(bald_test_support_incremental::SERIAL_STATS)
        .args(crate::support::CONSOLE)
        .args(["/export:ap,DATA", "/export:bptr,DATA"])
        .arg(format!("/out:{}", t.path(if fresh { "fresh.exe" } else { "app.exe" }).display()))
        .args([t.path("a.obj"), t.path("b.obj")])
        .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
        .output()
        .unwrap()
}

fn pointer(t: &P, image: &str, name: &str) -> u64 {
    let image = t.path(image);
    u64::from_le_bytes(read_at_rva(&image, export_rva(&image, name), 8).try_into().unwrap())
}

#[test]
fn section_relative_function_addresses_keep_the_public_entry() {
    if P::with_tools_quiet().is_none() {
        return;
    }
    for (target, nop) in
        [("x86_64-w64-windows-gnu", ".fill {n}, 1, 0x90"), ("aarch64-pc-windows-msvc", ".fill {n}, 4, 0xd503201f")]
    {
        let t = P::new();
        crate::support::assemble_for(
            &t,
            target,
            "a",
            ".text\n.globl entry\nentry:\nret\n.data\n.globl ap\n.p2align 3\nap: .quad f\n",
        );
        for n in [16, 4000] {
            let body = nop.replace("{n}", &n.to_string());
            crate::support::assemble_for(
                &t,
                target,
                "b",
                &format!(".text\n.globl f\nf:\n.Lf:\n{body}\nret\n.data\n.globl bptr\n.p2align 3\nbptr: .quad .Lf\n"),
            );
            let live = link(&t, false);
            assert!(live.status.success(), "{}", stderr(&live));
            if n != 16 {
                assert!(stderr(&live).contains("patch-link:"), "{target}: {}", stderr(&live));
            }
            let fresh = link(&t, true);
            assert!(fresh.status.success(), "{}", stderr(&fresh));
            for image in ["app.exe", "fresh.exe"] {
                assert_eq!(pointer(&t, image, "ap"), pointer(&t, image, "bptr"), "{target} {n} {image}");
            }
        }
    }
}
