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
        .args(["/export:ap,DATA", "/export:bptr,DATA", "/safeseh:no"])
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

/// An unwind table describes a function's body, so it must not keep the
/// public address: GCC's `.pdata.startup` began at the jump and ended past
/// the body, and i386's `.eh_frame` described only the jump, so nothing
/// unwound through a moved function.
#[test]
fn unwind_tables_follow_a_moved_body() {
    if P::with_tools_quiet().is_none() {
        return;
    }
    let tables = [
        (
            "x86_64-w64-windows-gnu",
            ".section .xdata.startup,\"dr\"\n.Lx: .long 1\n.section .pdata.startup,\"dr\"\n.rva .Lf, .Lend, .Lx\n",
        ),
        (
            "i686-w64-windows-gnu",
            ".section .eh_frame,\"dr\"\n.long 0x11223344\n.long .Lf - .\n.long .Lf\n.long .Lend - .Lf\n",
        ),
    ];
    for (target, table) in tables {
        let t = P::new();
        crate::support::assemble_for(
            &t,
            target,
            "a",
            ".text\n.globl entry\n.globl _entry\nentry:\n_entry:\nret\n.data\n.globl ap\n.globl _ap\n.globl bptr\n\
             .globl _bptr\n.p2align 3\nap:\n_ap: .rva f\nbptr:\n_bptr: .long 0\n",
        );
        for n in [16, 4000] {
            crate::support::assemble_for(
                &t,
                target,
                "b",
                &format!(".text\n.globl f\nf:\n.Lf:\n.fill {n}, 1, 0x90\nret\n.Lend:\n{table}"),
            );
            let live = link(&t, false);
            assert!(live.status.success(), "{}", stderr(&live));
            if n == 16 {
                continue;
            }
            assert!(stderr(&live).contains("patch-link:"), "{target}: {}", stderr(&live));
            let image = t.path("app.exe");
            let word = |bytes: &[u8]| u64::from(u32::from_le_bytes(bytes[..4].try_into().unwrap()));
            let begin = if target.starts_with("x86_64") {
                let (rva, size) = bald_test_support_pe::pe::pe_data_directory(&image, 3);
                let table = read_at_rva(&image, rva.into(), size as usize);
                let row = table.as_chunks::<12>().0.iter().find(|row| word(&row[4..]) - word(&row[..]) == n + 1);
                word(row.expect("no exception record has the body's length"))
            } else {
                let (rva, frame) = bald_test_support_pe::pe::pe_section(&image, b".eh_fram");
                let at = frame.windows(4).position(|w| w == 0x1122_3344u32.to_le_bytes()).unwrap();
                let relative = rva + at as u64 + 4 + word(&frame[at + 4..]);
                assert_eq!(relative & 0xffff_ffff, word(&frame[at + 8..]) - 0x40_0000);
                assert_eq!(word(&frame[at + 12..]), n + 1);
                relative & 0xffff_ffff
            };
            assert_eq!(read_at_rva(&image, begin, 2), [0x90, 0x90], "{target}: the table names the jump");
        }
    }
}
