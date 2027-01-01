//! Weak copies that are not alike: for Apple's linkers the best one wins,
//! which an edit can change without touching the copy that won.
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::image::read_at_vmaddr;
use bald_test_support_macho::macho::{Md, assert_success, have_tools, objdump, sym_addr};
use std::os::unix::process::CommandExt;
use std::process::Command;

/// Link `inputs`, and return the value and the visibility of `_f`, and the log.
fn link(t: &Md, program: &str, strip: bool, inputs: &[&str], fresh: bool) -> ((u32, bool), String) {
    let directory = t.path(if fresh { "fresh" } else { "cached" });
    std::fs::create_dir_all(&directory).unwrap();
    let output = directory.join("app.dylib");
    let result = Command::new(bald_executable())
        .arg0(program)
        .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
        .args(bald_test_support_incremental::dylib_args("arm64", "14", "/weak.dylib"))
        .args(strip.then_some("-dead_strip"))
        .args(inputs.iter().map(|name| t.path(name)))
        .arg("-o")
        .arg(&output)
        .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
        .output()
        .unwrap();
    assert_success(&result, "weak copies");
    let image = std::fs::read(&output).unwrap();
    // What the pointer leads to, which is what the image uses.
    let at = sym_addr(&output, "_f");
    let value = u32::from_le_bytes(read_at_vmaddr(&image, at, 4).unwrap().try_into().unwrap());
    let public = objdump(&["--macho", "--exports-trie"], &output).lines().any(|line| line.contains("_f "));
    ((value, public), String::from_utf8_lossy(&result.stderr).into_owned())
}

/// A copy of `_f`, 0 to 5 from the best to the worst, 6 for a strong
/// definition, and 7 for none.
fn object(t: &Md, name: &str, kind: u32, value: u32) {
    let weak = match kind / 2 {
        0 => ".weak_definition _f\n",
        1 => ".weak_definition _f\n.private_extern _f\n",
        2 => ".weak_def_can_be_hidden _f\n",
        _ => "",
    };
    let align = if kind.is_multiple_of(2) { 4 } else { 2 };
    let copy = match kind {
        7 => String::new(),
        _ => format!(".section __TEXT,__const\n.globl _f\n{weak}.p2align {align}\n_f: .long {value}\n"),
    };
    t.cc_for(
        "arm64-apple-macos14",
        &format!("{name}.s"),
        &format!(".text\n.globl _{name}\n.p2align 2\n_{name}: mov w0, #{value}\nret\n{copy}.subsections_via_symbols\n"),
    );
}

#[test]
fn a_patch_keeps_the_weak_copy_that_a_full_link_keeps() {
    skip_unless!(have_tools());
    let mut state = 7u64;
    let mut next = |limit: u32| {
        state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) as u32 % limit
    };
    for program in ["ld", "ld64.lld"] {
        let (mut patched, mut total) = (0, 0);
        for run in 0..24 {
            let t = Md::new();
            t.cc_for(
                "arm64-apple-macos14",
                "user.s",
                ".data\n.globl _p\n.p2align 3\n_p: .quad _f\n.quad _a\n.quad _b\n.quad _c\n.quad _d\n\
                 .subsections_via_symbols\n",
            );
            let strip = run % 2 == 1;
            // At most one is strong, and the last one is always weak.
            let mut kinds = [next(8), next(6), next(6), next(6)];
            let names = ["a", "b", "c", "d"];
            for (name, kind) in names.into_iter().zip(kinds) {
                object(&t, name, kind, 1 + next(1000));
            }
            let archive = || {
                t.archive("libc.a", &[&t.path("c.o")]);
            };
            archive();
            let inputs: &[&str] = if run % 3 == 0 {
                &["user.o", "a.o", "b.o", "libc.a", "d.o"]
            } else {
                &["user.o", "a.o", "b.o", "c.o", "d.o"]
            };
            link(&t, program, strip, inputs, false);
            for step in 0..8 {
                let at = next(4) as usize;
                // Half of the edits leave the copy as good as it was.
                if next(2) == 0 {
                    kinds[at] = match at {
                        0 => next(8),
                        3 => next(6),
                        _ => [next(6), 7][usize::from(next(4) == 0)],
                    };
                }
                object(&t, names[at], kinds[at], 1 + next(1000));
                if at == 2 {
                    archive();
                }
                let (cached, log) = link(&t, program, strip, inputs, false);
                let (fresh, _) = link(&t, program, strip, inputs, true);
                assert_eq!(cached, fresh, "{program} run {run} step {step}, {kinds:?}, edited {at}: {log}");
                patched += u32::from(log.contains("patch-link:"));
                total += 1;
            }
        }
        assert!(patched * 4 > total, "{program}: only {patched} of {total} edits were patched");
        eprintln!("{program}: {patched} of {total} edits were patched");
    }
}

/// An edit that makes a copy better than the one that won, or the one that
/// won worse, without a change of its bytes.
#[test]
fn a_copy_that_becomes_better_wins_in_the_next_link() {
    skip_unless!(have_tools());
    for (program, better) in [("ld", 2), ("ld64.lld", 1)] {
        for strip in [false, true] {
            let t = Md::new();
            t.cc_for(
                "arm64-apple-macos14",
                "user.s",
                ".data\n.globl _p\n.p2align 3\n_p: .quad _f\n.subsections_via_symbols\n",
            );
            let inputs = ["user.o", "a.o", "b.o"];
            object(&t, "a", 1, 1);
            object(&t, "b", 1, 2);
            assert_eq!(link(&t, program, strip, &inputs, false).0, (1, true));
            object(&t, "b", 0, 2);
            assert_eq!(link(&t, program, strip, &inputs, false).0, (better, true));
            object(&t, "a", 0, 1);
            assert_eq!(link(&t, program, strip, &inputs, false).0, (1, true));
            object(&t, "a", 2, 1);
            assert_eq!(link(&t, program, strip, &inputs, false).0, (better, true));
        }
    }
}

/// The two linkers' names share a cache, and not their choice.
#[test]
fn the_name_of_the_program_decides_after_a_link_under_the_other() {
    skip_unless!(have_tools());
    let t = Md::new();
    t.cc_for("arm64-apple-macos14", "user.s", ".data\n.globl _p\n.p2align 3\n_p: .quad _f\n.subsections_via_symbols\n");
    object(&t, "a", 2, 1);
    object(&t, "b", 0, 2);
    for (program, expected) in [("ld", 2), ("ld64.lld", 1), ("ld", 2)] {
        assert_eq!(link(&t, program, false, &["user.o", "a.o", "b.o"], false).0, (expected, true), "{program}");
    }
}
