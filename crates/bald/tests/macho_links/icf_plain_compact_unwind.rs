use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::macho::{Md, have_tools, sym_addr};

#[test]
fn ordinary_unwind_encodings_and_missing_records_prevent_folding() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: Mach-O tools unavailable");
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        let mut source = String::from(".text\n.subsections_via_symbols\n");
        for name in ["a", "b", "c", "missing"] {
            source += &format!(".globl _{name}\n.private_extern _{name}\n_{name}: ret\n");
        }
        source += ".section __LD,__compact_unwind,regular,debug\n.p2align 3\n";
        let other = if arch == "arm64" { 0x04000000 } else { 0x01000000 };
        for (name, encoding) in [("a", 0x02000000), ("b", other), ("c", 0x02000000)] {
            source +=
                &format!(".quad _{name}\n.long {}\n.long {encoding}\n.quad 0,0\n", if arch == "arm64" { 4 } else { 1 });
        }
        for mode in ["--icf=all", "-O1"] {
            for revision in [1, 2, 3, 4] {
                // Reuse code analysis after an unrelated data edit, then change
                // only the frame rules and restore them. Metadata must be fresh.
                let source = if revision == 3 {
                    source.replace(&format!(".long {other}\n"), ".long 33554432\n")
                } else {
                    source.clone()
                };
                let object = t.compile(
                    &["clang", "-target", &format!("{arch}-apple-macos11")],
                    "plain.s",
                    &format!("{source}.section __DATA,__data\n.quad {revision}\n"),
                    &[],
                );
                let image = t.path("out.dylib");
                bald_test_support_macho::macho::link_command()
                    .args(["-dylib", "-arch", arch, mode, "--no-fork"])
                    .input_output(&object, &image)
                    .env("BALD_CACHE", t.path(mode))
                    .checked_as("link ordinary compact unwind records");
                let a = sym_addr(&image, "_a");
                assert_eq!(a, sym_addr(&image, "_c"), "{arch}/{mode}: clones");
                assert_eq!(a == sym_addr(&image, "_b"), revision == 3, "{arch}/{mode}/{revision}: unwind rules");
                assert_ne!(a, sym_addr(&image, "_missing"), "{arch}/{mode}: missing frame");
            }
        }
    }
}

#[test]
fn eh_frame_only_objects_keep_functions_with_different_frames_apart() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: Mach-O tools unavailable");
    bald_test_support_host_tools::skip_unless!(
        std::process::Command::new("llvm-objcopy").arg("--version").output().is_ok_and(|o| o.status.success()),
        "skipping: llvm-objcopy unavailable"
    );
    // Same code, different unwind rules, kept only in `__eh_frame` as GCC
    // emits it: folding would make one function unwind with the other's
    // FDE (and, with LSDAs, catch the other's exceptions).
    let t = Md::new();
    let mut source = String::from(".text\n.subsections_via_symbols\n");
    for (name, rule) in [("a", ""), ("b", ".cfi_undefined %rbx\n"), ("c", "")] {
        source +=
            &format!(".globl _{name}\n.private_extern _{name}\n_{name}:\n.cfi_startproc\n{rule}ret\n.cfi_endproc\n");
    }
    let with_compact = t.compile(&["clang", "-target", "x86_64-apple-macos11"], "frames.s", &source, &[]);
    let object = t.path("frames-eh.o");
    std::process::Command::new("llvm-objcopy")
        .arg("--remove-section=__LD,__compact_unwind")
        .arg(&with_compact)
        .arg(&object)
        .checked_as("drop __compact_unwind");
    for mode in ["--icf=all", "--icf=safe"] {
        let image = t.path("out.dylib");
        bald_test_support_macho::macho::link_command()
            .args(["-dylib", "-arch", "x86_64", mode, "--no-fork"])
            .input_output(&object, &image)
            .env("BALD_CACHE", "0")
            .checked_as("link eh_frame-only functions");
        assert_ne!(sym_addr(&image, "_a"), sym_addr(&image, "_b"), "{mode}: different frames fold");
    }
}

/// Functions fold when their exception tables hold the same bytes. Each frame
/// names its own table, so a folded function's frame would give the shared
/// addresses a second, different one.
#[test]
fn folded_functions_leave_one_frame() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: Mach-O tools unavailable");
    let t = Md::new();
    let objects = [("a", "nop"), ("b", "nop"), ("other", "cld")].map(|(name, body)| {
        let source = format!(
            ".text\n.globl _{name}\n.private_extern _{name}\n_{name}:\n\
             .cfi_startproc\n.cfi_personality 155, ___gxx_personality_v0\n.cfi_lsda 16, Ltable\n\
             pushq %rbp\n.cfi_def_cfa_offset 16\n.cfi_offset %rbp, -16\n\
             movq %rsp, %rbp\n.cfi_def_cfa_register %rbp\n\
             {body}\npopq %rbp\nret\n.cfi_endproc\n\
             .section __TEXT,__gcc_except_tab\n.p2align 2\nLtable: .byte 255,255,1,4,0,1,0,0\n\
             .subsections_via_symbols\n"
        );
        t.compile(&["clang", "-target", "x86_64-apple-macos11"], &format!("{name}.s"), &source, &[])
    });
    let [a, b, other] = &objects;
    for (mode, frames) in [("--icf=none", 3), ("--icf=all", 2)] {
        let image = t.link_to_ok(
            "tables.dylib",
            &[a, b, other],
            &["-dylib", "-arch", "x86_64", "-U", "___gxx_personality_v0", mode],
        );
        assert_eq!(sym_addr(&image, "_a") == sym_addr(&image, "_b"), frames == 2, "{mode}");
        let dump = bald_test_support_macho::macho::llvm_tool("llvm-objdump")
            .args(["--dwarf=frames"])
            .arg(&image)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&dump.stdout);
        let kept = text.lines().filter(|line| line.contains(" FDE ")).count();
        assert_eq!(kept, frames, "{mode}: {text}");
    }
}
